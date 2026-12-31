import atexit
import collections
import json
import os
import random
import shutil
import socket
import subprocess
import sys
import tempfile
import time

sys.dont_write_bytecode = True
import seeds

ACP = seeds.ACP
FILES = ["logins", "order", "auth.json", "limits", "unavailable", "disabled"]
ADDABLE = seeds.ADDABLE
ORDERS = [f"{ACP}:agy2,{ACP}:agy1", "deepseek:d2,deepseek:k1", "anthropic:lo2,anthropic:lo1"]


def text(path):
    try:
        with open(path) as f:
            return f.read()
    except FileNotFoundError:
        return ""


def state(root, name):
    raw = text(os.path.join(root, "state", name))
    if name == "auth.json" and raw:
        return json.dumps(json.loads(raw))
    if name in ("limits", "disabled"):
        return [x.split("\t") for x in raw.split("\n") if x]
    return raw


def same_files(a, b):
    for name in FILES:
        x, y = state(a, name), state(b, name)
        if name == "limits":
            assert len(x) == len(y) and all(p[:2] == q[:2] and p[3] == q[3] and abs(int(p[2]) - int(q[2])) < 20000 for p, q in zip(x, y)), (name, x, y)
        elif name == "disabled":
            assert [p[:2] for p in x] == [q[:2] for q in y], (name, x, y)
        else:
            assert x == y, (name, x, y)
    for name in FILES:
        path = os.path.join(b, "state", name)
        assert not os.path.exists(path) or os.stat(path).st_mode & 0o777 == 0o600, (name, "mode")


class Side:
    def __init__(self, build, lean, root, sockets):
        self.lean_binary, self.root = lean, root
        self.env = {"AUTH_ROUTER_STATE_DIR": f"{root}/state", "AUTH_ROUTER_ACP_DIR": f"{root}/acp", "HOME": root,
                    "PATH": os.environ["PATH"], "AUTH_ROUTER_RESTRICTED_SOCKET": f"{sockets}/r"}
        self.sock = f"{sockets}/s"
        self.daemon = subprocess.Popen([f"{build}/auth-router-c", "daemon", "--socket", self.sock, "--no-bg-refresh"],
                                       env=self.env, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        atexit.register(self.close)
        for _ in range(500):
            if os.path.exists(self.sock):
                return
            time.sleep(0.01)
        raise AssertionError("the C daemon did not start")

    def c(self, request):
        with socket.socket(socket.AF_UNIX) as s:
            s.settimeout(10)
            s.connect(self.sock)
            s.sendall(json.dumps({"v": 1, **request}).encode() + b"\n")
            data = b""
            while not data.endswith(b"\n"):
                got = s.recv(65536)
                assert got, (request, data)
                data += got
        return json.loads(data)

    def lean(self, request):
        p = subprocess.run([self.lean_binary, json.dumps(request)], env=self.env, capture_output=True, text=True, timeout=10)
        assert p.stdout.startswith("{"), (request, p.returncode, p.stdout, p.stderr)
        return json.loads(p.stdout)

    def close(self):
        self.daemon.terminate()
        self.daemon.wait()


def token_of(rng, known):
    ids = [seeds.cid(p, n) for n, p in known.items()] + [f"{ACP}:agy1", f"{ACP}:agy2"]
    pick = lambda xs: rng.choice(xs) if xs and rng.random() < 0.3 else ""
    if rng.random() < 0.7:
        request = {"op": "token", "provider": rng.choice(seeds.PROVIDERS), "model": rng.choice(seeds.MODELS),
                   "only": rng.choice(["", "", rng.choice(ids), rng.choice(ORDERS)])}
    else:
        routes = [{"provider": rng.choice(seeds.PROVIDERS), "model": rng.choice(seeds.MODELS[:2])} for _ in range(rng.randint(1, 3))]
        request = {"op": "route", "routes": routes, "exclude_provider": pick(seeds.PROVIDERS), "only": pick([i for i in ids if ":" in i])}
    request.update(prefer=pick(list(known)), top=pick(list(known)), rotate_from=pick(list(known)))
    return {k: v for k, v in request.items() if v}


def reply(out):
    if not out["ok"]:
        return {"ok": False}
    keep = ["http_status", "login_id", "provider", "model", "access", "api_key", "acp_dir", "email", "is_fallback", "route_rank", "ready_cnt", "reason", "held_id"]
    row = {k: out.get(k) for k in keep}
    if out["http_status"] != 200:
        row = {"http_status": out["http_status"], "reason": out.get("reason"), "held_id": out.get("held_id") or None, "retry_ms": round(out.get("retry_ms", 0) / 120000)}
    return row


def ask(side, rng, known, stats, log):
    request = token_of(rng, known)
    c_out, l_out = side.c(request), side.lean(request)
    routes = request.get("routes") or [request]
    providers = {r["provider"] for r in routes}
    if seeds.unmatched(request.get("only", ""), {seeds.cid(p, n): p for n, p in known.items()}, providers):
        assert not l_out["ok"] and "names no login" in l_out["error"], (request, c_out, l_out, log[-6:])
        stats["ask unmatched only"] += 1
        return
    if "no signed-in antigravity-acp account" in c_out.get("error", ""):
        assert l_out.get("reason") == "not_signed_in", (request, c_out, l_out, log[-6:])
        stats["ask unsigned"] += 1
        return
    c, l = reply(c_out), reply(l_out)
    bare = request.get("only", "") in known.values() and ":" not in request.get("only", "")
    missed = {x.split("\t")[1] for x in state(side.root, "unavailable").split("\n") if x and seeds.google(x.split("\t")[0])}
    stopped = any(r.get("model", "") in missed for r in routes if r["provider"] == ACP)
    turn = ACP in providers and (stopped or known.get(request.get("rotate_from", "")) == ACP)
    if c != l and turn and not (l_out.get("provider") == ACP and l_out.get("model") in missed):
        stats["ask google turn"] += 1
        return
    if c != l and not bare:
        raise AssertionError((request, "C", c, "Lean", l, log[-6:]))
    stats[f"ask {c.get('http_status')}{' disabled' if c.get('reason') == 'disabled' else ''}"] += 1


def resolved(known, target):
    ids = [seeds.cid(p, n) for n, p in known.items()]
    return target if target in ids else next((seeds.cid(p, n) for n, p in known.items() if n == target), target)


def collides(root, rid, model, disabled):
    lasting = disabled and (rid == ACP or rid.startswith(ACP + ":"))
    model = "" if lasting else model
    return any(r[0] == rid and r[1] == model and (r[3] == "disabled") != disabled for r in state(root, "limits"))


def step(rng, known, root, logins, keys):
    ids = [seeds.cid(p, n) for n, p in known.items()] + list(known) + [f"{ACP}:agy1", f"{ACP}:agy2"]
    op = rng.choices(["cool", "disable", "missing", "org", "add", "remove", "top", "order", "rotate", "enable", "forget", "unavail"],
                     [18, 7, 5, 5, 8, 5, 5, 5, 5, 4, 5, 3])[0]
    target, model = rng.choice(ids), rng.choice(seeds.MODELS)
    rid = resolved(known, target)
    ms = rng.choice([5, 10, 60, 600, 1440]) * 60000
    if op == "cool":
        status = rng.choice([429, 429, 402, 500])
        if status == 402 and seeds.google(rid) or status != 500 and collides(root, rid, model, False):
            return None
        return {"op": "cool", "id": target, "model": model, "status": status, "cooldown_ms": ms}
    if op == "disable":
        if collides(root, rid, model, True):
            return None
        return {"op": "cool", "id": target, "model": model, "reason": "disabled", "by": "compat test", "cooldown_ms": ms}
    if op == "missing":
        return {"op": "cool", "id": target, "model": model or "m1", "status": 404, "body": '{"error":{"code":"model_not_found"}}'}
    if op == "org":
        if rid.startswith(ACP) or collides(root, rid, "", False):
            return None
        return {"op": "cool", "id": target, "model": model or "m1", "status": 403,
                "body": '{"error":{"details":{"error_code":"oauth_not_allowed_for_organization"}}}'}
    if op == "add":
        name, provider = rng.choice(ADDABLE)
        keys[name] = known[name] = provider
        return {"op": "add", "provider": provider, "name": name, "key": f"sk-{rng.randint(0, 999)}"}
    if op == "remove":
        name = rng.choice(list(known) + ["nobody"])
        if name in logins:
            logins.remove(name)
        else:
            keys.pop(name, None)
        known.clear()
        known.update({n: "anthropic" for n in seeds.LOGINS if n in logins})
        known.update(keys)
        return {"op": "remove", "name": name}
    if op == "top":
        return {"op": "top", "name": rng.choice(list(known) + ["nobody"])}
    if op == "order":
        return {"op": "order", "names": rng.sample(list(known), rng.randint(1, len(known)))}
    if op == "rotate":
        return {"op": "rotate", "provider": rng.choice(seeds.PROVIDERS + [""])}
    if op == "enable":
        return {"op": "enable", "provider": "google"}
    if op == "forget":
        return {"op": "forget", "id": rid}
    return {"op": "unavail", "id": rid, "model": model or "m1"}


def twins(build, lean, top):
    a, b = f"{top}/a", f"{top}/b"
    os.mkdir(a)
    seeds.seed(a)
    for name in os.listdir(f"{a}/state"):
        os.chmod(f"{a}/state/{name}", 0o600)
    shutil.copytree(a, b)
    os.mkdir(f"{top}/sa")
    os.mkdir(f"{top}/sb")
    return Side(build, lean, a, f"{top}/sa"), Side(build, lean, b, f"{top}/sb")


def sequence(build, lean, mode, rng, steps, stats):
    with tempfile.TemporaryDirectory() as top:
        only_c, mixed = twins(build, lean, top)
        a, b = only_c.root, mixed.root
        logins, keys = set(seeds.LOGINS), {n: p for n, p, _ in seeds.ENTRIES}
        known = {n: "anthropic" for n in seeds.LOGINS}
        known.update(keys)
        log = []
        for _ in range(steps):
            request = step(rng, known, b, logins, keys)
            if request is None:
                stats["skipped: would differ from C on purpose"] += 1
                continue
            who = "lean" if mode == "lean" else rng.choice(["c", "lean"])
            a_reply = only_c.c(request)
            b_reply = mixed.c(request) if who == "c" else mixed.lean(request)
            log.append((who, request))
            assert a_reply["ok"] == b_reply["ok"], (who, request, a_reply, b_reply, log[-6:])
            stats[f"{who} {request['op']}{'' if a_reply['ok'] else ' refused'}"] += 1
            try:
                same_files(a, b)
            except AssertionError as e:
                raise AssertionError((e.args, log[-6:]))
            ask(mixed, rng, known, stats, log)
        only_c.close()
        mixed.close()


def beside(build, lean, stats):
    with tempfile.TemporaryDirectory() as top:
        only_c, side = twins(build, lean, top)
        root = side.root
        for request in ({"op": "cool", "id": "deepseek:d2", "reason": "disabled", "cooldown_ms": 600000},
                        {"op": "cool", "id": "deepseek:d2", "status": 429, "cooldown_ms": 3600000}):
            assert side.lean(request)["ok"]
        assert [r[3] for r in state(root, "limits")] == ["cool", "disabled"], state(root, "limits")
        ordered = {"op": "token", "provider": "deepseek", "only": "deepseek:d2,deepseek:deepseek"}
        single = {"op": "token", "provider": "deepseek", "only": "deepseek:d2"}
        seen = side.c(ordered)
        assert seen["http_status"] == 429 and seen["reason"] == "disabled" and seen["held_id"] == "deepseek:d2", seen
        seen = side.c(single)
        assert seen["http_status"] == 429 and seen["retry_ms"] > 3000000, seen
        assert side.c({"op": "cool", "id": "deepseek:d2", "status": 429, "cooldown_ms": 300000})["ok"]
        assert len(state(root, "limits")) == 2
        seen = side.lean(single)
        assert seen["http_status"] == 429 and seen["retry_ms"] > 3000000, seen
        only_c.close()
        side.close()
        stats["C reads a login with both holds"] += 1


def main():
    build, lean, count, seed = sys.argv[1], os.path.abspath(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
    os.umask(0o022)
    rng = random.Random(seed)
    stats = collections.Counter()
    for mode in ("lean", "mixed"):
        for _ in range(count):
            sequence(build, lean, mode, rng, 40, stats)
    beside(build, lean, stats)
    print(f"STORE PASS seed={seed} sequences={2 * count} {dict(sorted(stats.items()))}")


main()
