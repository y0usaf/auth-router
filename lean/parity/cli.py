import collections
import json
import os
import random
import subprocess
import sys
import tempfile
import time

ACP = "antigravity-acp"
FAR = 253000000000000
MIN = 60000
LOGINS = ["lo1", "lo2"]
ENTRIES = [("ox1", "openai-codex", "oauth"), ("agy1", ACP, "acp"), ("agy2", ACP, "acp"),
           ("deepseek", "deepseek", "api_key"), ("d2", "deepseek", "api_key")]
ADDABLE = [("k1", "deepseek"), ("k2", "anthropic"), ("d2", "deepseek"), ("deepseek", "deepseek"), ("k1", "openai-codex"), ("lo1", "anthropic")]
PROVIDERS = ["anthropic", "deepseek", ACP, "openai-codex"]
MODELS = ["m1", "m2", ""]
ORDERS = [f"{ACP}:agy2,{ACP}:agy1", f"{ACP}:agy1,{ACP}:agy2", "deepseek:d2,deepseek:k1", "anthropic:lo2,anthropic:lo1"]


def cid(provider, name):
    return provider if provider == name else f"{provider}:{name}"


def seed(root):
    state = os.path.join(root, "state")
    os.makedirs(state, mode=0o700)
    with open(os.path.join(state, "logins"), "w") as f:
        f.write("".join(f"{n}\tacc-{n}\tref-{n}\t{FAR}\t0\t\n" for n in LOGINS))
    entries = {}
    for name, provider, kind in ENTRIES:
        entry = {"type": kind, "provider": provider}
        if kind == "oauth":
            entry.update(access="acc", refresh="ref", expires=FAR)
        if kind == "api_key":
            entry["key"] = f"sk-{name}"
        entries[name] = entry
        if kind == "acp":
            d = os.path.join(root, "acp", name)
            os.makedirs(os.path.join(d, "antigravity-cli"))
            with open(os.path.join(d, "crest-login.json"), "w") as f:
                json.dump({"signed": True}, f)
            with open(os.path.join(d, "antigravity-cli", "antigravity-oauth-token"), "w") as f:
                f.write("{}")
    with open(os.path.join(state, "auth.json"), "w") as f:
        json.dump(entries, f)
    return {"AUTH_ROUTER_STATE_DIR": state, "AUTH_ROUTER_ACP_DIR": os.path.join(root, "acp"), "HOME": root}


def lean_cred(name, provider, kind):
    return [name, provider, cid(provider, name), {"api_key": "apiKey"}.get(kind, kind), "1", "-"]


def google(cid_):
    return cid_ == ACP or cid_.startswith(ACP + ":")


def same_holds(path, lean_rows, t0, args, stats):
    def table(rows):
        return {(i, m, k == "disabled"): (int(e), k) for i, m, e, k in rows if int(e) > t0 + 30000}

    try:
        with open(path) as f:
            c = table(x.split("\t") for x in f.read().split("\n") if x)
    except FileNotFoundError:
        c = {}
    lean = table(lean_rows)
    near = lambda a, b: a[1] == b[1] and abs(a[0] - b[0]) <= 25000
    differing = [k for k in c.keys() | lean.keys() if not (k in c and k in lean and near(c[k], lean[k]))]
    if not differing:
        return
    for i, m, disabled in differing:
        key = (i, m, disabled)
        refused_org = google(i) and m == "" and (i, "", True) in lean and lean[i, "", True][0] == 253402300799000 and "403" in args
        beside = (i, m, not disabled) in lean and (key not in c or (key in lean and (lean[key][1] == "reset" or lean[key][0] >= c[key][0])))
        if refused_org:
            stats["google_org_refusal_disables"] += 1
        elif beside:
            stats["second_hold_kept_beside_disabled"] += 1
        else:
            stats["unexplained"] += 1
            print("holds differ after", args, key, "C", c.get(key), "Lean", lean.get(key))
    with open(path, "w") as f:
        f.write("".join("\t".join(x) + "\n" for x in lean_rows))


def sequence(binary, build, rng, steps, stats):
    with tempfile.TemporaryDirectory(dir=build) as root:
        env = seed(root)
        t0 = int(time.time() * 1000)
        started = time.monotonic()
        logins = set(LOGINS)
        keys = {n: p for n, p, _ in ENTRIES}
        known = {n: "anthropic" for n in LOGINS}
        known.update(keys)
        lean = [["reset"]] + [["cred", *lean_cred(n, "anthropic", "login")] for n in LOGINS]
        lean += [["cred", *lean_cred(n, p, k)] for n, p, k in ENTRIES]
        asks, log = [], []

        def c(*args):
            return subprocess.run([binary, "--direct", *args], env=env, capture_output=True, text=True, timeout=10)

        proc = subprocess.Popen([f"{build}/policy-lean"], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)

        def tell(rows):
            proc.stdin.write("".join("\t".join(x) + "\n" for x in rows))
            proc.stdin.flush()
            out = []
            while True:
                line = proc.stdout.readline().rstrip("\n")
                assert line and line != "bad", (rows, line)
                if line == ".":
                    return out
                out.append(line.split("\t"))

        def event(*args):
            lean.append(["ev", str(t0), "full", *args])

        proc.stdin.write("".join("\t".join(x) + "\n" for x in lean))
        lean, replies = [], []

        for _ in range(steps):
            ids = [cid(p, n) for n, p in known.items()] + list(known) + [f"{ACP}:agy1", f"{ACP}:agy2"]
            op = rng.choices(["ask", "cool", "disable", "header", "missing", "org", "add", "remove", "top", "order", "rotate", "enable"],
                             [50, 12, 5, 6, 4, 3, 5, 3, 3, 3, 3, 4])[0]
            if op == "ask":
                pick = lambda xs: "" if rng.random() < 0.7 or not xs else rng.choice(xs)
                names = list(known)
                now = t0 + (2 * rng.choice([0, 0, 0, 1, 2, 5, 30, 90, 800]) + 1) * MIN // 2
                prefer, top, rot = pick(names), pick(names), pick(names)
                if rng.random() < 0.65:
                    provider, model = rng.choice(PROVIDERS), rng.choice(MODELS)
                    routes, exclude = [(provider, model)], ""
                    only = rng.choice(["", "", rng.choice(ids), rng.choice(ORDERS), rng.choice(ORDERS)])
                    args = ["token", provider] + ([model] if model else [])
                else:
                    routes = [(rng.choice(PROVIDERS), rng.choice(MODELS[:2])) for _ in range(rng.randint(1, 3))]
                    exclude, only = pick(PROVIDERS), pick([i for i in ids if ":" in i])
                    args = ["route"] + [f"{p}:{m}" for p, m in routes] + (["--exclude-provider", exclude] if exclude else [])
                for flag, value in (("--prefer", prefer), ("--top", top), ("--rotate-from", rot), ("--only", only)):
                    if value:
                        args += [flag, value]
                p = c(*args, "--now-ms", str(now), "--json")
                lean += [["route", str(i), pr, m] for i, (pr, m) in enumerate(routes)]
                event("ask", str(now), exclude, prefer, top, rot, only)
                unsigned = not p.stdout and "no signed-in antigravity-acp account" in p.stderr
                assert unsigned or p.stdout.startswith("{"), (args, p.returncode, p.stdout, p.stderr)
                reply = {"reason": "not_signed_in"} if unsigned else json.loads(p.stdout)
                asks.append((args, only, known.copy(), reply))
                replies += [x[2:] for x in tell(lean) if x[0] == "reply"]
                lean = []
                log.append(args)
                continue
            target = rng.choice(ids)
            model = rng.choice(MODELS)
            minutes = rng.choice([1, 2, 5, 60, 600, 1440])
            if op == "cool":
                status = rng.choice([429, 429, 402, 500])
                args = ["cool", target, *([model] if model else []), f"{minutes}m", "--status", str(status)]
                event("limit", target, model, str(status), "-", str(minutes * MIN))
            elif op == "disable":
                args = ["cool", target, *([model] if model else []), f"{minutes}m", "--reason", "disabled"]
                event("disable", target, model, str(minutes * MIN))
            elif op == "header":
                args = ["json", "cool", target, model, "429", f"retry-after={minutes * 60}"]
                event("limit", target, model, "429", str(t0 + minutes * MIN), str(MIN))
            elif op == "missing":
                args = ["json", "cool", target, model, "404", "--body", '{"error":{"code":"model_not_found"}}']
                event("nomodel", target, model)
            elif op == "org":
                body = '{"error":{"details":{"error_code":"oauth_not_allowed_for_organization"}}}'
                args = ["json", "cool", target, model, "403", "--body", body]
                event("org", target, str(60 * MIN))
            elif op == "add":
                name, provider = rng.choice(ADDABLE)
                args = ["add", provider, name, "sk-new"]
                keys[name] = known[name] = provider
                event("save", *lean_cred(name, provider, "api_key"))
            elif op == "remove":
                name = rng.choice(list(known) + ["nobody"])
                args = ["remove", name]
                if name in logins:
                    logins.remove(name)
                    stats["removed_a_login"] += 1
                else:
                    keys.pop(name, None)
                known = {n: "anthropic" for n in LOGINS if n in logins}
                known.update(keys)
                event("remove", name)
            elif op == "top":
                name = rng.choice(list(known))
                args = ["top", name]
                event("reorder", name)
            elif op == "order":
                names = rng.sample(list(known), rng.randint(1, len(known)))
                args = ["order", *names]
                event("reorder", *names)
            elif op == "rotate":
                provider = rng.choice(PROVIDERS + [""])
                args = ["rotate"] + ([provider] if provider else [])
                event("rotate", provider)
            else:
                args = ["enable", "google"]
                event("enable")
            p = c(*args)
            if op == "rotate" and "duplicate credential name in order" in p.stderr:
                lean.pop()
                stats["c_refuses_to_rotate_a_shared_name"] += 1
                continue
            assert p.returncode == 0 or args == ["remove", "nobody"], (args, p.stdout, p.stderr)
            log.append(args)
            tell(lean)
            lean = []
            same_holds(os.path.join(env["AUTH_ROUTER_STATE_DIR"], "limits"), tell([["holds"]]), t0, args, stats)

        assert time.monotonic() - started < 25, "sequence too slow for the half-minute time grid"
        proc.stdin.close()
        assert proc.wait() == 0
        assert len(replies) == len(asks), (len(replies), len(asks))
        for (args, only, names, c_), row in zip(asks, replies):
            compare(args, only, names, c_, row, log, stats)


def compare(args, only, names, c, row, log, stats):
    status, has, login, provider, model, rank, fallback, primary, retry, secs, ready, unsigned, disabled, held = row
    stats["asks"] += 1
    stats["disabled" if disabled == "1" else "unsigned" if unsigned == "1" else "ordered " * ("," in only) + status] += 1
    bare = [x for x in only.split(",") if x and ":" not in x and x in names.values()]
    if unsigned == "1" or c.get("reason") == "not_signed_in":
        same = unsigned == "1" and c.get("reason") == "not_signed_in"
    else:
        near = lambda a, b, slack: 0 <= a - int(b) <= slack if int(b) else a == 0
        forever = disabled == "1" and int(retry) == 24 * 60 * MIN
        same = (
            str(c["http_status"]) == status
            and c.get("login_id", "") == login
            and (not login or (c["provider"], c["model"]) == (provider, model))
            and str(c["route_rank"]) == rank
            and c["is_fallback"] == (fallback == "1")
            and near(c["primary_retry_ms"], primary, 25000)
            and (c["retry_ms"] == int(retry) if forever else near(c["retry_ms"], retry, 25000))
            and (near(c["retry_s"], secs, 25))
            and str(c["ready_cnt"]) == ready
            and (c.get("reason") == "disabled") == (disabled == "1")
            and (disabled != "1" or c["held_id"] == held or (held.startswith(ACP) and c["held_id"].startswith(ACP)))
        )
        if same and disabled == "1" and c["held_id"] != held:
            stats["held_id_names_the_first_report_in_c"] += 1
    if same:
        return
    if bare:
        stats["bare_only_differences"] += 1
        return
    stats["unexplained"] += 1
    if stats["unexplained"] <= 3:
        print("args", args, "\nC   ", c, "\nLean", row)


def main():
    build, count, seed_ = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    rng = random.Random(seed_)
    stats = collections.Counter()
    for _ in range(count):
        sequence(f"{build}/auth-router-c", build, rng, 60, stats)
    print(f"seed={seed_} sequences={count} steps={count * 60} unexplained={stats['unexplained']} {dict(sorted(stats.items()))}")
    sys.exit(1 if stats["unexplained"] else 0)


main()
