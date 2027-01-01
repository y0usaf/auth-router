import base64
import fcntl
import hashlib
import http.server
import json
import os
import signal
import subprocess
import sys
import tempfile
import threading
import time
import urllib.parse

FAR = 253000000000000
ENVS = ["CREST_AUTH_TOKEN_URL", "GOOGLE_OAUTH_TOKEN_URL", "CODEX_OAUTH_TOKEN_URL", "CURSOR_OAUTH_TOKEN_URL",
        "XAI_OAUTH_TOKEN_URL", "KIMI_OAUTH_TOKEN_URL", "STENCIL_AUTH_URL"]


def jwt(exp):
    part = lambda d: base64.urlsafe_b64encode(json.dumps(d).encode()).decode().rstrip("=")
    return f"{part({'alg': 'none'})}.{part({'exp': exp})}.sig"


class Handler(http.server.BaseHTTPRequestHandler):
    def do_POST(self):
        server = self.server
        raw = self.rfile.read(int(self.headers["content-length"])).decode()
        body = json.loads(raw) if raw.startswith("{") else dict(urllib.parse.parse_qsl(raw))
        sent = body["refresh_token"]
        name, turn = sent.removeprefix("ref-").rsplit("-", 1)
        with server.guard:
            server.hits.append(name)
            server.seen.append((self.path, self.headers["content-type"], self.headers["accept"], self.headers["user-agent"], raw))
            plan = server.plan.get(name, "ok")
            if plan == "scope" and "scope" in body:
                status, reply = 400, {"error": "invalid_scope"}
            elif plan == "down":
                status, reply = 500, {"error": "server_error"}
            elif plan == "refuse" or int(turn) != server.turns.get(name, 0):
                status, reply = 400, {"error": "invalid_grant", "error_description": "Refresh token expired"}
            else:
                server.turns[name] = int(turn) + 1
                status, reply = 200, {"access_token": jwt(4000000000) if plan == "jwt" else f"new-{name}-{int(turn) + 1}",
                                      "refresh_token": f"ref-{name}-{int(turn) + 1}", "expires_in": 3600}
        server.arrived.set()
        assert server.gate.wait(20)
        data = json.dumps(reply).encode()
        try:
            self.send_response(status)
            self.send_header("content-length", str(len(data)))
            self.end_headers()
            self.wfile.write(data)
        except (BrokenPipeError, ConnectionResetError):
            pass

    def log_message(self, *args):
        pass


class World:
    def __init__(self, build, lean, logins=(), oauth=(), plan=None, expires=1000, keys=(), acp=()):
        self.binary_c, self.binary_lean = f"{build}/auth-router-c", lean
        self.tmp = tempfile.TemporaryDirectory()
        self.root = self.tmp.name
        os.mkdir(f"{self.root}/state", 0o700)
        self.write("logins", "".join(f"{n}\told-{n}\tref-{n}-0\t1000\t0\t\n" for n in logins))
        entries = {n: {"provider": p, "type": "oauth", "access": f"old-{n}", "refresh": f"ref-{n}-0", "expires": expires, "note": "kept"} for n, p in oauth}
        entries.update({n: {"provider": p, "type": "api_key", "key": f"sk-{n}"} for n, p in keys})
        for n, signed in acp:
            entries[n] = {"provider": "antigravity-acp", "type": "acp"}
            d = f"{self.root}/.local/share/omp/antigravity-acp/{n}"
            os.makedirs(f"{d}/antigravity-cli")
            if signed:
                for path in (f"{d}/crest-login.json", f"{d}/antigravity-cli/antigravity-oauth-token"):
                    with open(path, "w") as f:
                        f.write('{"signed": true}')
        self.write("auth.json", json.dumps(entries))
        server = self.server = http.server.ThreadingHTTPServer(("127.0.0.1", 0), Handler)
        server.plan, server.hits, server.seen, server.turns, server.guard = plan or {}, [], [], {}, threading.Lock()
        server.gate, server.arrived = threading.Event(), threading.Event()
        server.gate.set()
        threading.Thread(target=server.serve_forever, daemon=True).start()
        url = f"http://127.0.0.1:{server.server_port}"
        self.env = {"HOME": self.root, "AUTH_ROUTER_STATE_DIR": f"{self.root}/state", "PATH": os.environ["PATH"],
                    **{e: f"{url}/{e.split('_')[0].lower()}" for e in ENVS}}
        self.children = []

    def path(self, name):
        return f"{self.root}/state/{name}"

    def write(self, name, text):
        with open(self.path(name), "w") as f:
            f.write(text)
        os.chmod(self.path(name), 0o600)

    def read(self, name):
        try:
            with open(self.path(name)) as f:
                return f.read()
        except FileNotFoundError:
            return ""

    def journals(self):
        return sorted(n for n in os.listdir(f"{self.root}/state") if n.startswith("renew-"))

    def start(self, **request):
        p = subprocess.Popen([self.binary_lean, json.dumps(request)], env=self.env, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        self.children.append(p)
        return p

    def done(self, p):
        out, _ = p.communicate(timeout=30)
        reply = json.loads(out)
        if not reply["ok"]:
            return str(reply.get("http_status", "error"))
        if reply.get("http_status") != 200:
            return f"{reply['http_status']}{' disabled' if reply.get('reason') == 'disabled' else ''}" if "http_status" in reply else "ok"
        return f"{reply['login_id']}={reply.get('access', '')}"

    def error(self, **request):
        out, _ = self.start(**request).communicate(timeout=30)
        reply = json.loads(out)
        assert not reply["ok"], reply
        return reply["error"]

    def lean(self, provider="anthropic", **more):
        return self.done(self.start(op="token", provider=provider, **more))

    def op(self, **request):
        assert self.done(self.start(**request)) == "ok"

    def c(self, provider="anthropic"):
        p = subprocess.run([self.binary_c, "--direct", "token", provider, "--json"], env=self.env, capture_output=True, text=True, timeout=30)
        if not p.stdout.startswith("{"):
            return "error"
        r = json.loads(p.stdout)
        return f"{r['login_id']}={r['access']}" if r["http_status"] == 200 else str(r["http_status"])

    def curls(self):
        found = []
        for pid in filter(str.isdigit, os.listdir("/proc")):
            try:
                with open(f"/proc/{pid}/cmdline", "rb") as f:
                    words = f.read().split(b"\0")
                with open(f"/proc/{pid}/environ", "rb") as f:
                    if words[0].endswith(b"curl") and f"AUTH_ROUTER_STATE_DIR={self.root}/state".encode() in f.read().split(b"\0"):
                        found.append((int(pid), words[:-1]))
            except (OSError, IndexError):
                pass
        return found

    def locked(self, name):
        with open(self.path(name), "a") as f:
            try:
                fcntl.flock(f, fcntl.LOCK_EX | fcntl.LOCK_NB)
                return False
            except BlockingIOError:
                return True

    def hold(self, name):
        f = open(self.path(name), "a")
        fcntl.flock(f, fcntl.LOCK_EX)
        return f

    def until(self, test, what):
        for _ in range(1000):
            if test():
                return
            time.sleep(0.01)
        raise AssertionError(what)

    def close(self):
        self.server.gate.set()
        for p in self.children:
            if p.poll() is None:
                p.kill()
            p.wait()
        self.server.shutdown()
        self.server.server_close()
        self.tmp.cleanup()


def main():
    build, lean = sys.argv[1], os.path.abspath(sys.argv[2])
    passed = []

    def world(**spec):
        return World(build, lean, **spec)

    def check(name, got, want):
        assert got == want, (name, got, want)

    def passes(name, w):
        w.close()
        passed.append(name)
        print(f"ok  {name}")

    w = world(logins=["a"])
    check("renew", [w.lean(), w.lean(), w.server.hits], ["a=new-a-1", "a=new-a-1", ["a"]])
    row = w.read("logins").split("\t")
    check("saved", [row[:3], abs(int(row[3]) - time.time() * 1000 - 3600000) < 60000], [["a", "new-a-1", "ref-a-1"], True])
    check("C takes over", [w.c(), w.server.hits], ["a=new-a-1", ["a"]])
    check("nothing left", [w.journals(), os.stat(w.path("logins")).st_mode & 0o777], [[], 0o600])
    passes("sign-in renewed, saved where C reads it", w)

    providers = [("anthropic", None, "ok"), ("openai-codex", "openai-codex", "ok"), ("cursor", "cursor", "jwt"), ("stencil", "stencil", "scope"),
                 ("xai", "xai", "ok"), ("kimi-coding", "kimi-coding", "ok"), ("google-antigravity", "google-antigravity", "ok")]
    for label, provider, plan in providers:
        spec = {"plan": {"n": plan}, **({"logins": ["n"]} if provider is None else {"oauth": [("n", provider)]})}
        results = []
        for who in ("c", "lean"):
            w = world(**spec)
            got = w.c(label) if who == "c" else w.lean(label)
            stored = w.read("logins").split("\t")[1:4] if provider is None else json.loads(w.read("auth.json"))["n"]
            expires = int(stored[2]) if provider is None else stored.pop("expires")
            if provider is None:
                stored = stored[:2]
            else:
                extra = stored.pop("extra", {})
                stored.update(extra)
            results.append((got, w.server.seen, stored, expires))
            w.close()
        (cg, cs, cf, ce), (lg, ls, lf, le) = results
        check(f"{label} reply", lg, cg)
        check(f"{label} request", ls, cs)
        check(f"{label} stored", lf, cf)
        assert abs(ce - le) < 60000, (label, ce, le)
        passed.append(label)
        print(f"ok  {label}: same request, reply and stored login as C ({len(ls)} request{'s' if len(ls) > 1 else ''})")

    w = world(logins=["a"])
    w.server.gate.clear()
    first = w.start(op="token", provider="anthropic")
    assert w.server.arrived.wait(10)
    check("no secret in argv", [c[1][1:] for c in w.curls()], [[b"-q", b"-K", b"-"]])
    check("journal is private", [os.stat(w.path(n)).st_mode & 0o777 for n in w.journals()], [0o600, 0o600])
    second = w.start(op="token", provider="anthropic")
    time.sleep(0.3)
    w.server.gate.set()
    check("two processes", [w.done(first), w.done(second), w.server.hits], ["a=new-a-1", "a=new-a-1", ["a"]])
    passes("two Lean processes, one renewal", w)

    w = world(logins=["a"])
    w.server.gate.clear()
    other = subprocess.Popen([w.binary_c, "--direct", "token", "anthropic", "--json"], env=w.env, stdout=subprocess.PIPE, text=True)
    w.children.append(other)
    assert w.server.arrived.wait(10)
    mine = w.start(op="token", provider="anthropic")
    time.sleep(0.3)
    w.server.gate.set()
    check("C and Lean", [json.loads(other.communicate()[0])["access"], w.done(mine), w.server.hits], ["new-a-1", "a=new-a-1", ["a"]])
    passes("C and Lean at once share the renewal lock", w)

    w = world(logins=["a"])
    w.server.gate.clear()
    victim = w.start(op="token", provider="anthropic")
    assert w.server.arrived.wait(10)
    victim.kill()
    victim.wait()
    lock = [n for n in os.listdir(f"{w.root}/state") if n.startswith("refresh-login-")]
    check("orphan keeps the lock", [len(w.curls()), w.locked(lock[0])], [1, True])
    after = w.start(op="token", provider="anthropic")
    time.sleep(0.5)
    check("waits, does not ask again", [after.poll(), w.server.hits], [None, ["a"]])
    w.server.gate.set()
    check("recovered", [w.done(after), w.server.hits, w.read("logins").split("\t")[2], w.journals()], ["a=new-a-1", ["a"], "ref-a-1", []])
    passes("CRASH killed after the provider issued, before the reply arrived: token kept", w)

    for kind, spec, provider, data_lock in [("sign-in", {"logins": ["a"]}, "anthropic", "logins.lock"),
                                             ("OAuth", {"oauth": [("a", "openai-codex")]}, "openai-codex", "auth.json.lock")]:
        w = world(**spec)
        w.server.gate.clear()
        victim = w.start(op="token", provider=provider)
        assert w.server.arrived.wait(10)
        held = w.hold(data_lock)
        w.server.gate.set()
        w.until(lambda: not w.curls() and w.journals() and os.path.getsize(w.path(w.journals()[0])) > 0, "reply on disk")
        time.sleep(0.2)
        check("blocked before saving", [victim.poll(), "ref-a-1" in w.read("logins") + w.read("auth.json")], [None, False])
        victim.kill()
        victim.wait()
        held.close()
        check("recovered", [w.lean(provider), w.server.hits, w.journals()], ["a=new-a-1", ["a"], []])
        assert "ref-a-1" in w.read("logins") + w.read("auth.json")
        passes(f"CRASH killed with the {kind} reply on disk, before it was saved: token kept", w)

    w = world(oauth=[("g1", "google-antigravity"), ("g2", "google-antigravity")], plan={"g1": "refuse"})
    w.server.gate.clear()
    victim = w.start(op="token", provider="google-antigravity")
    assert w.server.arrived.wait(10)
    held = w.hold("logins.lock")
    w.server.gate.set()
    w.until(lambda: not w.curls() and w.journals() and os.path.getsize(w.path(w.journals()[0])) > 0, "reply on disk")
    time.sleep(0.2)
    victim.kill()
    victim.wait()
    held.close()
    check("not yet recorded", w.read("limits"), "")
    check("recorded before serving", [w.lean("google-antigravity"), w.server.hits, w.journals()], ["404", ["g1"], []])
    passes("CRASH killed before recording a Google refusal: no other Google login is given", w)

    w = world(oauth=[("g1", "google-antigravity"), ("g2", "google-antigravity")], plan={"g1": "refuse"})
    check("refused", [w.lean("google-antigravity"), w.lean("google-antigravity"), w.lean("google-antigravity", only="google-antigravity:g2"), w.server.hits],
          ["error", "404", "404", ["g1"]])
    check("on disk, no hold", [w.read("limits"), w.read("disabled"), w.read("refused").split("\t")[0]],
          ["", "", "google-antigravity:g1"])
    for request in ({"op": "enable", "provider": "google"}, {"op": "forget", "id": "google-antigravity:g1"}, {"op": "enable", "provider": "google"}):
        if request["op"] == "forget":
            w.op(**request)
            continue
        error = w.error(**request)
        assert all(x in error for x in ("google-antigravity:g1", "with the program that first signed it in", "auth-router remove g1")), error
    check("still stopped", [w.lean("google-antigravity"), w.server.hits], ["404", ["g1"]])
    entries = json.loads(w.read("auth.json"))
    entries["g1"].update(access="signed-again", refresh="ref-g1-7", expires=FAR)
    w.write("auth.json", json.dumps(entries))
    check("signed in again ends the stop", [w.lean("google-antigravity"), w.server.hits], ["g1=signed-again", ["g1"]])
    passes("refused Google login: enable google is refused until that login is signed in again, which ends the stop", w)

    w = world(oauth=[("g1", "google-antigravity"), ("g2", "google-antigravity")], plan={"g1": "refuse"})
    check("refused", w.lean("google-antigravity"), "error")
    assert "google-antigravity:g1" in w.error(op="enable", provider="google")
    w.op(op="remove", name="g1")
    check("removing it ends the stop", [w.lean("google-antigravity"), w.server.hits], ["g2=new-g2-1", ["g1", "g2"]])
    passes("refused Google login: removing it ends the stop", w)

    w = world(oauth=[("g1", "google-antigravity"), ("g2", "google-antigravity")], plan={"g1": "refuse"})
    check("refused", w.lean("google-antigravity"), "error")
    w.op(op="cool", id="google-antigravity:g1", reason="disabled", cooldown_ms=60000)
    check("refused and disabled answers disabled", w.lean("google-antigravity"), "429 disabled")
    w.op(op="remove", name="g1")
    check("the manual stop stays", [w.lean("google-antigravity"), w.server.hits], ["429 disabled", ["g1"]])
    w.op(op="enable", provider="google")
    check("then enable ends it", [w.lean("google-antigravity"), w.server.hits], ["g2=new-g2-1", ["g1", "g2"]])
    passes("a refused login that was also switched off stays off until enable google", w)

    missing = '{"error":{"code":"model_not_found"}}'
    for provider in ("antigravity-acp", "google-antigravity", "google-gemini-cli"):
        spec = {"acp": [("g1", True), ("g2", True)]} if provider == "antigravity-acp" else {"oauth": [("g1", provider), ("g2", provider)], "expires": FAR}
        first = "g1=" if provider == "antigravity-acp" else "g1=old-g1"
        second = first.replace("g1", "g2")
        cool = {"op": "cool", "id": f"{provider}:g1", "cooldown_ms": 600000}

        w = world(**spec)
        w.op(**cool, status=429)
        check("usage limit", w.lean(provider), second)
        passes(f"{provider}: a usage limit moves to the next Google login", w)

        w = world(keys=[("k1", "deepseek")], **spec)
        w.op(**cool, status=402)
        check("402", [w.lean(provider), w.lean(provider, only=f"{provider}:g2"), w.lean(provider, prefer="g2"), w.lean("deepseek")],
              ["429", "429", "429", "k1="])
        passes(f"{provider}: 402 stops Google, not another provider", w)

        w = world(**spec)
        w.op(**cool, model="m1", status=404, body=missing)
        check("404", [w.lean(provider, model="m1"), w.lean(provider, model="m1", only=f"{provider}:g2"),
                      w.lean(provider, model="m1", rotate_from="g1"), w.lean(provider, model="m2")], ["404", "404", "404", first])
        passes(f"{provider}: model_not_found gives that model to no other Google login", w)

        w = world(**spec)
        check("rotate_from", w.lean(provider, rotate_from="g1"), first)
        w.op(**cool, reason="disabled")
        check("disabled", [w.lean(provider), w.lean(provider, only=f"{provider}:g2")], ["429 disabled", "429 disabled"])
        passes(f"{provider}: rotate_from does not switch, a disabled hold stops all of it", w)

    w = world(acp=[("g1", False), ("g2", True)])
    check("signed out", [w.lean("antigravity-acp"), w.lean("antigravity-acp", only="antigravity-acp:g2")], ["404", "404"])
    passes("a signed-out Google login stops Google, also when the other is named", w)

    w = world(acp=[("g1", False), ("g2", True)])
    with open(f"{w.root}/.local/share/omp/antigravity-acp/g1/crest-login.json", "w") as f:
        f.write('{"version": 2}')
    check("never signed in", w.lean("antigravity-acp"), "g2=")
    passes("a Google login that never signed in is skipped", w)

    w = world(keys=[("deepseek", "deepseek"), ("d2", "deepseek"), ("a1", "anthropic")])
    for only in ("d2", "deepseek:d3", "anthropic:a1", "deepseek:d2,deepseek:typo", "typo,deepseek:d2", ","):
        assert "--only" in w.error(op="token", provider="deepseek", only=only), only
    assert "--only" in w.error(op="route", routes=[{"provider": "deepseek"}], only="d2")
    check("named", [w.lean("deepseek", only="deepseek:d2"), w.lean("deepseek", only="deepseek")], ["d2=", "deepseek="])
    w.op(op="cool", id="deepseek:deepseek", status=402, cooldown_ms=600000)
    w.op(op="cool", id="deepseek", status=402, cooldown_ms=600000)
    check("API keys fail over after 402", w.lean("deepseek"), "d2=")
    passes("--only that names no login is an error; API keys are as before", w)

    w = world(logins=["a", "b"], plan={"a": "refuse"})
    check("falls through", [w.lean(), w.lean(), w.server.hits], ["b=new-b-1", "b=new-b-1", ["a", "b"]])
    w.write("logins", w.read("logins").replace("ref-a-0", "ref-a-7").replace("old-a\t", "signed-again\t").replace("ref-a-7\t1000", f"ref-a-7\t{FAR}"))
    check("a new sign-in ends it", [w.lean(), w.server.hits], ["a=signed-again", ["a", "b"]])
    passes("refused sign-in is set aside across runs, until signed in again", w)

    w = world(oauth=[("g1", "google-antigravity"), ("g2", "google-antigravity")], plan={"g1": "refuse"})
    w.server.gate.clear()
    first = w.start(op="token", provider="google-antigravity")
    assert w.server.arrived.wait(10)
    second = w.start(op="token", provider="google-antigravity")
    time.sleep(0.3)
    w.server.gate.set()
    check("waiter does not ask again", [w.done(first), w.done(second), w.server.hits], ["error", "error", ["g1"]])
    passes("a caller waiting on a refused Google renewal does not send it again", w)

    w = world(logins=["a", "b"], plan={"a": "refuse"})
    w.server.gate.clear()
    first = w.start(op="token", provider="anthropic")
    assert w.server.arrived.wait(10)
    second = w.start(op="token", provider="anthropic")
    time.sleep(0.3)
    w.server.gate.set()
    check("waiter moves on", [w.done(first), w.done(second), sorted(w.server.hits)], ["b=new-b-1", "b=new-b-1", ["a", "b"]])
    passes("a caller waiting on a refused sign-in moves on without sending it again", w)

    w = world(oauth=[("g1", "google-antigravity")])
    held = w.hold(f"refresh-oauth-{hashlib.sha256(b'g1').hexdigest()}.lock")
    waiting = w.start(op="token", provider="google-antigravity")
    time.sleep(0.3)
    w.op(op="cool", id="google-antigravity:g1", reason="disabled", cooldown_ms=60000)
    held.close()
    check("no call once disabled", [w.done(waiting), w.server.hits], ["429 disabled", []])
    passes("Google disabled while waiting to renew: Google is not called", w)

    w = world(logins=["a", "b"], plan={"a": "down"})
    check("transient", [w.lean(), w.lean(), w.server.hits, w.journals(), w.read("refused")], ["error", "error", ["a", "a"], [], ""])
    passes("server error: reported, retried next time, nothing set aside", w)

    w = world(logins=["a"])
    w.server.gate.clear()
    waiter = w.start(op="token", provider="anthropic")
    assert w.server.arrived.wait(10)
    w.write("logins", f"a\tsigned-again\tref-a-9\t{FAR}\t0\t\n")
    w.server.gate.set()
    check("newer sign-in wins", [w.done(waiter), w.read("logins").split("\t")[1:3]], ["a=signed-again", ["signed-again", "ref-a-9"]])
    passes("signed in again while renewing: the newer tokens are not overwritten", w)

    w = world(logins=["a"])
    w.server.gate.clear()
    victim = subprocess.Popen([w.binary_c, "--direct", "token", "anthropic", "--json"], env=w.env, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, start_new_session=True)
    w.children.append(victim)
    assert w.server.arrived.wait(10)
    victim.kill()
    victim.wait()
    w.server.gate.set()
    check("C loses it", [w.c(), w.server.hits, w.read("logins").split("\t")[2]], ["404", ["a", "a"], "ref-a-0"])
    passes("control: the C binary killed at the same point loses the token", w)

    w = world(logins=["a"])
    w.server.gate.clear()
    victim = w.start(op="token", provider="anthropic")
    assert w.server.arrived.wait(10)
    for pid, _ in w.curls():
        os.kill(pid, signal.SIGKILL)
    victim.kill()
    victim.wait()
    w.server.gate.set()
    check("lost", [w.lean(), w.server.hits, w.read("refused").split("\t")[0]], ["404", ["a", "a"], "anthropic:a"])
    passes("limit: with curl killed too, the issued token is lost and the login is set aside", w)

    print(f"RENEW PASS scenarios={len(passed)}")


main()
