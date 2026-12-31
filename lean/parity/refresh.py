import http.server
import json
import os
import socket
import subprocess
import sys
import tempfile
import threading
import time
import urllib.parse


class Tokens(http.server.BaseHTTPRequestHandler):
    def do_POST(self):
        raw = self.rfile.read(int(self.headers["content-length"])).decode()
        body = json.loads(raw) if raw.startswith("{") else dict(urllib.parse.parse_qsl(raw))
        name = body["refresh_token"].removeprefix("ref-")
        server = self.server
        server.hits.append(name)
        server.arrived.set()
        assert server.gate.wait(10)
        status = server.plan[name]
        reply = {200: {"access_token": f"new-{name}", "refresh_token": f"ref2-{name}", "expires_in": 3600},
                 400: {"error": "invalid_grant", "error_description": "Refresh token expired"},
                 500: {"error": "server_error"}}[status]
        data = json.dumps(reply).encode()
        self.send_response(status)
        self.send_header("content-length", str(len(data)))
        self.end_headers()
        self.wfile.write(data)

    def log_message(self, *args):
        pass


class Daemon:
    def __init__(self, binary, build, logins, plan, google=()):
        self.dir = tempfile.TemporaryDirectory(dir=build)
        root = self.dir.name
        os.mkdir(f"{root}/state", 0o700)
        with open(f"{root}/state/logins", "w") as f:
            f.write("".join(f"{n}\told-{n}\tref-{n}\t1000\t0\t\n" for n in logins))
        entries = {n: {"provider": "google-antigravity", "type": "oauth", "access": f"old-{n}", "refresh": f"ref-{n}", "expires": 1000} for n in google}
        with open(f"{root}/state/auth.json", "w") as f:
            json.dump(entries, f)
        self.server = http.server.ThreadingHTTPServer(("127.0.0.1", 0), Tokens)
        self.server.plan, self.server.hits = plan, []
        self.server.gate, self.server.arrived = threading.Event(), threading.Event()
        self.server.gate.set()
        threading.Thread(target=self.server.serve_forever, daemon=True).start()
        env = {"HOME": root, "AUTH_ROUTER_STATE_DIR": f"{root}/state",
               "CREST_AUTH_TOKEN_URL": f"http://127.0.0.1:{self.server.server_port}/t",
               "GOOGLE_OAUTH_TOKEN_URL": f"http://127.0.0.1:{self.server.server_port}/g"}
        self.sock = f"{root}/s"
        self.process = subprocess.Popen([binary, "daemon", "--socket", self.sock, "--no-bg-refresh"],
                                        env=env, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        for _ in range(500):
            if os.path.exists(self.sock):
                break
            time.sleep(0.01)

    def send(self, **request):
        c = socket.socket(socket.AF_UNIX)
        c.settimeout(10)
        c.connect(self.sock)
        c.sendall(json.dumps({"v": 1, **request}).encode() + b"\n")
        return c

    def read(self, c):
        data = b""
        while not data.endswith(b"\n"):
            data += c.recv(65536)
        c.close()
        reply = json.loads(data)
        if not reply["ok"]:
            return "error"
        if reply["http_status"] != 200:
            return str(reply["http_status"])
        return f"{reply['login_id']}={reply['access']}"

    def ask(self, provider="anthropic"):
        return self.read(self.send(op="token", provider=provider))

    def close(self):
        self.process.terminate()
        self.process.wait()
        self.server.shutdown()
        self.server.server_close()
        self.dir.cleanup()


def lean(build, logins, events, google=()):
    lines = [["reset"]] + [["cred", n, "anthropic", f"anthropic:{n}", "login", "1", "0"] for n in logins]
    lines += [["cred", n, "google-antigravity", f"google-antigravity:{n}", "oauth", "1", "0"] for n in google]
    ask = ["ev", "1000000", "full", "ask", "-", "", "", "", "", "", "0"]
    for e in events:
        if e == "ask":
            lines += [["route", "0", "anthropic", ""], ask]
        elif e == "google":
            lines += [["route", "0", "google-antigravity", ""], ask]
        elif e == "disable":
            lines += [["ev", "1000000", "restricted", "disable", "anthropic:a", "", "3600000"]]
        else:
            name, result = e
            full = f"google-antigravity:{name}" if name in google else f"anthropic:{name}"
            lines += [["ev", "1000000", "daemon", "renewed", full, "0", result, "-"]]
    text = "".join("\t".join(x) + "\n" for x in lines)
    out = subprocess.run([f"{build}/policy-lean"], input=text, capture_output=True, text=True, check=True).stdout
    seen = []
    for line in out.split("\n"):
        f = line.split("\t")
        if f[0] == "reply":
            seen.append(f"reply {f[4]}" if f[3] == "1" else f"reply {f[2]}")
        elif f[0] in ("renew", "signInAgain", "renewFailed"):
            seen.append(f"{f[0]} {f[1] if f[0] != 'renewFailed' else f[2]}".replace("google-antigravity:", "").replace("anthropic:", ""))
        assert f[0] != "bad", out
    return seen


def main():
    build = sys.argv[1]
    binary = f"{build}/auth-router-c"
    rows = []

    def row(name, c, l, expect_c, expect_lean):
        assert c == expect_c, (name, "C", c)
        assert l == expect_lean, (name, "Lean", l)
        rows.append(f"{name}: C {c} | Lean {l}")

    d = Daemon(binary, build, ["a"], {"a": 200})
    row("renewal succeeds", [d.ask(), d.server.hits], lean(build, ["a"], ["ask", ("a", "ok")]),
        ["a=new-a", ["a"]], ["renew a", "reply a"])
    d.close()

    d = Daemon(binary, build, ["a"], {"a": 200})
    d.server.gate.clear()
    first = d.send(op="token", provider="anthropic")
    assert d.server.arrived.wait(5)
    second = d.send(op="token", provider="anthropic")
    time.sleep(0.2)
    d.server.gate.set()
    got = [d.read(first), d.read(second), d.server.hits]
    row("two callers, one renewal", got, lean(build, ["a"], ["ask", "ask", ("a", "ok")]),
        ["a=new-a", "a=new-a", ["a"]], ["renew a", "reply a", "reply a"])
    d.close()

    d = Daemon(binary, build, ["a", "b"], {"a": 500, "b": 200})
    row("transient 500", [d.ask()], lean(build, ["a", "b"], ["ask", ("a", "failed")]),
        ["error"], ["renew a", "renewFailed a"])
    d.close()

    d = Daemon(binary, build, ["a", "b"], {"a": 400, "b": 200})
    row("invalid_grant with another login ready", [d.ask(), d.ask(), d.server.hits],
        lean(build, ["a", "b"], ["ask", ("a", "refused"), ("b", "ok"), "ask"]),
        ["b=new-b", "b=new-b", ["a", "b"]],
        ["renew a", "signInAgain a", "renew b", "reply b", "reply b"])
    d.close()

    d = Daemon(binary, build, ["a", "b"], {"a": 400, "b": 400})
    row("invalid_grant on every login", [d.ask()],
        lean(build, ["a", "b"], ["ask", ("a", "refused"), ("b", "refused")]),
        ["404"], ["renew a", "signInAgain a", "renew b", "signInAgain b", "reply 404"])
    d.close()

    d = Daemon(binary, build, ["a"], {"a": 200})
    d.server.gate.clear()
    waiter = d.send(op="token", provider="anthropic")
    assert d.server.arrived.wait(5)
    d.send(op="cool", id="anthropic:a", duration="3600000", reason="disabled").close()
    time.sleep(0.2)
    d.server.gate.set()
    got = [d.read(waiter), d.ask()]
    row("disabled while renewal in flight", got, lean(build, ["a"], ["ask", "disable", ("a", "ok")]),
        ["429", "429"], ["renew a", "reply 429"])
    d.close()

    d = Daemon(binary, build, [], {"g1": 400, "g2": 200}, google=["g1", "g2"])
    got = [d.ask("google-antigravity"), d.ask("google-antigravity"), d.server.hits]
    row("refused Google login, plain request", got,
        lean(build, [], ["google", ("g1", "refused"), "google"], google=["g1", "g2"]),
        ["error", "error", ["g1"]],
        ["renew g1", "signInAgain g1", "renewFailed g1", "reply 404"])
    d.close()

    print("\n".join(rows))
    print(f"REFRESH PASS scenarios={len(rows)}")


main()
