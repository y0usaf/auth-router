import json
import os
import subprocess
import sys
import tempfile


def main():
    build = sys.argv[1]
    cases = [("", ""), ("", "deepseek:d2"), ("deepseek", "")]
    routes = [("deepseek", "deepseek-chat"), ("anthropic", "claude")]
    keys = [("deepseek", "d1"), ("deepseek", "d2"), ("anthropic", "a1")]
    with tempfile.TemporaryDirectory(dir=build) as root:
        env = {"HOME": root, "AUTH_ROUTER_STATE_DIR": f"{root}/state"}

        def c(*args):
            p = subprocess.run([f"{build}/auth-router-c", "--direct", *args], env=env, capture_output=True, text=True, check=True)
            return p.stdout

        for provider, name in keys:
            c("add", provider, name, f"sk-{name}")
        expected = []
        for exclude, only in cases:
            args = ["route", *[f"{p}:{m}" for p, m in routes], "--now-ms", "1000", "--json"]
            args += ["--exclude-provider", exclude] if exclude else []
            args += ["--only", only] if only else []
            r = json.loads(c(*args))
            expected.append((r["provider"], r["login_id"], r["model"], r["route_rank"]))
    lines = [["reset"]] + [["cred", n, p, f"{p}:{n}", "apiKey", "1", "-"] for p, n in keys]
    for exclude, only in cases:
        lines += [["route", str(i), p, m] for i, (p, m) in enumerate(routes)]
        lines += [["ev", "1000", "full", "ask", "-", exclude, "", "", "", only, "1"]]
    text = "".join("\t".join(x) + "\n" for x in lines)
    out = subprocess.run([f"{build}/policy-lean"], input=text, capture_output=True, text=True, check=True).stdout
    got = [(f[5], f[4], f[6], int(f[7])) for f in (x.split("\t") for x in out.split("\n")) if f[0] == "reply"]
    assert got == expected, (got, expected)
    print(f"ORACLE PARITY PASS cases={len(cases)} " + " ".join(f"{p}:{n}" for p, n, _, _ in got))


main()
