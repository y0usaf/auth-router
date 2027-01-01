import concurrent.futures
import fcntl
import http.server
import json
import os
import pty
import re
import select
import shutil
import signal
import socket
import ssl
import stat
import struct
import subprocess
import sys
import tempfile
import termios
import threading
import time


def run_cmd(bin_path, args, env=None, check=True):
    clean_env = {"PATH": os.environ.get("PATH", "/usr/bin:/bin")}
    if env:
        clean_env.update(env)
    p = subprocess.run(
        [bin_path] + args,
        env=clean_env,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
        timeout=30,
    )
    if check and p.returncode != 0:
        raise AssertionError(
            f"cmd failed ({p.returncode}): {args}\nstdout={p.stdout}\nstderr={p.stderr}"
        )
    return p


def unix_rpc_raw(sock_path, line):
    s = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
    s.settimeout(10)
    s.connect(sock_path)
    s.sendall((line + "\n").encode())
    buf = b""
    while b"\n" not in buf:
        chunk = s.recv(4096)
        if not chunk:
            break
        buf += chunk
    s.close()
    return json.loads(buf.decode().strip())


def gen_self_signed_cert(tmp_dir, name, cn="localhost", san="DNS:localhost,IP:127.0.0.1", key_args=None):
    key = os.path.join(tmp_dir, f"{name}.key")
    crt = os.path.join(tmp_dir, f"{name}.crt")
    cfg = os.path.join(tmp_dir, f"{name}.cnf")
    with open(cfg, "w") as f:
        f.write(
            "[req]\n"
            "distinguished_name=dn\n"
            "x509_extensions=v3_req\n"
            "prompt=no\n"
            "[dn]\n"
            f"CN={cn}\n"
            "[v3_req]\n"
            f"subjectAltName={san}\n"
            "basicConstraints=CA:TRUE\n"
        )
    kargs = key_args if key_args is not None else ["-newkey", "rsa:2048"]
    subprocess.run(
        [
            "openssl",
            "req",
            "-x509",
            *kargs,
            "-keyout",
            key,
            "-out",
            crt,
            "-days",
            "2",
            "-nodes",
            "-config",
            cfg,
        ],
        check=True,
        stdout=subprocess.DEVNULL,
        stderr=subprocess.DEVNULL,
    )
    return crt, key


def start_https_token_server(crt, key, delay_s=0.0, chunked=False, tls_version=None):
    state = {"count": 0, "lock": threading.Lock(), "ua_headers": []}

    class Handler(http.server.BaseHTTPRequestHandler):
        def log_message(self, fmt, *args):
            pass

        def do_POST(self):
            length = int(self.headers.get("Content-Length", "0"))
            _ = self.rfile.read(length) if length > 0 else b""
            if delay_s > 0:
                time.sleep(delay_s)
            uas = self.headers.get_all("User-Agent") or []
            with state["lock"]:
                state["ua_headers"].append(list(uas))
                state["count"] += 1
                n = state["count"]
            payload = json.dumps(
                {
                    "access_token": f"fresh-tok-{n}",
                    "refresh_token": f"fresh-ref-{n}",
                    "expires_in": 3600,
                }
            ).encode()
            self.send_response(200)
            self.send_header("Content-Type", "application/json")
            if chunked:
                self.send_header("Transfer-Encoding", "chunked")
                self.end_headers()
                mid = len(payload) // 2
                for part in (payload[:mid], payload[mid:]):
                    self.wfile.write(f"{len(part):x}\r\n".encode() + part + b"\r\n")
                self.wfile.write(b"0\r\n\r\n")
            else:
                self.send_header("Content-Length", str(len(payload)))
                self.end_headers()
                self.wfile.write(payload)

    srv = http.server.ThreadingHTTPServer(("127.0.0.1", 0), Handler)
    ctx = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER)
    if tls_version is not None:
        ctx.minimum_version = tls_version
        ctx.maximum_version = tls_version
    ctx.load_cert_chain(certfile=crt, keyfile=key)
    srv.socket = ctx.wrap_socket(srv.socket, server_side=True)
    port = srv.server_address[1]
    t = threading.Thread(target=srv.serve_forever, daemon=True)
    t.start()
    return srv, port, state


def start_raw_tls_server(crt, key, raw_response):
    lsock = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
    lsock.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
    lsock.bind(("127.0.0.1", 0))
    lsock.listen(5)
    port = lsock.getsockname()[1]
    ctx = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER)
    ctx.load_cert_chain(certfile=crt, keyfile=key)
    stop_ev = threading.Event()

    def run():
        lsock.settimeout(0.2)
        while not stop_ev.is_set():
            try:
                conn, _ = lsock.accept()
            except socket.timeout:
                continue
            except OSError:
                break
            try:
                tls = ctx.wrap_socket(conn, server_side=True)
                tls.settimeout(2.0)
                try:
                    tls.recv(4096)
                except Exception:
                    pass
                tls.sendall(raw_response)
                try:
                    tls.shutdown(socket.SHUT_RDWR)
                except Exception:
                    pass
                tls.close()
            except Exception:
                try:
                    conn.close()
                except Exception:
                    pass

    t = threading.Thread(target=run, daemon=True)
    t.start()
    return lsock, stop_ev, port


def read_proc_rss_kib(pid):
    vm_rss = 0
    vm_hwm = 0
    with open(f"/proc/{pid}/status") as f:
        for line in f:
            if line.startswith("VmRSS:"):
                vm_rss = int(line.split()[1])
            elif line.startswith("VmHWM:"):
                vm_hwm = int(line.split()[1])
    return vm_rss, vm_hwm


def read_proc_cpu_ticks(pid):
    with open(f"/proc/{pid}/stat") as f:
        parts = f.read().rsplit(")", 1)[1].split()
    return int(parts[11]) + int(parts[12])


def wait_for_daemon(bin_path, sock_path, env):
    for _ in range(60):
        p = run_cmd(bin_path, ["--socket", sock_path, "ping"], env=env, check=False)
        if p.returncode == 0:
            return json.loads(p.stdout)
        time.sleep(0.05)
    raise AssertionError("daemon did not become ready")


def test_static_binary(bin_path):
    pd = subprocess.run(["readelf", "-d", bin_path], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, check=True)
    needed = [ln.strip() for ln in pd.stdout.splitlines() if "(NEEDED)" in ln]
    assert not needed, f"binary has dynamic NEEDED entries: {needed}"

    pl = subprocess.run(["readelf", "-l", bin_path], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, check=True)
    interp = [ln.strip() for ln in pl.stdout.splitlines() if "INTERP" in ln]
    assert not interp, f"binary has PT_INTERP header: {interp}"

    pldd = subprocess.run(["ldd", bin_path], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    combined = (pldd.stdout + "\n" + pldd.stderr).lower()
    assert "not a dynamic executable" in combined or "statically linked" in combined, combined
    print("PASS fully static binary (0 DT_NEEDED, no PT_INTERP)")


def test_tls_and_chunked(bin_path, tmp_dir):
    crt1, key1 = gen_self_signed_cert(tmp_dir, "ca1")
    crt2, _ = gen_self_signed_cert(tmp_dir, "ca2")

    srv, port, st = start_https_token_server(crt1, key1, delay_s=0.0, chunked=True)
    try:
        sdir = os.path.join(tmp_dir, "tls_state")
        os.makedirs(sdir, mode=0o700, exist_ok=True)
        with open(os.path.join(sdir, "logins"), "w") as f:
            f.write("main\told-tok\tref-tok\t1000\t0\t\n")

        bad_env = {
            "AUTH_ROUTER_STATE_DIR": sdir,
            "CREST_AUTH_TOKEN_URL": f"https://localhost:{port}/token",
            "SSL_CERT_FILE": crt2,
        }
        p_bad = run_cmd(bin_path, ["--direct", "token", "anthropic", "claude-opus-5-5", "--json"], env=bad_env, check=False)
        assert p_bad.returncode != 0, "untrusted cert must fail"
        assert "certificate" in p_bad.stderr.lower() or "tls" in p_bad.stderr.lower(), p_bad.stderr

        good_env = {
            "AUTH_ROUTER_STATE_DIR": sdir,
            "CREST_AUTH_TOKEN_URL": f"https://localhost:{port}/token",
            "SSL_CERT_FILE": crt1,
        }
        p_ok = run_cmd(bin_path, ["--direct", "token", "anthropic", "claude-opus-5-5", "--json"], env=good_env)
        data = json.loads(p_ok.stdout)
        assert data["ok"] is True
        assert data["access"] == "fresh-tok-1"
        assert st["count"] == 1
    finally:
        srv.shutdown()
        srv.server_close()

    ec_crt, ec_key = gen_self_signed_cert(
        tmp_dir, "ca_ec", key_args=["-newkey", "ec", "-pkeyopt", "ec_paramgen_curve:prime256v1"]
    )
    cases = [
        ("rsa_tls12", crt1, key1, ssl.TLSVersion.TLSv1_2),
        ("rsa_tls13", crt1, key1, ssl.TLSVersion.TLSv1_3),
        ("ec_tls12", ec_crt, ec_key, ssl.TLSVersion.TLSv1_2),
        ("ec_tls13", ec_crt, ec_key, ssl.TLSVersion.TLSv1_3),
    ]
    for cname, ccrt, ckey, tver in cases:
        csrv, cport, cst = start_https_token_server(ccrt, ckey, delay_s=0.0, chunked=False, tls_version=tver)
        try:
            csdir = os.path.join(tmp_dir, f"tls_{cname}")
            os.makedirs(csdir, mode=0o700, exist_ok=True)
            with open(os.path.join(csdir, "logins"), "w") as f:
                f.write("main\told-tok\tref-tok\t1000\t0\t\n")
            p_untrusted = run_cmd(
                bin_path,
                ["--direct", "token", "anthropic", "claude-opus-5-5", "--json"],
                env={
                    "AUTH_ROUTER_STATE_DIR": csdir,
                    "CREST_AUTH_TOKEN_URL": f"https://localhost:{cport}/token",
                    "SSL_CERT_FILE": crt2,
                },
                check=False,
            )
            assert p_untrusted.returncode != 0, f"{cname}: untrusted cert must fail"
            assert "certificate verification failed" in p_untrusted.stderr.lower(), f"{cname}: {p_untrusted.stderr}"
            p_good = run_cmd(
                bin_path,
                ["--direct", "token", "anthropic", "claude-opus-5-5", "--json"],
                env={
                    "AUTH_ROUTER_STATE_DIR": csdir,
                    "CREST_AUTH_TOKEN_URL": f"https://localhost:{cport}/token",
                    "SSL_CERT_FILE": ccrt,
                },
            )
            cdata = json.loads(p_good.stdout)
            assert cdata["ok"] is True and cdata["access"] == "fresh-tok-1", cdata
            assert cst["count"] == 1
        finally:
            csrv.shutdown()
            csrv.server_close()

    print("PASS tls 1.2 + tls 1.3 (RSA + ECDSA) + chunked HTTPS + untrusted cert rejection")


def test_http_tls_adversarial(bin_path, tmp_dir):
    crt, key = gen_self_signed_cert(tmp_dir, "adv_ca")
    sdir = os.path.join(tmp_dir, "adv_http_state")
    os.makedirs(sdir, mode=0o700, exist_ok=True)
    with open(os.path.join(sdir, "logins"), "w") as f:
        f.write("main\told-tok\tref-tok\t1000\t0\t\n")

    raw_overflow = (
        b"HTTP/1.1 200 OK\r\n"
        b"Transfer-Encoding: chunked\r\n\r\n"
        b"ffffffffffffffff\r\nboom\r\n0\r\n\r\n"
    )
    ls1, ev1, port1 = start_raw_tls_server(crt, key, raw_overflow)
    try:
        env1 = {
            "AUTH_ROUTER_STATE_DIR": sdir,
            "CREST_AUTH_TOKEN_URL": f"https://localhost:{port1}/token",
            "SSL_CERT_FILE": crt,
        }
        p1 = run_cmd(bin_path, ["--direct", "token", "anthropic", "claude-opus-5-5", "--json"], env=env1, check=False)
        assert p1.returncode != 0, "chunked overflow must fail"
        assert "chunked" in p1.stderr.lower(), p1.stderr
    finally:
        ev1.set()
        ls1.close()

    raw_trunc = (
        b"HTTP/1.1 200 OK\r\n"
        b"Content-Type: application/json\r\n"
        b"Content-Length: 200\r\n\r\n"
        b"{\"access_token\":\"x\"}"
    )
    ls2, ev2, port2 = start_raw_tls_server(crt, key, raw_trunc)
    try:
        env2 = {
            "AUTH_ROUTER_STATE_DIR": sdir,
            "CREST_AUTH_TOKEN_URL": f"https://localhost:{port2}/token",
            "SSL_CERT_FILE": crt,
        }
        p2 = run_cmd(bin_path, ["--direct", "token", "anthropic", "claude-opus-5-5", "--json"], env=env2, check=False)
        assert p2.returncode != 0, "truncated Content-Length must fail"
        assert "truncated" in p2.stderr.lower(), p2.stderr
    finally:
        ev2.set()
        ls2.close()

    wrong_crt, wrong_key = gen_self_signed_cert(
        tmp_dir, "wrong_host", cn="other.example.com", san="DNS:other.example.com"
    )
    srv3, port3, _ = start_https_token_server(wrong_crt, wrong_key)
    try:
        env3 = {
            "AUTH_ROUTER_STATE_DIR": sdir,
            "CREST_AUTH_TOKEN_URL": f"https://localhost:{port3}/token",
            "SSL_CERT_FILE": wrong_crt,
        }
        p3 = run_cmd(bin_path, ["--direct", "token", "anthropic", "claude-opus-5-5", "--json"], env=env3, check=False)
        assert p3.returncode != 0, "wrong hostname cert must fail even when CA is trusted"
        assert "certificate" in p3.stderr.lower() or "tls" in p3.stderr.lower(), p3.stderr
    finally:
        srv3.shutdown()
        srv3.server_close()

    env4 = {
        "AUTH_ROUTER_STATE_DIR": sdir,
        "CREST_AUTH_TOKEN_URL": f"https://localhost:{port1}/token\r\nX-Injected: 1",
        "SSL_CERT_FILE": crt,
    }
    p4 = run_cmd(bin_path, ["--direct", "token", "anthropic", "claude-opus-5-5", "--json"], env=env4, check=False)
    assert p4.returncode != 0, "CRLF injection in URL must fail"
    assert "invalid" in p4.stderr.lower(), p4.stderr

    print("PASS adversarial HTTP/TLS (chunked overflow, truncated body, wrong hostname, CRLF injection)")


def test_daemon_full(bin_path, tmp_dir):
    crt, key = gen_self_signed_cert(tmp_dir, "dcert")
    srv, port, st = start_https_token_server(crt, key, delay_s=0.25, chunked=False)
    sdir = os.path.join(tmp_dir, "daemon_state")
    os.makedirs(sdir, mode=0o700, exist_ok=True)
    sock = os.path.join(tmp_dir, "router.sock")
    rsock = os.path.join(tmp_dir, "restricted.sock")

    stale = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
    stale.bind(sock)
    stale.close()
    assert os.path.exists(sock)

    with open(os.path.join(sdir, "logins"), "w") as f:
        f.write("acct1\texpired-tok\tref-acct1\t1000\t0\t\n")

    denv = {
        "PATH": os.environ.get("PATH", "/usr/bin:/bin"),
        "AUTH_ROUTER_STATE_DIR": sdir,
        "CREST_AUTH_TOKEN_URL": f"https://localhost:{port}/token",
        "AUTH_ROUTER_CA_FILE": crt,
    }
    proc = subprocess.Popen(
        [
            bin_path,
            "daemon",
            "--socket",
            sock,
            "--restricted-socket",
            rsock,
            "--restricted-mode",
            "0660",
            "--state-dir",
            sdir,
            "--no-bg-refresh",
        ],
        env=denv,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
    )
    try:
        ping = wait_for_daemon(bin_path, sock, denv)
        assert ping["ok"] is True and ping["v"] == 1

        assert stat.S_IMODE(os.stat(sock).st_mode) == 0o600
        assert stat.S_IMODE(os.stat(rsock).st_mode) == 0o660

        bad_v = unix_rpc_raw(sock, json.dumps({"v": 2, "op": "ping"}))
        assert bad_v["ok"] is False and "wire version" in bad_v["error"]
        no_v = unix_rpc_raw(sock, json.dumps({"op": "ping"}))
        assert no_v["ok"] is False and "wire version" in no_v["error"]

        with concurrent.futures.ThreadPoolExecutor(max_workers=3) as ex:
            futs = [
                ex.submit(
                    run_cmd,
                    bin_path,
                    ["--socket", sock, "token", "anthropic", "claude-opus-5-5", "--json"],
                    denv,
                )
                for _ in range(3)
            ]
            results = [json.loads(f.result().stdout) for f in futs]
        for r in results:
            assert r["ok"] is True
            assert r["access"] == "fresh-tok-1"
            assert "refresh" not in r
        assert st["count"] == 1, f"expected 1 serialized refresh, got {st['count']}"

        r_ping = unix_rpc_raw(rsock, json.dumps({"v": 1, "op": "ping"}))
        assert r_ping["ok"] is True
        r_status = unix_rpc_raw(rsock, json.dumps({"v": 1, "op": "status"}))
        assert r_status["ok"] is True
        assert "ref-acct1" not in json.dumps(r_status)
        r_tok = unix_rpc_raw(rsock, json.dumps({"v": 1, "op": "token", "provider": "anthropic", "model": "claude-opus-5-5"}))
        assert r_tok["ok"] is True and r_tok["access"] == "fresh-tok-1"
        assert "refresh" not in r_tok

        for forbidden_op in (
            {"v": 1, "op": "add", "provider": "deepseek", "name": "ds", "key": "sk-1"},
            {"v": 1, "op": "remove", "name": "acct1"},
            {"v": 1, "op": "order", "names": ["acct1"]},
            {"v": 1, "op": "export"},
        ):
            r_deny = unix_rpc_raw(rsock, json.dumps(forbidden_op))
            assert r_deny["ok"] is False and "restricted" in r_deny["error"]

        p_add = run_cmd(bin_path, ["--socket", sock, "add", "deepseek", "ds1", "sk-ds-1234567890"], env=denv)
        assert p_add.returncode == 0
        p_cool = run_cmd(bin_path, ["--socket", sock, "cool", "anthropic:acct1", "claude-opus-5-5", "32m17s"], env=denv)
        cd = json.loads(p_cool.stdout)
        assert cd["ok"] is True and cd["cooldown_ms"] == 1937000

        deep_resp = unix_rpc_raw(sock, "[" * 500 + "]" * 500)
        assert deep_resp["ok"] is False, f"expected error for 500-deep JSON, got {deep_resp}"
        still_alive = unix_rpc_raw(sock, json.dumps({"v": 1, "op": "ping"}))
        assert still_alive["ok"] is True

        proc.send_signal(signal.SIGTERM)
        rc = proc.wait(timeout=5)
        assert rc == 0, f"expected clean exit 0 on SIGTERM, got {rc}"
        assert not os.path.exists(sock), "primary socket residue left"
        assert not os.path.exists(rsock), "restricted socket residue left"
        assert os.path.exists(os.path.join(sdir, "daemon.lock")), "daemon.lock must not be unlinked"

        p_fb = run_cmd(bin_path, ["--socket", sock, "--state-dir", sdir, "list", "--json"], env=denv)
        ld = json.loads(p_fb.stdout)
        assert ld["ok"] is True and ld["count"] == 2
        print("PASS daemon + stale recovery + wire v1 + serialized refresh + restricted mode + JSON depth DoS + clean shutdown + direct fallback")
    finally:
        if proc.poll() is None:
            proc.kill()
            proc.wait()
        srv.shutdown()
        srv.server_close()


def test_aba_and_half_close(bin_path, tmp_dir):
    crt, key = gen_self_signed_cert(tmp_dir, "aba_cert")
    srv, port, st = start_https_token_server(crt, key, delay_s=0.4, chunked=False)
    sdir = os.path.join(tmp_dir, "aba_state")
    os.makedirs(sdir, mode=0o700, exist_ok=True)
    sock = os.path.join(tmp_dir, "aba.sock")

    with open(os.path.join(sdir, "logins"), "w") as f:
        f.write("acct_a\texpired-a\tref-a\t1000\t0\t\n")
        f.write("acct_b\texpired-b\tref-b\t1000\t0\t\n")

    denv = {
        "PATH": os.environ.get("PATH", "/usr/bin:/bin"),
        "AUTH_ROUTER_STATE_DIR": sdir,
        "CREST_AUTH_TOKEN_URL": f"https://localhost:{port}/token",
        "AUTH_ROUTER_CA_FILE": crt,
    }
    proc = subprocess.Popen(
        [
            bin_path,
            "daemon",
            "--socket",
            sock,
            "--state-dir",
            sdir,
            "--no-bg-refresh",
        ],
        env=denv,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
    )
    try:
        wait_for_daemon(bin_path, sock, denv)

        sa = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
        sa.settimeout(5)
        sa.connect(sock)
        sa.sendall((json.dumps({"v": 1, "op": "token", "provider": "anthropic", "model": "claude-opus-5-5", "prefer": "acct_a"}) + "\n").encode())
        time.sleep(0.05)
        sa.close()

        sb = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
        sb.settimeout(5)
        sb.connect(sock)
        sb.sendall((json.dumps({"v": 1, "op": "ping"}) + "\n").encode())
        first_line = b""
        while b"\n" not in first_line:
            chunk = sb.recv(4096)
            assert chunk
            first_line += chunk
        r1 = json.loads(first_line.decode().strip())
        assert r1["ok"] is True and "access" not in r1, f"leaked token on first reply: {r1}"

        time.sleep(0.55)
        sb.sendall((json.dumps({"v": 1, "op": "ping"}) + "\n").encode())
        second_line = b""
        while b"\n" not in second_line:
            chunk = sb.recv(4096)
            assert chunk
            second_line += chunk
        lines = [ln for ln in second_line.decode().splitlines() if ln.strip()]
        assert len(lines) == 1, f"unexpected extra messages delivered to client B: {lines}"
        r2 = json.loads(lines[0])
        assert r2["ok"] is True and "access" not in r2, f"leaked token after refresh finished: {r2}"
        sb.close()

        cpu_before = read_proc_cpu_ticks(proc.pid)
        sh = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
        sh.settimeout(5)
        sh.connect(sock)
        sh.sendall((json.dumps({"v": 1, "op": "token", "provider": "anthropic", "model": "claude-opus-5-5", "prefer": "acct_b"}) + "\n").encode())
        sh.shutdown(socket.SHUT_WR)
        buf = b""
        while True:
            chunk = sh.recv(4096)
            if not chunk:
                break
            buf += chunk
        sh.close()
        cpu_after = read_proc_cpu_ticks(proc.pid)
        rh = json.loads(buf.decode().strip())
        assert rh["ok"] is True and rh["access"].startswith("fresh-tok-"), rh
        hz = os.sysconf(os.sysconf_names["SC_CLK_TCK"])
        cpu_s = (cpu_after - cpu_before) / float(hz)
        assert cpu_s < 0.15, f"half-close caused CPU spin: {cpu_s:.3f}s"

        proc.send_signal(signal.SIGTERM)
        assert proc.wait(timeout=5) == 0
        print(f"PASS ABA slot-reuse isolation + half-close without spin (cpu={cpu_s:.3f}s)")
    finally:
        if proc.poll() is None:
            proc.kill()
            proc.wait()
        srv.shutdown()
        srv.server_close()


def test_proactive_bg_refresh(bin_path, tmp_dir):
    crt, key = gen_self_signed_cert(tmp_dir, "bg_cert")
    srv, port, st = start_https_token_server(crt, key, delay_s=0.0, chunked=False)
    sdir = os.path.join(tmp_dir, "bg_state")
    os.makedirs(sdir, mode=0o700, exist_ok=True)
    sock = os.path.join(tmp_dir, "bg.sock")

    near_exp = int(time.time() * 1000) + 30000
    with open(os.path.join(sdir, "logins"), "w") as f:
        f.write(f"bg1\told-bg-tok\tref-bg1\t{near_exp}\t0\t\n")

    denv = {
        "PATH": os.environ.get("PATH", "/usr/bin:/bin"),
        "AUTH_ROUTER_STATE_DIR": sdir,
        "CREST_AUTH_TOKEN_URL": f"https://localhost:{port}/token",
        "AUTH_ROUTER_CA_FILE": crt,
        "AUTH_ROUTER_BG_CHECK_MS": "100",
        "AUTH_ROUTER_BG_LEAD_MS": "120000",
    }
    proc = subprocess.Popen(
        [
            bin_path,
            "daemon",
            "--socket",
            sock,
            "--state-dir",
            sdir,
        ],
        env=denv,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
    )
    try:
        wait_for_daemon(bin_path, sock, denv)
        for _ in range(40):
            if st["count"] >= 1:
                break
            time.sleep(0.05)
        assert st["count"] >= 1, "proactive background refresh did not fire"
        time.sleep(0.1)
        tok = unix_rpc_raw(sock, json.dumps({"v": 1, "op": "token", "provider": "anthropic", "model": "claude-opus-5-5"}))
        assert tok["ok"] is True and tok["access"] == "fresh-tok-1", tok
        assert st["count"] == 1, f"expected no extra on-demand refresh, got {st['count']}"
        proc.send_signal(signal.SIGTERM)
        assert proc.wait(timeout=5) == 0
        print("PASS proactive background refresh")
    finally:
        if proc.poll() is None:
            proc.kill()
            proc.wait()
        srv.shutdown()
        srv.server_close()


def test_unfinished_and_acp_filtering(bin_path, tmp_dir):
    sdir = os.path.join(tmp_dir, "filter_state")
    os.makedirs(sdir, mode=0o700, exist_ok=True)
    future = int(time.time() * 1000) + 3600000
    with open(os.path.join(sdir, "logins"), "w") as f:
        f.write(f"unfin\t\t\t0\t0\tverif123\n")
        f.write(f"good\ttok-good\tref-good\t{future}\t0\t\n")
    with open(os.path.join(sdir, "order"), "w") as f:
        f.write("unfin\nacp1\ngood\n")
    with open(os.path.join(sdir, "auth.json"), "w") as f:
        json.dump({"acp1": {"type": "acp", "provider": "antigravity-acp"}}, f)
    acp_seed(os.path.join(sdir, "antigravity"), "acp1", signed=False, token=False)

    env = {"AUTH_ROUTER_STATE_DIR": sdir}
    r1 = json.loads(run_cmd(bin_path, ["--direct", "token", "anthropic", "claude-opus-5-5", "--json"], env=env).stdout)
    assert r1["ok"] is True and r1["login_id"] == "good" and r1["access"] == "tok-good", r1

    r2 = run_cmd(bin_path, ["--direct", "token", "antigravity-acp", "gemini-4-neon", "--json"], env=env, check=False)
    assert r2.returncode != 0, f"acp entry must not be selected by token: {r2.stdout}"
    assert "no signed-in antigravity-acp account" in r2.stderr, r2.stderr

    r3 = json.loads(
        run_cmd(
            bin_path,
            ["--direct", "route", "antigravity-acp:gemini-4-neon", "anthropic:claude-opus-5-5", "--json"],
            env=env,
        ).stdout
    )
    assert r3["ok"] is True and r3["provider"] == "anthropic" and r3["login_id"] == "good", r3
    print("PASS unfinished login + acp filtering")


def acp_seed(root, name, email=None, signed=True, token=True):
    d = os.path.join(root, name)
    os.makedirs(os.path.join(d, "antigravity-cli"), mode=0o700, exist_ok=True)
    marker = {"version": 2, "provider": "antigravity-cli"}
    if signed:
        marker["signed"] = True
    if email:
        marker["email"] = email
    with open(os.path.join(d, "crest-login.json"), "w") as f:
        json.dump(marker, f)
    path = os.path.join(d, "antigravity-cli", "antigravity-oauth-token")
    if token:
        with open(path, "w") as f:
            json.dump({"token": {"access_token": f"agy-acc-{name}", "refresh_token": f"agy-ref-{name}"}}, f)
    elif os.path.exists(path):
        os.remove(path)
    return d


def test_acp_dir_resolution(bin_path, tmp_dir):
    sdir = os.path.join(tmp_dir, "acpdir_state")
    os.makedirs(sdir, mode=0o700, exist_ok=True)
    with open(os.path.join(sdir, "auth.json"), "w") as f:
        json.dump({"agy1": {"type": "acp", "provider": "antigravity-acp"}}, f)
    home = os.path.join(tmp_dir, "acpdir_home")
    xdg = os.path.join(tmp_dir, "acpdir_xdg")
    over = os.path.join(tmp_dir, "acpdir_override")
    cases = [
        ({"AUTH_ROUTER_ACP_DIR": over, "XDG_DATA_HOME": xdg, "HOME": home}, os.path.join(over, "agy1")),
        ({"AUTH_ROUTER_ACP_DIR": "", "XDG_DATA_HOME": xdg, "HOME": home}, os.path.join(xdg, "omp", "antigravity-acp", "agy1")),
        ({"XDG_DATA_HOME": "", "HOME": home}, os.path.join(home, ".local", "share", "omp", "antigravity-acp", "agy1")),
        ({}, os.path.join(sdir, "antigravity", "agy1")),
    ]
    for extra, want in cases:
        env = dict({"AUTH_ROUTER_STATE_DIR": sdir}, **extra)
        got = json.loads(run_cmd(bin_path, ["--direct", "json", "antigravity", "agy1"], env=env).stdout)
        assert got["dir"] == want, (extra, got, want)
    for p in (home, xdg, over):
        assert not os.path.exists(p), f"acp_dir lookup must not create {p}"
    print("PASS acp_dir resolution AUTH_ROUTER_ACP_DIR > XDG_DATA_HOME > HOME > state dir")


def test_acp_multi_instance(bin_path, tmp_dir):
    sdir = os.path.join(tmp_dir, "acp_multi_state")
    root = os.path.join(tmp_dir, "acp_multi_root")
    os.makedirs(sdir, mode=0o700, exist_ok=True)
    names = ["agy4", "agy1", "agy2"]
    with open(os.path.join(sdir, "auth.json"), "w") as f:
        json.dump({n: {"type": "acp", "provider": "antigravity-acp"} for n in names}, f)
    with open(os.path.join(sdir, "order"), "w") as f:
        f.write("\n".join(names) + "\n")
    acp_seed(root, "agy1", email="agy1@example.com")
    acp_seed(root, "agy2", email=None)
    acp_seed(root, "agy4", signed=False, token=False)
    env = {"AUTH_ROUTER_STATE_DIR": sdir, "AUTH_ROUTER_ACP_DIR": root}

    def tok():
        p = run_cmd(bin_path, ["--direct", "json", "token", "antigravity-acp", "gemini-4-neon"], env=env)
        for secret in ("agy-acc-", "agy-ref-"):
            assert secret not in p.stdout, p.stdout
        return json.loads(p.stdout)

    r = tok()
    assert r["ok"] is True and r["http_status"] == 200, r
    assert r["id"] == "antigravity-acp:agy1" and r["login"] == "agy1" and r["login_id"] == "agy1", r
    assert r["provider"] == "antigravity-acp" and r["kind"] == "acp", r
    assert r["acp_dir"] == os.path.join(root, "agy1") and r["email"] == "agy1@example.com", r
    assert "access" not in r and "api_key" not in r, r
    assert r["ready_cnt"] == 2, r

    plain = run_cmd(bin_path, ["--direct", "token", "antigravity-acp", "gemini-4-neon"], env=env)
    assert plain.stdout.strip() == os.path.join(root, "agy1"), plain.stdout

    lst = json.loads(run_cmd(bin_path, ["--direct", "json", "list"], env=env).stdout)
    notes = {c["name"]: c.get("note") for c in lst["credentials"]}
    assert notes == {"agy1": "signed in as agy1@example.com", "agy2": "signed in", "agy4": "not signed in"}, notes

    run_cmd(bin_path, ["--direct", "top", "agy2"], env=env)
    assert tok()["login"] == "agy2"
    rot = run_cmd(bin_path, ["--direct", "rotate", "antigravity-acp"], env=env).stdout
    assert rot.strip() == "rotated agy2", rot
    assert tok()["login"] == "agy1"
    run_cmd(bin_path, ["--direct", "order"] + names, env=env)
    assert tok()["login"] == "agy1"
    rt = json.loads(run_cmd(bin_path, ["--direct", "route", "antigravity-acp:gemini-4-neon", "anthropic:claude-opus-5-5", "--json"], env=env).stdout)
    assert rt["login"] == "agy1" and rt["acp_dir"] == os.path.join(root, "agy1") and rt["is_fallback"] is False, rt

    c1 = json.loads(run_cmd(bin_path, ["--direct", "cool", "agy1", "gemini-4-neon", "60s", "--status", "429"], env=env).stdout)
    assert c1["id"] == "antigravity-acp:agy1" and c1["limited"] is True, c1
    r2 = tok()
    assert r2["login"] == "agy2" and r2["id"] == "antigravity-acp:agy2" and r2["kind"] == "acp", r2
    assert r2["acp_dir"] == os.path.join(root, "agy2") and "email" not in r2, r2
    other = json.loads(run_cmd(bin_path, ["--direct", "json", "token", "antigravity-acp", "gemini-4-flash"], env=env).stdout)
    assert other["login"] == "agy1", other

    sock = os.path.join(tmp_dir, "acp_multi.sock")
    proc = subprocess.Popen(
        [bin_path, "daemon", "--socket", sock, "--state-dir", sdir, "--no-bg-refresh"],
        env=dict(env, PATH=os.environ.get("PATH", "/usr/bin:/bin")), stdout=subprocess.PIPE, stderr=subprocess.PIPE,
    )
    try:
        wait_for_daemon(bin_path, sock, env)
        ipc = lambda o: unix_rpc_raw(sock, json.dumps(dict(o, v=1)))
        t = ipc({"op": "token", "provider": "antigravity-acp", "model": "gemini-4-neon"})
        assert t["ok"] is True and t["login"] == "agy2" and t["acp_dir"] == os.path.join(root, "agy2"), t
        c2 = ipc({"op": "cool", "id": "antigravity-acp:agy2", "model": "gemini-4-neon", "duration": "90s", "status": 429})
        assert c2["ok"] is True and c2["id"] == "antigravity-acp:agy2" and c2["limited"] is True, c2
        h = ipc({"op": "token", "provider": "antigravity-acp", "model": "gemini-4-neon"})
        assert h["ok"] is True and h["http_status"] == 429 and h["status"] == 429, h
        assert h["error"] == "no login can serve the call" and h["login_id"] == "", h
        assert 50000 <= h["retry_ms"] <= 60000 and h["retry_s"] == h["retry"] and h["retry"] > 0, h
        assert "reason" not in h, h
    finally:
        proc.send_signal(signal.SIGTERM)
        proc.wait(timeout=10)

    hp = run_cmd(bin_path, ["--direct", "json", "token", "antigravity-acp", "gemini-4-neon"], env=env)
    held = json.loads(hp.stdout)
    assert hp.returncode == 0 and held["http_status"] == 429 and 0 < held["retry"] <= 60, held
    pt = run_cmd(bin_path, ["--direct", "token", "antigravity-acp", "gemini-4-neon"], env=env, check=False)
    assert pt.returncode == 1 and "http 429" in pt.stderr, pt.stderr

    late = int(time.time() * 1000) + 120000
    rl = json.loads(run_cmd(bin_path, ["--direct", "token", "antigravity-acp", "gemini-4-neon", "--now-ms", str(late), "--json"], env=env).stdout)
    assert rl["login"] == "agy1", rl

    sdir2 = os.path.join(tmp_dir, "acp_none_state")
    os.makedirs(sdir2, mode=0o700, exist_ok=True)
    env2 = {"AUTH_ROUTER_STATE_DIR": sdir2, "AUTH_ROUTER_ACP_DIR": root}
    for state in ({}, {"agy4": {"type": "acp", "provider": "antigravity-acp"}}):
        with open(os.path.join(sdir2, "auth.json"), "w") as f:
            json.dump(state, f)
        np = run_cmd(bin_path, ["--direct", "json", "token", "antigravity-acp", "gemini-4-neon"], env=env2, check=False)
        assert np.returncode == 1, np
        n = json.loads(np.stdout)
        assert n["ok"] is False and n["reason"] == "not_signed_in" and n["provider"] == "antigravity-acp", n
        assert "no signed-in antigravity-acp account" in n["error"] and n["retry"] == 0, n
    print("PASS antigravity-acp multi-instance select/rotate/cool/held; a never-signed-in account is skipped")


def test_acp_signed_out(bin_path, tmp_dir, stops):
    sdir = os.path.join(tmp_dir, "acp_out_state")
    root = os.path.join(tmp_dir, "acp_out_root")
    os.makedirs(sdir, mode=0o700, exist_ok=True)
    acps = {n: {"type": "acp", "provider": "antigravity-acp"} for n in ("agy1", "agy3", "agy4")}
    with open(os.path.join(sdir, "auth.json"), "w") as f:
        json.dump(dict(acps, a1={"type": "api_key", "provider": "anthropic", "key": "sk-fallback"}), f)

    def order(*names):
        with open(os.path.join(sdir, "order"), "w") as f:
            f.write("\n".join(names + ("a1",)) + "\n")

    def sign_out():
        acp_seed(root, "agy3", email="agy3@example.com", token=False)
        token = os.path.join(root, "agy3", "antigravity-cli", "antigravity-oauth-token")
        if os.path.exists(token):
            os.unlink(token)

    order("agy3", "agy4", "agy1")
    acp_seed(root, "agy1")
    sign_out()
    acp_seed(root, "agy4", signed=False, token=False)
    env = {"AUTH_ROUTER_STATE_DIR": sdir, "AUTH_ROUTER_ACP_DIR": root}

    def tok(*more):
        p = run_cmd(bin_path, ["--direct", "token", "antigravity-acp", "gemini-4-neon", "--json", *more], env=env, check=False)
        return json.loads(p.stdout) if p.stdout.startswith("{") else {"ok": False, "error": p.stderr}

    chain = ["--direct", "route", "antigravity-acp:gemini-4-neon", "anthropic:claude-opus-5-5", "--json"]
    if not stops:
        assert tok()["login"] == "agy1"
        assert json.loads(run_cmd(bin_path, chain, env=env).stdout)["login"] == "agy1"
        print("PASS signed-out antigravity-acp login is passed over (C reference)")
        return

    def stopped(reply):
        assert reply["ok"] is False and "antigravity-acp:agy3: needs sign-in" in reply["error"], reply
        assert "agy1" not in json.dumps(reply), reply

    def wire():
        p = run_cmd(bin_path, ["--direct", "json", "token", "antigravity-acp", "gemini-4-neon"], env=env, check=False)
        return json.loads(p.stdout)

    n = wire()
    assert n["reason"] == "sign_in" and n["held_id"] == "antigravity-acp:agy3" and n["retry"] == 0, n
    stopped(tok())
    for names in (("agy1", "agy4", "agy3"), ("agy4", "agy1", "agy3")):
        order(*names)
        stopped(tok())
        stopped(tok("--only", "antigravity-acp:agy1"))
        stopped(tok("--only", "antigravity-acp:agy1,antigravity-acp:agy3"))
    fb = json.loads(run_cmd(bin_path, chain, env=env).stdout)
    assert fb["login"] == "a1" and fb["is_fallback"] is True, fb
    st = json.loads(run_cmd(bin_path, ["--direct", "json", "status"], env=env).stdout)
    health = {c["name"]: c["health"] for c in st["credentials"]}
    assert health["agy3"] == "needs sign-in (all Google accounts are stopped)", health
    assert health["agy1"] == "stopped: antigravity-acp:agy3 needs sign-in", health
    p = run_cmd(bin_path, ["--direct", "enable", "google"], env=env, check=False)
    assert p.returncode != 0 and "auth-router remove agy3" in p.stderr, p
    stopped(tok())

    sock = os.path.join(tmp_dir, "acp_out.sock")
    proc = subprocess.Popen(
        [bin_path, "daemon", "--socket", sock, "--state-dir", sdir, "--no-bg-refresh"],
        env=dict(env, PATH=os.environ.get("PATH", "/usr/bin:/bin")), stdout=subprocess.PIPE, stderr=subprocess.PIPE,
    )
    try:
        wait_for_daemon(bin_path, sock, env)
        ask = {"v": 1, "op": "token", "provider": "antigravity-acp", "model": "gemini-4-neon"}
        r = unix_rpc_raw(sock, json.dumps(ask))
        assert r["ok"] is False and r["reason"] == "sign_in", r
        acp_seed(root, "agy3", email="agy3@example.com")
        r = unix_rpc_raw(sock, json.dumps(ask))
        assert r["ok"] is True and r["login"] == "agy1", r
        sign_out()
        r = unix_rpc_raw(sock, json.dumps(ask))
        assert r["ok"] is False and r["reason"] == "sign_in", r
        assert unix_rpc_raw(sock, json.dumps({"v": 1, "op": "remove", "name": "agy3"}))["ok"] is True
        r = unix_rpc_raw(sock, json.dumps(ask))
        assert r["ok"] is True and r["login"] == "agy1", r
    finally:
        proc.send_signal(signal.SIGTERM)
        proc.wait(timeout=10)

    with open(os.path.join(sdir, "auth.json"), "w") as f:
        json.dump(acps, f)
    os.unlink(os.path.join(root, "agy3", "crest-login.json"))
    stopped(tok())
    print("PASS signed-out antigravity-acp login stops Google until signed in again or removed; never signed in is skipped")


def test_acp_only(bin_path, tmp_dir):
    sdir = os.path.join(tmp_dir, "acp_only_state")
    root = os.path.join(tmp_dir, "acp_only_root")
    os.makedirs(sdir, mode=0o700, exist_ok=True)
    with open(os.path.join(sdir, "auth.json"), "w") as f:
        json.dump({n: {"type": "acp", "provider": "antigravity-acp"} for n in ("agy1", "agy2")}, f)
    acp_seed(root, "agy1")
    acp_seed(root, "agy2")
    env = {"AUTH_ROUTER_STATE_DIR": sdir, "AUTH_ROUTER_ACP_DIR": root}
    run_cmd(bin_path, ["--direct", "add", "anthropic", "ant1", "sk-ant-1"], env=env)

    def tok(only):
        p = run_cmd(bin_path, ["--direct", "token", "antigravity-acp", "gemini-4-neon", "--json"] + (["--only", only] if only else []), env=env, check=False)
        return json.loads(p.stdout)

    assert tok("")["login"] == "agy1"
    assert tok("antigravity-acp:agy2")["login"] == "agy2"
    run_cmd(bin_path, ["--direct", "cool", "agy2", "gemini-4-neon", "10m", "--status", "429"], env=env)
    held = tok("antigravity-acp:agy2")
    assert held["http_status"] == 429 and held["login_id"] == "" and 0 < held["retry_ms"] <= 600000, held
    chain = ["antigravity-acp:gemini-4-neon", "anthropic:claude-opus-5-5"]
    fb = json.loads(run_cmd(bin_path, ["--direct", "route"] + chain + ["--only", "antigravity-acp:agy2", "--json"], env=env).stdout)
    assert fb["provider"] == "anthropic" and fb["model"] == "claude-opus-5-5" and fb["is_fallback"] is True, fb
    sock = os.path.join(tmp_dir, "acp_only.sock")
    proc = subprocess.Popen(
        [bin_path, "daemon", "--socket", sock, "--state-dir", sdir, "--no-bg-refresh"],
        env=dict(env, PATH=os.environ.get("PATH", "/usr/bin:/bin")), stdout=subprocess.PIPE, stderr=subprocess.PIPE,
    )
    try:
        wait_for_daemon(bin_path, sock, env)
        h = unix_rpc_raw(sock, json.dumps({"v": 1, "op": "token", "provider": "antigravity-acp", "model": "gemini-4-neon", "only": "antigravity-acp:agy2"}))
        assert h["http_status"] == 429 and h["login_id"] == "", h
    finally:
        proc.send_signal(signal.SIGTERM)
        proc.wait(timeout=10)
    print("PASS antigravity-acp --only: one account, held instead of rotated, route falls back to Opus")


def test_acp_native_login(bin_path, tmp_dir):
    base = os.path.join(tmp_dir, "acp_login")
    sdir = os.path.join(base, "state")
    home = os.path.join(base, "home")
    xdg = os.path.join(base, "xdg")
    fakebin = os.path.join(base, "bin")
    log = os.path.join(base, "agy.log")
    omp_log = os.path.join(base, "omp.log")
    for d in (sdir, home, fakebin):
        os.makedirs(d, mode=0o700, exist_ok=True)
    agy = os.path.join(fakebin, "fake-agy")
    with open(agy, "w") as f:
        f.write(f"""#!{sys.executable}
import base64, json, os, sys
keys = ["SSH_TTY", "GOOGLE_APPLICATION_CREDENTIALS", "GOOGLE_CLOUD_PROJECT", "GOOGLE_CLOUD_QUOTA_PROJECT", "GEMINI_API_KEY", "GOOGLE_API_KEY", "KEEP_ME"]
with open({log!r}, "a") as f:
    f.write(json.dumps({{"argv": sys.argv[1:], "env": {{k: os.environ.get(k) for k in keys}}}}) + "\\n")
mode = os.environ.get("FAKE_AGY_MODE", "email")
if mode == "fail":
    sys.exit(3)
if mode == "notoken":
    sys.exit(0)
d = os.path.join(sys.argv[3], "antigravity-cli")
os.makedirs(d, exist_ok=True)
tok = {{"token": {{"access_token": "agy-secret-access", "refresh_token": "agy-secret-refresh", "token_type": "Bearer"}}, "auth_method": "consumer"}}
if mode == "email":
    tok["id_token_email"] = os.environ["FAKE_AGY_EMAIL"]
elif mode == "jwt":
    claims = base64.urlsafe_b64encode(json.dumps({{"email": os.environ["FAKE_AGY_EMAIL"]}}).encode()).decode().rstrip("=")
    tok["token"]["id_token"] = "eyJhbGciOiJub25lIn0." + claims + ".sig"
p = os.path.join(d, "antigravity-oauth-token")
with open(p, "w") as f:
    json.dump(tok, f)
os.chmod(p, 0o644)
""")
    os.chmod(agy, 0o755)
    omp = os.path.join(fakebin, "omp")
    with open(omp, "w") as f:
        f.write(f"#!{sys.executable}\nimport sys\nopen({omp_log!r}, 'a').write(' '.join(sys.argv) + '\\n')\n")
    os.chmod(omp, 0o755)

    env = {
        "PATH": fakebin + ":" + os.environ.get("PATH", "/usr/bin:/bin"),
        "AUTH_ROUTER_STATE_DIR": sdir,
        "HOME": home,
        "XDG_DATA_HOME": xdg,
        "AGY_BIN": agy,
        "KEEP_ME": "kept",
        "GOOGLE_APPLICATION_CREDENTIALS": "/adc.json",
        "GOOGLE_CLOUD_PROJECT": "proj",
        "GOOGLE_CLOUD_QUOTA_PROJECT": "qproj",
        "GEMINI_API_KEY": "gem-key",
        "GOOGLE_API_KEY": "goog-key",
    }

    def login(name, mode, email=""):
        return run_cmd(bin_path, ["login", "antigravity-acp", name], env=dict(env, FAKE_AGY_MODE=mode, FAKE_AGY_EMAIL=email), check=False)

    def calls():
        with open(log) as f:
            return [json.loads(l) for l in f if l.strip()]

    root = os.path.join(xdg, "omp", "antigravity-acp")
    p1 = login("agy1", "email", "agy1@example.com")
    assert p1.returncode == 0, (p1.stdout, p1.stderr)
    d1 = os.path.join(root, "agy1")
    c = calls()[-1]
    assert c["argv"] == ["acp", "--gemini-dir", d1, "--login"], c
    assert c["env"] == {"SSH_TTY": "agy-acp-file-auth", "GOOGLE_APPLICATION_CREDENTIALS": None, "GOOGLE_CLOUD_PROJECT": None,
                        "GOOGLE_CLOUD_QUOTA_PROJECT": None, "GEMINI_API_KEY": None, "GOOGLE_API_KEY": None, "KEEP_ME": "kept"}, c
    tokf = os.path.join(d1, "antigravity-cli", "antigravity-oauth-token")
    assert stat.S_IMODE(os.stat(tokf).st_mode) == 0o600, oct(os.stat(tokf).st_mode)
    assert stat.S_IMODE(os.stat(d1).st_mode) == 0o700 and stat.S_IMODE(os.stat(os.path.dirname(tokf)).st_mode) == 0o700
    with open(os.path.join(d1, "crest-login.json")) as f:
        marker = json.load(f)
    assert marker == {"version": 2, "provider": "antigravity-cli", "signed": True, "email": "agy1@example.com"}, marker
    with open(os.path.join(sdir, "auth.json")) as f:
        aj = json.load(f)
    assert aj == {"agy1": {"provider": "antigravity-acp", "type": "acp"}}, aj
    for blob in (p1.stdout, p1.stderr, json.dumps(aj), json.dumps(marker)):
        assert "agy-secret" not in blob and "eyJ" not in blob, blob

    p2 = login("agy2", "jwt", "agy2@example.com")
    assert p2.returncode == 0, (p2.stdout, p2.stderr)
    p3 = login("agy3", "plain")
    assert p3.returncode == 0, (p3.stdout, p3.stderr)
    with open(os.path.join(root, "agy3", "crest-login.json")) as f:
        assert json.load(f) == {"version": 2, "provider": "antigravity-cli", "signed": True}
    pf = login("agy5", "fail")
    assert pf.returncode != 0 and "status 3" in pf.stderr, pf.stderr
    pn = login("agy6", "notoken")
    assert pn.returncode != 0 and "without writing" in pn.stderr, pn.stderr
    pb = login("../x", "email", "x@example.com")
    assert pb.returncode != 0, pb
    assert len(calls()) == 5, calls()

    run_cmd(bin_path, ["--direct", "order", "agy1", "agy2", "agy3", "agy5", "agy6"], env=env)
    lst = json.loads(run_cmd(bin_path, ["--direct", "json", "list"], env=env).stdout)
    notes = {x["name"]: x["note"] for x in lst["credentials"]}
    assert notes == {"agy1": "signed in as agy1@example.com", "agy2": "signed in as agy2@example.com", "agy3": "signed in",
                     "agy5": "not signed in", "agy6": "not signed in"}, notes
    t = json.loads(run_cmd(bin_path, ["--direct", "json", "token", "antigravity-acp", "gemini-4-neon"], env=env).stdout)
    assert t["login"] == "agy1" and t["acp_dir"] == d1, t
    run_cmd(bin_path, ["--direct", "cool", "antigravity-acp:agy1", "gemini-4-neon", "60s", "--status", "429"], env=env)
    t2 = json.loads(run_cmd(bin_path, ["--direct", "json", "token", "antigravity-acp", "gemini-4-neon"], env=env).stdout)
    assert t2["login"] == "agy2" and t2["email"] == "agy2@example.com" and t2["acp_dir"] == os.path.join(root, "agy2"), t2
    assert not os.path.exists(omp_log), "auth-router must never invoke omp"
    assert not os.path.exists(os.path.join(home, ".local")), "XDG_DATA_HOME must win over HOME"
    print("PASS native agy acp --login: argv, file-auth env, no token copy, zero omp calls")


def test_signin_flows(bin_path, tmp_dir):
    import base64
    import hashlib
    import urllib.parse
    import urllib.request

    seen = {"posts": [], "polls": {}, "cursor": 0}
    jwt = "h." + base64.urlsafe_b64encode(json.dumps({"exp": 4000000000}).encode()).decode().rstrip("=") + ".s"

    class Handler(http.server.BaseHTTPRequestHandler):
        def log_message(self, fmt, *args):
            pass

        def reply(self, code, payload):
            body = json.dumps(payload).encode()
            self.send_response(code)
            self.send_header("Content-Type", "application/json")
            self.send_header("Content-Length", str(len(body)))
            self.end_headers()
            self.wfile.write(body)

        def do_GET(self):
            path, _, query = self.path.partition("?")
            if path != "/cursor/poll":
                return self.reply(404, {})
            seen["cursor"] += 1
            seen["verifier"] = urllib.parse.parse_qs(query)["verifier"][0]
            if seen["cursor"] == 1:
                return self.reply(404, {})
            return self.reply(200, {"accessToken": jwt, "refreshToken": "cursor-ref"})

        def do_POST(self):
            raw = self.rfile.read(int(self.headers.get("Content-Length", "0"))).decode()
            flat = json.loads(raw) if raw.startswith("{") else dict(urllib.parse.parse_qsl(raw))
            seen["posts"].append((self.path, flat))
            if self.path == "/anthropic/token":
                return self.reply(200, {"access_token": "an-acc", "refresh_token": "an-ref", "expires_in": 3600})
            if self.path == "/device":
                return self.reply(200, {"device_code": "dev-1", "user_code": "ABCD", "verification_uri": "https://fake.invalid/go",
                                        "interval": 1, "expires_in": 60})
            if self.path == "/xai/token":
                n = seen["polls"]["xai"] = seen["polls"].get("xai", 0) + 1
                if n == 1:
                    return self.reply(400, {"error": "authorization_pending"})
                return self.reply(200, {"access_token": "x-acc", "refresh_token": "x-ref", "expires_in": 3600})
            if self.path == "/denied/token":
                return self.reply(400, {"error": "access_denied"})
            self.reply(404, {})

    srv = http.server.ThreadingHTTPServer(("127.0.0.1", 0), Handler)
    threading.Thread(target=srv.serve_forever, daemon=True).start()
    base = f"http://127.0.0.1:{srv.server_address[1]}"
    sdir = os.path.join(tmp_dir, "signin_state")
    root = os.path.join(tmp_dir, "signin_root")
    env = {
        "AUTH_ROUTER_STATE_DIR": sdir,
        "AUTH_ROUTER_ACP_DIR": root,
        "CREST_AUTH_PORT": "0",
        "CREST_AUTH_TOKEN_URL": base + "/anthropic/token",
        "XAI_OAUTH_DEVICE_URL": base + "/device",
        "XAI_OAUTH_TOKEN_URL": base + "/xai/token",
        "META_OAUTH_DEVICE_URL": base + "/device",
        "META_OAUTH_TOKEN_URL": base + "/denied/token",
        "CURSOR_POLL_URL": base + "/cursor/poll",
    }
    penv = dict(env, PATH=os.environ.get("PATH", "/usr/bin:/bin"))

    def stored(name):
        with open(os.path.join(sdir, name)) as f:
            return f.read()

    def browser(how):
        proc = subprocess.Popen([bin_path, "login", "main"], env=penv, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                stderr=subprocess.PIPE, text=True)
        link = urllib.parse.urlparse(proc.stdout.readline().strip())
        qs = {k: v[0] for k, v in urllib.parse.parse_qs(link.query).items()}
        assert link.netloc == "claude.ai" and qs["code_challenge_method"] == "S256", qs
        state = qs["state"]
        challenge = base64.urlsafe_b64encode(hashlib.sha256(state.encode()).digest()).rstrip(b"=").decode()
        assert qs["code_challenge"] == challenge, qs
        redirect = qs["redirect_uri"]
        assert redirect.startswith("http://localhost:") and redirect.endswith("/callback"), redirect
        loop = redirect.replace("localhost", "127.0.0.1")
        if how == "paste":
            out, err = proc.communicate(f"{redirect}?code=pasted&state={state}\n", timeout=10)
        else:
            try:
                urllib.request.urlopen(loop.replace("/callback", "/other"), timeout=5)
                raise AssertionError("a wrong path must be 404")
            except urllib.error.HTTPError as e:
                assert e.code == 404
            with urllib.request.urlopen(f"{loop}?code={how}&state={'wrong' if how == 'bad' else state}", timeout=5) as r:
                assert r.status == 200 and b"Signed in" in r.read()
            out, err = proc.communicate(timeout=10)
        return proc.returncode, out, err, redirect, state

    try:
        rc, out, err, _, _ = browser("bad")
        assert rc != 0 and "state mismatch" in err and seen["posts"] == [], (rc, err)
        rc, out, err, redirect, state = browser("called")
        assert rc == 0 and "main\tready\texpires in" in out and "an-acc" not in out, (rc, out, err)
        post = seen["posts"][-1][1]
        assert post == {"grant_type": "authorization_code", "client_id": post["client_id"], "code": "called", "state": state,
                        "redirect_uri": redirect, "code_verifier": state}, post
        assert stored("logins").split("\t")[:3] == ["main", "an-acc", "an-ref"], stored("logins")
        assert stored("order").split() == ["main"]
        rc, out, err, _, _ = browser("paste")
        assert rc == 0 and seen["posts"][-1][1]["code"] == "pasted", (rc, out, err)

        r = run_cmd(bin_path, ["login", "xai"], env=env)
        assert "Open https://fake.invalid/go and enter code: ABCD" in r.stdout and "xai\toauth\tready\tprovider xai" in r.stdout, r.stdout
        assert seen["polls"]["xai"] == 2 and json.loads(stored("flows.json")) == {}
        entry = json.loads(stored("auth.json"))["xai"]
        assert entry["access"] == "x-acc" and entry["refresh"] == "x-ref" and entry["type"] == "oauth", entry
        denied = run_cmd(bin_path, ["login", "meta", "m2"], env=env, check=False)
        assert denied.returncode != 0 and "access_denied" in denied.stderr and json.loads(stored("flows.json")) == {}, denied.stderr

        r = run_cmd(bin_path, ["login", "cursor"], env=env)
        link = next(l for l in r.stdout.splitlines() if l.startswith("Open ")).split()[1]
        qs = dict(urllib.parse.parse_qsl(urllib.parse.urlparse(link).query))
        challenge = base64.urlsafe_b64encode(hashlib.sha256(seen["verifier"].encode()).digest()).rstrip(b"=").decode()
        assert qs["challenge"] == challenge and seen["cursor"] == 2, qs
        entry = json.loads(stored("auth.json"))["cursor"]
        assert entry["access"] == jwt and entry["expires"] == 4000000000000 - 300000, entry

        acp_seed(root, "agy9", signed=False)
        r = run_cmd(bin_path, ["acp-confirm", "agy9", "agy9@example.com"], env=env)
        assert "signed in as agy9@example.com" in r.stdout
        assert stored("order").split()[0] == "agy9"
        t = run_cmd(bin_path, ["--direct", "token", "antigravity-acp", "gemini-4-neon"], env=env)
        assert t.stdout.strip() == os.path.join(root, "agy9")
        bad = run_cmd(bin_path, ["acp-confirm", "agy8", "not-an-email"], env=env, check=False)
        assert bad.returncode != 0 and "not a Google account" in bad.stderr, bad.stderr
        nouse = run_cmd(bin_path, ["login", "xai", "main2", "extra"], env=env, check=False)
        assert nouse.returncode != 0 and "usage" in nouse.stderr, nouse.stderr
    finally:
        srv.shutdown()
        srv.server_close()
    print("PASS sign-in: PKCE callback/paste/state, device pending/refused, cursor poll, acp-confirm, flows.json")


def test_daemon_rss_ceiling(bin_path, tmp_dir):
    sdir = os.path.join(tmp_dir, "rss_state")
    os.makedirs(sdir, mode=0o700, exist_ok=True)
    sock = os.path.join(tmp_dir, "rss.sock")
    env = {"AUTH_ROUTER_STATE_DIR": sdir}

    for i in range(8):
        run_cmd(bin_path, ["--direct", "add", "antigravity-cli", f"agy{i}", f"sk-agy-{i}"], env=env)
        run_cmd(bin_path, ["--direct", "add", "anthropic", f"ant{i}", f"sk-ant-{i}"], env=env)
        run_cmd(bin_path, ["--direct", "add", "deepseek", f"ds{i}", f"sk-ds-{i}"], env=env)

    denv = {
        "PATH": os.environ.get("PATH", "/usr/bin:/bin"),
        "AUTH_ROUTER_STATE_DIR": sdir,
    }
    proc = subprocess.Popen(
        [bin_path, "daemon", "--socket", sock, "--state-dir", sdir, "--no-bg-refresh"],
        env=denv,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
    )
    try:
        wait_for_daemon(bin_path, sock, denv)
        req = {
            "v": 1,
            "op": "route",
            "routes": [
                {"rank": 0, "provider": "antigravity-cli", "model": "gemini-4-neon"},
                {"rank": 1, "provider": "anthropic", "model": "claude-opus-5-5"},
                {"rank": 2, "provider": "deepseek", "model": "deepseek-chat"},
            ],
        }
        for _ in range(25):
            r = unix_rpc_raw(sock, json.dumps(req))
            assert r["ok"] is True and r["http_status"] == 200
        vm_rss_kib, vm_hwm_kib = read_proc_rss_kib(proc.pid)
        print(f"REPORT daemon_rss={vm_rss_kib} KiB ({vm_rss_kib / 1024.0:.2f} MiB) peak_vmhwm={vm_hwm_kib} KiB ({vm_hwm_kib / 1024.0:.2f} MiB)")
        assert vm_rss_kib < 20 * 1024, f"daemon VmRSS too high: {vm_rss_kib} KiB"
        assert vm_hwm_kib < 20 * 1024, f"daemon VmHWM too high: {vm_hwm_kib} KiB"
        proc.send_signal(signal.SIGTERM)
        assert proc.wait(timeout=5) == 0
        print("PASS daemon RSS ceiling (< 20 MiB)")
    finally:
        if proc.poll() is None:
            proc.kill()
            proc.wait()


def test_cross_provider_routing_and_chunking(bin_path, tmp_dir):
    sdir = os.path.join(tmp_dir, "route_state")
    os.makedirs(sdir, mode=0o700, exist_ok=True)
    env = {"AUTH_ROUTER_STATE_DIR": sdir}

    run_cmd(bin_path, ["--direct", "add", "antigravity-cli", "agy1", "sk-agy-1"], env=env)
    run_cmd(bin_path, ["--direct", "add", "anthropic", "ant1", "sk-ant-1"], env=env)
    run_cmd(bin_path, ["--direct", "add", "openai-codex", "cod1", "sk-cod-1"], env=env)
    run_cmd(bin_path, ["--direct", "add", "deepseek", "ds1", "sk-ds-1"], env=env)

    chain = [
        "antigravity-cli:gemini-4-neon",
        "anthropic:claude-opus-5-5",
        "openai-codex:gpt-5",
        "deepseek:deepseek-chat",
    ]

    r1 = json.loads(run_cmd(bin_path, ["--direct", "route"] + chain + ["--json"], env=env).stdout)
    assert r1["http_status"] == 200
    assert r1["provider"] == "antigravity-cli"
    assert r1["model"] == "gemini-4-neon"
    assert r1["login_id"] == "agy1"
    assert r1["route_rank"] == 0
    assert r1["is_fallback"] is False
    assert r1["primary_retry_ms"] == 0

    adv = json.loads(
        run_cmd(
            bin_path,
            ["--direct", "route"] + chain + ["--exclude-provider", "antigravity-cli", "--json"],
            env=env,
        ).stdout
    )
    assert adv["http_status"] == 200
    assert adv["provider"] == "anthropic"
    assert adv["model"] == "claude-opus-5-5"
    assert adv["is_fallback"] is False

    run_cmd(bin_path, ["--direct", "cool", "antigravity-cli:agy1", "gemini-4-neon", "32m17s"], env=env)
    r2 = json.loads(run_cmd(bin_path, ["--direct", "route"] + chain + ["--json"], env=env).stdout)
    assert r2["http_status"] == 200
    assert r2["provider"] == "anthropic"
    assert r2["model"] == "claude-opus-5-5"
    assert r2["route_rank"] == 1
    assert r2["is_fallback"] is True
    assert 1900000 <= r2["primary_retry_ms"] <= 1937000, r2

    future_ms = int(time.time() * 1000) + 2000000
    r3 = json.loads(
        run_cmd(bin_path, ["--direct", "route"] + chain + ["--now-ms", str(future_ms), "--json"], env=env).stdout
    )
    assert r3["http_status"] == 200
    assert r3["provider"] == "antigravity-cli"
    assert r3["is_fallback"] is False
    assert r3["primary_retry_ms"] == 0

    p_over = run_cmd(bin_path, ["--direct", "token", "a" * 129, "m"], env=env, check=False)
    assert p_over.returncode != 0 and "too long" in p_over.stderr

    sdir2 = os.path.join(tmp_dir, "chunk_state")
    os.makedirs(sdir2, mode=0o700, exist_ok=True)
    env2 = {"AUTH_ROUTER_STATE_DIR": sdir2}
    for i in range(8):
        run_cmd(bin_path, ["--direct", "add", "deepseek", f"d{i}", f"sk-d{i}"], env=env2)
    run_cmd(bin_path, ["--direct", "order"] + [f"d{i}" for i in range(8)], env=env2)
    for i in range(5):
        run_cmd(bin_path, ["--direct", "cool", f"deepseek:d{i}", "deepseek-chat", "1h5m"], env=env2)
    rc = json.loads(run_cmd(bin_path, ["--direct", "token", "deepseek", "deepseek-chat", "--json"], env=env2).stdout)
    assert rc["http_status"] == 200 and rc["login_id"] == "d5"

    run_cmd(bin_path, ["--direct", "top", "d7"], env=env2)
    rc2 = json.loads(run_cmd(bin_path, ["--direct", "token", "deepseek", "deepseek-chat", "--json"], env=env2).stdout)
    assert rc2["http_status"] == 200 and rc2["login_id"] == "d7"

    run_cmd(bin_path, ["--direct", "rotate", "deepseek"], env=env2)
    rc3 = json.loads(run_cmd(bin_path, ["--direct", "token", "deepseek", "deepseek-chat", "--json"], env=env2).stdout)
    assert rc3["http_status"] == 200 and rc3["login_id"] == "d5"
    print("PASS cross-provider routing + advisor exclude + cooldown sweep + 8-login pool")


def test_crest_auth_compat(bin_path, tmp_dir):
    sdir = os.path.join(tmp_dir, "compat_state")
    os.makedirs(sdir, mode=0o700, exist_ok=True)
    future = int(time.time() * 1000) + 3600000
    with open(os.path.join(sdir, "logins"), "w") as f:
        f.write(f"work\ttok-work\tref-work\t{future}\t0\t\n")
        f.write(f"personal\ttok-pers\tref-pers\t{future}\t0\t\n")
    with open(os.path.join(sdir, "order"), "w") as f:
        f.write("personal\nwork\n")
    with open(os.path.join(sdir, "auth.json"), "w") as f:
        json.dump({"deepseek": {"type": "api_key", "provider": "deepseek", "key": "sk-compat-9999"}}, f)

    env = {"CREST_AUTH_HOME": sdir}
    tok = run_cmd(bin_path, ["--direct", "token", "anthropic", "claude-opus-5-5"], env=env).stdout.strip()
    assert tok == "tok-pers"
    lst = json.loads(run_cmd(bin_path, ["--direct", "json", "list"], env=env).stdout)
    assert lst["ok"] is True and lst["count"] == 3
    run_cmd(bin_path, ["--direct", "remove", "personal"], env=env)
    tok2 = run_cmd(bin_path, ["--direct", "token", "anthropic", "claude-opus-5-5"], env=env).stdout.strip()
    assert tok2 == "tok-work"
    assert stat.S_IMODE(os.stat(os.path.join(sdir, "logins")).st_mode) == 0o600
    print("PASS crest-auth state format and CLI compatibility")


def test_sizes(bin_path, closure_size_file, store_paths_file):
    bin_bytes = os.stat(bin_path).st_size
    bin_mib = bin_bytes / (1024.0 * 1024.0)
    print(f"REPORT binary_size={bin_bytes} bytes ({bin_mib:.2f} MiB)")
    if closure_size_file and os.path.exists(closure_size_file):
        with open(closure_size_file) as f:
            closure_bytes = int(f.read().strip())
        closure_mib = closure_bytes / (1024.0 * 1024.0)
        old_crest_mib = 88.2
        c_curl_mib = 66.1
        glibc_static_mbedtls_mib = 37.5
        print(
            f"REPORT closure_size={closure_bytes} bytes ({closure_mib:.2f} MiB) "
            f"vs glibc ({glibc_static_mbedtls_mib:.1f} MiB, -{(1.0 - closure_mib / glibc_static_mbedtls_mib) * 100:.1f}%) "
            f"vs crest-auth ({old_crest_mib:.1f} MiB, -{(1.0 - closure_mib / old_crest_mib) * 100:.1f}%) "
            f"vs C+curl ({c_curl_mib:.1f} MiB, -{(1.0 - closure_mib / c_curl_mib) * 100:.1f}%)"
        )
        assert closure_mib < 2.0, f"closure {closure_mib:.2f} MiB exceeds 2.0 MiB ceiling"
    if store_paths_file and os.path.exists(store_paths_file):
        with open(store_paths_file) as f:
            paths = [ln.strip() for ln in f if ln.strip()]
        print(f"REPORT store_paths={len(paths)}")
        assert len(paths) == 1, f"expected exactly 1 runtime store path, got {len(paths)}: {paths}"
    print("PASS binary + closure size + single store-path check")



def test_oauth_proactive_and_preexpiry_and_ua(bin_path, tmp_dir):
    crt, key = gen_self_signed_cert(tmp_dir, "oa_cert")
    srv, port, st = start_https_token_server(crt, key, delay_s=0.0, chunked=False)
    try:
        sdir = os.path.join(tmp_dir, "oa_direct_state")
        os.makedirs(sdir, mode=0o700, exist_ok=True)
        near_exp = int(time.time() * 1000) + 30000
        with open(os.path.join(sdir, "auth.json"), "w") as f:
            json.dump(
                {
                    "xai1": {
                        "type": "oauth",
                        "provider": "xai",
                        "access": "old-oa-direct",
                        "refresh": "ref-oa-direct",
                        "expires": near_exp,
                    }
                },
                f,
            )
        env_d = {
            "AUTH_ROUTER_STATE_DIR": sdir,
            "XAI_OAUTH_TOKEN_URL": f"https://localhost:{port}/token",
            "AUTH_ROUTER_CA_FILE": crt,
        }
        r_dir = json.loads(
            run_cmd(bin_path, ["--direct", "token", "xai", "grok-3", "--json"], env=env_d).stdout
        )
        assert r_dir["ok"] is True and r_dir["access"] == "fresh-tok-1", r_dir
        assert st["count"] == 1
        assert st["ua_headers"][-1] == ["auth-router/0.1"], st["ua_headers"]

        with open(os.path.join(sdir, "logins"), "w") as f:
            f.write(f"ua_login\told-tok\tref-ua\t{near_exp}\t0\t\n")
        env_ua = dict(env_d)
        env_ua["CREST_AUTH_TOKEN_URL"] = f"https://localhost:{port}/token"
        r_ua = json.loads(
            run_cmd(bin_path, ["--direct", "token", "anthropic", "claude-opus-5-5", "--json"], env=env_ua).stdout
        )
        assert r_ua["ok"] is True and r_ua["access"] == "fresh-tok-2", r_ua
        assert len(st["ua_headers"][-1]) == 1 and st["ua_headers"][-1][0].startswith("claude-cli/"), st["ua_headers"]

        sdir2 = os.path.join(tmp_dir, "oa_daemon_state")
        os.makedirs(sdir2, mode=0o700, exist_ok=True)
        sock = os.path.join(tmp_dir, "oa_daemon.sock")
        near_exp2 = int(time.time() * 1000) + 30000
        with open(os.path.join(sdir2, "auth.json"), "w") as f:
            json.dump(
                {
                    "xai2": {
                        "type": "oauth",
                        "provider": "xai",
                        "access": "old-oa-daemon",
                        "refresh": "ref-oa-daemon",
                        "expires": near_exp2,
                    }
                },
                f,
            )
        denv = {
            "PATH": os.environ.get("PATH", "/usr/bin:/bin"),
            "AUTH_ROUTER_STATE_DIR": sdir2,
            "XAI_OAUTH_TOKEN_URL": f"https://localhost:{port}/token",
            "AUTH_ROUTER_CA_FILE": crt,
        }
        proc = subprocess.Popen(
            [bin_path, "daemon", "--socket", sock, "--state-dir", sdir2, "--no-bg-refresh"],
            env=denv,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
        )
        try:
            for _ in range(50):
                if os.path.exists(sock):
                    break
                time.sleep(0.05)
            r_dm = unix_rpc_raw(sock, json.dumps({"v": 1, "op": "token", "provider": "xai", "model": "grok-3"}))
            assert r_dm["ok"] is True and r_dm["access"] == "fresh-tok-3", r_dm
            assert st["count"] == 3
        finally:
            proc.send_signal(signal.SIGTERM)
            proc.wait(timeout=5)

        sdir3 = os.path.join(tmp_dir, "oa_bg_state")
        os.makedirs(sdir3, mode=0o700, exist_ok=True)
        sock3 = os.path.join(tmp_dir, "oa_bg.sock")
        near_exp3 = int(time.time() * 1000) + 90000
        with open(os.path.join(sdir3, "auth.json"), "w") as f:
            json.dump(
                {
                    "xai3": {
                        "type": "oauth",
                        "provider": "xai",
                        "access": "old-oa-bg",
                        "refresh": "ref-oa-bg",
                        "expires": near_exp3,
                    }
                },
                f,
            )
        denv3 = {
            "PATH": os.environ.get("PATH", "/usr/bin:/bin"),
            "AUTH_ROUTER_STATE_DIR": sdir3,
            "XAI_OAUTH_TOKEN_URL": f"https://localhost:{port}/token",
            "AUTH_ROUTER_CA_FILE": crt,
            "AUTH_ROUTER_BG_CHECK_MS": "100",
            "AUTH_ROUTER_BG_LEAD_MS": "120000",
        }
        proc3 = subprocess.Popen(
            [bin_path, "daemon", "--socket", sock3, "--state-dir", sdir3],
            env=denv3,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
        )
        try:
            for _ in range(50):
                if os.path.exists(sock3):
                    break
                time.sleep(0.05)
            refreshed = False
            for _ in range(40):
                with open(os.path.join(sdir3, "auth.json")) as f:
                    data = json.load(f)
                if data["xai3"]["access"] == "fresh-tok-4":
                    refreshed = True
                    break
                time.sleep(0.1)
            assert refreshed, "oauth proactive bg refresh did not update auth.json"
            time.sleep(0.4)
            assert st["count"] == 4, f"oauth bg refresh fork-looped: count={st['count']}"
        finally:
            proc3.send_signal(signal.SIGTERM)
            proc3.wait(timeout=5)
        print("PASS oauth pre-expiry + proactive bg refresh + single User-Agent header")
    finally:
        srv.shutdown()
        srv.server_close()


def test_unavail_and_order_validation(bin_path, tmp_dir):
    sdir = os.path.join(tmp_dir, "unavail_order_state")
    os.makedirs(sdir, mode=0o700, exist_ok=True)
    sock = os.path.join(tmp_dir, "unavail_order.sock")
    env = {"AUTH_ROUTER_STATE_DIR": sdir}
    run_cmd(bin_path, ["--direct", "add", "deepseek", "d1", "sk-d1"], env=env)
    run_cmd(bin_path, ["--direct", "add", "deepseek", "d2", "sk-d2"], env=env)
    run_cmd(bin_path, ["--direct", "add", "openai", "o1", "sk-o1"], env=env)

    denv = {"PATH": os.environ.get("PATH", "/usr/bin:/bin"), "AUTH_ROUTER_STATE_DIR": sdir}
    proc = subprocess.Popen(
        [bin_path, "daemon", "--socket", sock, "--state-dir", sdir, "--no-bg-refresh"],
        env=denv,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
    )
    try:
        for _ in range(50):
            if os.path.exists(sock):
                break
            time.sleep(0.05)

        r_ord = unix_rpc_raw(sock, json.dumps({"v": 1, "op": "order", "names": ["d1", "d2", "o1"]}))
        assert r_ord["ok"] is True, r_ord

        r_u = unix_rpc_raw(sock, json.dumps({"v": 1, "op": "unavail", "id": "deepseek:d1", "model": "deepseek-chat"}))
        assert r_u["ok"] is True and r_u["marked"] is True, r_u

        r_rt = unix_rpc_raw(
            sock,
            json.dumps({
                "v": 1,
                "op": "route",
                "routes": [
                    {"provider": "deepseek", "model": "deepseek-chat"},
                    {"provider": "openai", "model": "gpt-5"},
                ],
            }),
        )
        assert r_rt["ok"] is True and r_rt["http_status"] == 200 and r_rt["login_id"] == "d2", r_rt

        r_u2 = unix_rpc_raw(sock, json.dumps({"v": 1, "op": "unavail", "id": "deepseek:d2", "model": "deepseek-chat"}))
        assert r_u2["ok"] is True and r_u2["marked"] is True, r_u2

        r_rt2 = unix_rpc_raw(
            sock,
            json.dumps({
                "v": 1,
                "op": "route",
                "routes": [
                    {"provider": "deepseek", "model": "deepseek-chat"},
                    {"provider": "openai", "model": "gpt-5"},
                ],
            }),
        )
        assert r_rt2["ok"] is True and r_rt2["provider"] == "openai" and r_rt2["login_id"] == "o1", r_rt2

        for bad_req in [
            {"v": 1, "op": "order", "names": ["nonexistent"]},
            {"v": 1, "op": "order", "names": ["d1", "d1"]},
            {"v": 1, "op": "order", "names": ["d1\nd2"]},
            {"v": 1, "op": "order", "names": [""]},
            {"v": 1, "op": "top", "name": "nonexistent"},
            {"v": 1, "op": "top", "name": "d1\n"},
        ]:
            rb = unix_rpc_raw(sock, json.dumps(bad_req))
            assert rb["ok"] is False, f"expected rejection for {bad_req}, got {rb}"

        with open(os.path.join(sdir, "order"), "w") as f:
            f.write("stale_deleted_cred\nd2\nd1\n")
        r_rt3 = unix_rpc_raw(
            sock,
            json.dumps({"v": 1, "op": "token", "provider": "openai", "model": "gpt-5"}),
        )
        assert r_rt3["ok"] is True and r_rt3["login_id"] == "o1", r_rt3
        print("PASS unavail daemon op + order/top validation + stale order tolerance")
    finally:
        proc.send_signal(signal.SIGTERM)
        proc.wait(timeout=5)


def test_restricted_now_ms_cool_validation_and_slow_reader(bin_path, tmp_dir):
    sdir = os.path.join(tmp_dir, "sec_state")
    os.makedirs(sdir, mode=0o700, exist_ok=True)
    sock = os.path.join(tmp_dir, "sec.sock")
    rsock = os.path.join(tmp_dir, "sec-r.sock")
    env = {"AUTH_ROUTER_STATE_DIR": sdir}
    run_cmd(bin_path, ["--direct", "add", "deepseek", "d1", "sk-d1"], env=env)
    run_cmd(bin_path, ["--direct", "add", "deepseek", "d2", "sk-d2"], env=env)
    run_cmd(bin_path, ["--direct", "order", "d1", "d2"], env=env)
    run_cmd(bin_path, ["--direct", "cool", "deepseek:d1", "deepseek-chat", "30m"], env=env)

    denv = {
        "PATH": os.environ.get("PATH", "/usr/bin:/bin"),
        "AUTH_ROUTER_STATE_DIR": sdir,
        "AUTH_ROUTER_CLIENT_IDLE_MS": "400",
    }
    proc = subprocess.Popen(
        [
            bin_path,
            "daemon",
            "--socket",
            sock,
            "--restricted-socket",
            rsock,
            "--state-dir",
            sdir,
            "--no-bg-refresh",
        ],
        env=denv,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
    )
    try:
        for _ in range(50):
            if os.path.exists(sock) and os.path.exists(rsock):
                break
            time.sleep(0.05)

        future_ms = int(time.time() * 1000) + 2000000
        req_route = {
            "v": 1,
            "op": "route",
            "routes": [{"provider": "deepseek", "model": "deepseek-chat"}],
            "now_ms": future_ms,
        }
        rp = unix_rpc_raw(sock, json.dumps(req_route))
        assert rp["ok"] is True and rp["login_id"] == "d1", rp

        rr = unix_rpc_raw(rsock, json.dumps(req_route))
        assert rr["ok"] is True and rr["login_id"] == "d2", rr

        for bad_cool in [
            {"v": 1, "op": "cool", "id": "deepseek:d1\tmodel", "model": "m", "duration": "60s"},
            {"v": 1, "op": "cool", "id": "deepseek:d1\nfoo", "model": "m", "duration": "60s"},
            {"v": 1, "op": "cool", "id": "deepseek:d1", "model": "m", "duration": "NaN s"},
            {"v": 1, "op": "cool", "id": "deepseek:d1", "model": "m", "duration": "inf s"},
            {"v": 1, "op": "cool", "id": "deepseek:d1", "model": "m", "duration": "1e300 s"},
            {"v": 1, "op": "cool", "id": "deepseek:d1", "model": "m", "duration": "30d"},
            {"v": 1, "op": "cool", "id": "deepseek:d1", "model": "m", "cooldown_ms": 100000000000},
            {"v": 1, "op": "cool", "id": "deepseek:d1", "model": "m", "cooldown_ms": -100},
        ]:
            rc = unix_rpc_raw(rsock, json.dumps(bad_cool))
            assert rc["ok"] is False, f"expected cool rejection for {bad_cool}, got {rc}"

        slow = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
        slow.settimeout(2)
        slow.connect(sock)
        slow.setsockopt(socket.SOL_SOCKET, socket.SO_RCVBUF, 4096)
        payload = (json.dumps({"v": 1, "op": "list"}) + "\n").encode() * 64
        slow.sendall(payload)
        time.sleep(0.9)
        evicted = False
        try:
            while True:
                data = slow.recv(4096)
                if not data:
                    evicted = True
                    break
        except (ConnectionResetError, BrokenPipeError, OSError):
            evicted = True
        slow.close()
        assert evicted, "slow-reader client was not evicted after idle timeout"

        r_ping = unix_rpc_raw(sock, json.dumps({"v": 1, "op": "ping"}))
        assert r_ping["ok"] is True
        print("PASS restricted now_ms ignored + cool validation + slow-reader eviction")
    finally:
        proc.send_signal(signal.SIGTERM)
        proc.wait(timeout=5)


def test_sigterm_inflight_and_pipelined_refresh(bin_path, tmp_dir):
    crt, key = gen_self_signed_cert(tmp_dir, "pipe_cert")
    srv_fast, port_fast, _ = start_https_token_server(crt, key, delay_s=0.25, chunked=False)
    sdir = os.path.join(tmp_dir, "pipe_state")
    os.makedirs(sdir, mode=0o700, exist_ok=True)
    sock = os.path.join(tmp_dir, "pipe.sock")
    past = int(time.time() * 1000) - 60000
    with open(os.path.join(sdir, "logins"), "w") as f:
        f.write(f"p1\told-p1\tref-p1\t{past}\t0\t\n")
    denv = {
        "PATH": os.environ.get("PATH", "/usr/bin:/bin"),
        "AUTH_ROUTER_STATE_DIR": sdir,
        "CREST_AUTH_TOKEN_URL": f"https://localhost:{port_fast}/token",
        "AUTH_ROUTER_CA_FILE": crt,
    }
    proc = subprocess.Popen(
        [bin_path, "daemon", "--socket", sock, "--state-dir", sdir, "--no-bg-refresh"],
        env=denv,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
    )
    try:
        for _ in range(50):
            if os.path.exists(sock):
                break
            time.sleep(0.05)
        sc = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
        sc.settimeout(5)
        sc.connect(sock)
        req1 = json.dumps({"v": 1, "op": "token", "provider": "anthropic", "model": "claude-opus-5-5"})
        req2 = json.dumps({"v": 1, "op": "ping"})
        sc.sendall((req1 + "\n" + req2 + "\n").encode())
        sc.shutdown(socket.SHUT_WR)
        buf = b""
        while True:
            chunk = sc.recv(4096)
            if not chunk:
                break
            buf += chunk
        sc.close()
        lines = [json.loads(ln) for ln in buf.decode().splitlines() if ln.strip()]
        assert len(lines) == 2, f"expected 2 pipelined responses, got {lines}"
        assert lines[0]["ok"] is True and lines[0]["access"] == "fresh-tok-1", lines[0]
        assert lines[1]["ok"] is True and "pid" in lines[1], lines[1]
    finally:
        proc.send_signal(signal.SIGTERM)
        proc.wait(timeout=5)
        srv_fast.shutdown()
        srv_fast.server_close()

    srv_slow, port_slow, _ = start_https_token_server(crt, key, delay_s=8.0, chunked=False)
    sdir2 = os.path.join(tmp_dir, "term_state")
    os.makedirs(sdir2, mode=0o700, exist_ok=True)
    sock2 = os.path.join(tmp_dir, "term.sock")
    with open(os.path.join(sdir2, "logins"), "w") as f:
        f.write(f"s1\told-s1\tref-s1\t{past}\t0\t\n")
    denv2 = {
        "PATH": os.environ.get("PATH", "/usr/bin:/bin"),
        "AUTH_ROUTER_STATE_DIR": sdir2,
        "CREST_AUTH_TOKEN_URL": f"https://localhost:{port_slow}/token",
        "AUTH_ROUTER_CA_FILE": crt,
    }
    proc2 = subprocess.Popen(
        [bin_path, "daemon", "--socket", sock2, "--state-dir", sdir2, "--no-bg-refresh"],
        env=denv2,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
    )
    try:
        for _ in range(50):
            if os.path.exists(sock2):
                break
            time.sleep(0.05)
        st_sock = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
        st_sock.settimeout(5)
        st_sock.connect(sock2)
        st_sock.sendall(
            (json.dumps({"v": 1, "op": "token", "provider": "anthropic", "model": "claude-opus-5-5"}) + "\n").encode()
        )
        time.sleep(0.25)
        t0 = time.monotonic()
        proc2.send_signal(signal.SIGTERM)
        rc = proc2.wait(timeout=3)
        elapsed = time.monotonic() - t0
        st_sock.close()
        assert rc == 0, f"expected clean SIGTERM exit 0, got {rc}"
        assert elapsed < 2.0, f"SIGTERM hung with in-flight worker: {elapsed:.2f}s"
        print(f"PASS pipelined refresh + prompt SIGTERM with in-flight worker ({elapsed:.2f}s)")
    finally:
        if proc2.poll() is None:
            proc2.kill()
            proc2.wait()
        srv_slow.shutdown()
        srv_slow.server_close()



def test_order_lock_atomic_rmw(bin_path, tmp_dir):
    sdir = os.path.join(tmp_dir, "order_lock_state")
    os.makedirs(sdir, mode=0o700, exist_ok=True)
    env = {"AUTH_ROUTER_STATE_DIR": sdir}
    run_cmd(bin_path, ["--direct", "add", "deepseek", "d1", "sk-d1"], env=env)
    run_cmd(bin_path, ["--direct", "add", "deepseek", "d2", "sk-d2"], env=env)
    run_cmd(bin_path, ["--direct", "add", "deepseek", "d3", "sk-d3"], env=env)
    run_cmd(bin_path, ["--direct", "order", "d1", "d2", "d3"], env=env)

    lock_path = os.path.join(sdir, "order.lock")
    order_path = os.path.join(sdir, "order")
    lfd = os.open(lock_path, os.O_RDWR | os.O_CREAT, 0o600)
    try:
        fcntl.flock(lfd, fcntl.LOCK_EX)
        clean_env = {"PATH": os.environ.get("PATH", "/usr/bin:/bin"), "AUTH_ROUTER_STATE_DIR": sdir}
        p = subprocess.Popen(
            [bin_path, "--direct", "top", "d3"],
            env=clean_env,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )
        time.sleep(0.15)
        assert p.poll() is None, "top did not wait for order.lock"
        with open(order_path, "w") as f:
            f.write("d2\nd1\nd3\n")
        fcntl.flock(lfd, fcntl.LOCK_UN)
        out, err = p.communicate(timeout=5)
        assert p.returncode == 0, f"top failed: {err}"
    finally:
        os.close(lfd)

    with open(order_path) as f:
        lines = [ln.strip() for ln in f.read().splitlines() if ln.strip()]
    assert lines == ["d3", "d2", "d1"], f"order RMW lost concurrent update: {lines}"
    print("PASS atomic /order.lock read-modify-write")



def test_concurrent_direct_oauth_refresh_serialization(bin_path, tmp_dir):
    crt, key = gen_self_signed_cert(tmp_dir, "direct_oa")
    srv, port, state = start_https_token_server(crt, key, delay_s=0.4, chunked=False)
    sdir = os.path.join(tmp_dir, "direct_oa_serial")
    os.makedirs(sdir, mode=0o700, exist_ok=True)
    past = int(time.time() * 1000) - 60_000
    auth_json = {
        "xai-main": {
            "provider": "xai",
            "type": "oauth",
            "access": "old-xai",
            "refresh": "ref-xai",
            "expires": past,
            "project": "proj-x",
            "account_id": "acct-x",
        }
    }
    with open(os.path.join(sdir, "auth.json"), "w") as f:
        json.dump(auth_json, f)
    env = {
        "PATH": os.environ.get("PATH", "/usr/bin:/bin"),
        "AUTH_ROUTER_STATE_DIR": sdir,
        "XAI_OAUTH_TOKEN_URL": f"https://localhost:{port}/token",
        "AUTH_ROUTER_CA_FILE": crt,
    }
    try:
        p1 = subprocess.Popen(
            [bin_path, "--direct", "token", "xai", "--json"],
            env=env,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )
        p2 = subprocess.Popen(
            [bin_path, "--direct", "token", "xai", "--json"],
            env=env,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )
        out1, err1 = p1.communicate(timeout=10)
        out2, err2 = p2.communicate(timeout=10)
        assert p1.returncode == 0, f"p1 failed: {err1}"
        assert p2.returncode == 0, f"p2 failed: {err2}"
        r1 = json.loads(out1)
        r2 = json.loads(out2)
        assert r1["access"] == "fresh-tok-1", r1
        assert r2["access"] == "fresh-tok-1", r2
        assert r1["project"] == "proj-x" and r1["account_id"] == "acct-x", r1
        assert r2["project"] == "proj-x" and r2["account_id"] == "acct-x", r2
        assert state["count"] == 1, f"expected exactly 1 refresh POST, got {state['count']}"
        print("PASS concurrent --direct OAuth refresh serialization (1 POST)")
    finally:
        srv.shutdown()
        srv.server_close()


def test_crest_auth_dropin_compat(bin_path, tmp_dir):
    crest_path = os.path.join(os.path.dirname(bin_path), "crest-auth")
    assert os.path.islink(crest_path), f"missing crest-auth symlink at {crest_path}"
    assert os.path.realpath(crest_path) == os.path.realpath(bin_path)

    sdir = os.path.join(tmp_dir, "dropin_compat")
    os.makedirs(sdir, mode=0o700, exist_ok=True)
    future = int(time.time() * 1000) + 3_600_000
    with open(os.path.join(sdir, "logins"), "w") as f:
        f.write(f"personal\tacc-personal\tref-personal\t{future}\t0\t\n")
    auth_json = {
        "codex1": {
            "provider": "openai-codex",
            "type": "oauth",
            "access": "oa-codex-tok",
            "refresh": "oa-codex-ref",
            "expires": future,
            "extra": {
                "project": "p-123",
                "account_id": "acc-456",
                "plan": "pro",
            },
        },
        "ds1": {
            "provider": "deepseek",
            "type": "api_key",
            "key": "sk-ds-secret",
        },
        "acp1": {
            "provider": "antigravity-acp",
            "type": "acp",
        },
    }
    with open(os.path.join(sdir, "auth.json"), "w") as f:
        json.dump(auth_json, f)
    env = {"AUTH_ROUTER_STATE_DIR": sdir}

    r_list = json.loads(run_cmd(crest_path, ["--direct", "json", "list"], env=env).stdout)
    logins = r_list["logins"]
    by_name = {x["name"]: x for x in logins}
    assert set(by_name.keys()) == {"personal", "codex1", "ds1"}, logins
    assert by_name["personal"]["kind"] == "login" and by_name["personal"]["state"] == "ok", by_name["personal"]
    assert by_name["codex1"]["kind"] == "oauth" and by_name["codex1"]["state"] == "ok", by_name["codex1"]
    assert by_name["ds1"]["kind"] == "key" and by_name["ds1"]["state"] == "ok", by_name["ds1"]
    cred_names = {x["name"] for x in r_list["credentials"]}
    assert "acp1" in cred_names, r_list["credentials"]

    r_oa = json.loads(run_cmd(crest_path, ["--direct", "json", "token", "openai-codex"], env=env).stdout)
    assert r_oa["login"] == "codex1" and r_oa["login_id"] == "codex1", r_oa
    assert r_oa["access"] == "oa-codex-tok", r_oa
    assert r_oa["project"] == "p-123" and r_oa["account_id"] == "acc-456" and r_oa["plan"] == "pro", r_oa
    assert "error" not in r_oa, r_oa

    r_key = json.loads(run_cmd(crest_path, ["--direct", "json", "token", "deepseek"], env=env).stdout)
    assert r_key["login"] == "ds1" and r_key["login_id"] == "ds1", r_key
    assert r_key["key"] == "sk-ds-secret" and r_key["api_key"] == "sk-ds-secret", r_key
    assert "error" not in r_key, r_key

    r_c200 = json.loads(
        run_cmd(crest_path, ["--direct", "json", "cool", "personal", "claude-sonnet-4", "200"], env=env).stdout
    )
    assert r_c200["id"] == "anthropic:personal", r_c200
    assert r_c200["limited"] is False and r_c200["retry"] is False, r_c200

    r_c429 = json.loads(
        run_cmd(
            crest_path,
            ["--direct", "json", "cool", "personal", "claude-sonnet-4", "429", "retry-after=30"],
            env=env,
        ).stdout
    )
    assert r_c429["id"] == "anthropic:personal", r_c429
    assert r_c429["limited"] is True and r_c429["retry"] is True, r_c429

    p_cool = run_cmd(crest_path, ["--direct", "json", "token", "anthropic", "claude-sonnet-4"], env=env)
    assert p_cool.returncode == 0, p_cool.stderr
    r_cool = json.loads(p_cool.stdout)
    assert "error" in r_cool and r_cool["retry"] > 0 and r_cool["retry"] <= 35, r_cool
    assert r_cool["status"] == 429, r_cool

    r_c1 = json.loads(run_cmd(crest_path, ["--direct", "json", "cool", "ds1"], env=env).stdout)
    assert r_c1["id"] == "deepseek:ds1", r_c1
    assert r_c1["limited"] is True and r_c1["retry"] is True, r_c1
    p_ds = run_cmd(crest_path, ["--direct", "json", "token", "deepseek"], env=env)
    assert p_ds.returncode == 0
    r_ds = json.loads(p_ds.stdout)
    assert "error" in r_ds and r_ds["retry"] > 0, r_ds

    print("PASS crest-auth symlink + drop-in JSON list/token/cool compatibility")


def test_forked_tls13_children(bin_path, tmp_dir):
    crt, key = gen_self_signed_cert(
        tmp_dir, "fork_tls13_ec", key_args=["-newkey", "ec", "-pkeyopt", "ec_paramgen_curve:prime256v1"]
    )
    srv, port, st = start_https_token_server(
        crt, key, delay_s=0.15, chunked=False, tls_version=ssl.TLSVersion.TLSv1_3
    )
    sdir = os.path.join(tmp_dir, "fork_tls13_state")
    os.makedirs(sdir, mode=0o700, exist_ok=True)
    sock = os.path.join(tmp_dir, "fork_tls13.sock")
    with open(os.path.join(sdir, "logins"), "w") as f:
        f.write("acct1\told-1\tref-1\t1000\t0\t\n")
    with open(os.path.join(sdir, "auth.json"), "w") as f:
        json.dump(
            {
                "xai1": {
                    "type": "oauth",
                    "provider": "xai",
                    "access": "old-xai",
                    "refresh": "ref-xai",
                    "expires": 1000,
                }
            },
            f,
        )

    denv = {
        "PATH": os.environ.get("PATH", "/usr/bin:/bin"),
        "AUTH_ROUTER_STATE_DIR": sdir,
        "CREST_AUTH_TOKEN_URL": f"https://localhost:{port}/token",
        "XAI_OAUTH_TOKEN_URL": f"https://localhost:{port}/token",
        "AUTH_ROUTER_CA_FILE": crt,
    }
    proc = subprocess.Popen(
        [
            bin_path,
            "daemon",
            "--socket",
            sock,
            "--state-dir",
            sdir,
            "--no-bg-refresh",
        ],
        env=denv,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
    )
    try:
        ping = wait_for_daemon(bin_path, sock, denv)
        assert ping["ok"] is True

        with concurrent.futures.ThreadPoolExecutor(max_workers=2) as ex:
            f1 = ex.submit(
                run_cmd,
                bin_path,
                ["--socket", sock, "token", "anthropic", "claude-opus-5-5", "--json"],
                denv,
            )
            f2 = ex.submit(
                run_cmd,
                bin_path,
                ["--socket", sock, "token", "xai", "grok-4", "--json"],
                denv,
            )
            r1 = json.loads(f1.result().stdout)
            r2 = json.loads(f2.result().stdout)

        assert r1["ok"] is True and r1["credential_id"] == "anthropic:acct1", r1
        assert r2["ok"] is True and r2["credential_id"] == "xai:xai1", r2
        assert {r1["access"], r2["access"]} == {"fresh-tok-1", "fresh-tok-2"}, (r1, r2)
        assert st["count"] == 2, st
    finally:
        proc.terminate()
        try:
            proc.wait(timeout=5)
        except subprocess.TimeoutExpired:
            proc.kill()
            proc.wait()
        srv.shutdown()
        srv.server_close()

    print("PASS forked daemon TLS 1.3 children")

def test_sha1_root_ca_chain(bin_path, tmp_dir):
    root_key = os.path.join(tmp_dir, "sha1_root.key")
    root_crt = os.path.join(tmp_dir, "sha1_root.crt")
    root_cfg = os.path.join(tmp_dir, "sha1_root.cnf")
    leaf_key = os.path.join(tmp_dir, "sha1_leaf.key")
    leaf_csr = os.path.join(tmp_dir, "sha1_leaf.csr")
    leaf_crt = os.path.join(tmp_dir, "sha1_leaf.crt")
    leaf_ext = os.path.join(tmp_dir, "sha1_leaf.ext")
    with open(root_cfg, "w") as f:
        f.write(
            "[req]\n"
            "distinguished_name=dn\n"
            "x509_extensions=v3_ca\n"
            "prompt=no\n"
            "[dn]\n"
            "CN=Legacy SHA1 Root CA\n"
            "[v3_ca]\n"
            "basicConstraints=critical,CA:TRUE\n"
            "keyUsage=critical,keyCertSign,cRLSign\n"
        )
    subprocess.run(
        [
            "openssl", "req", "-x509", "-sha1",
            "-newkey", "rsa:2048",
            "-keyout", root_key, "-out", root_crt,
            "-days", "2", "-nodes", "-config", root_cfg,
        ],
        check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
    )
    subprocess.run(
        [
            "openssl", "req", "-new", "-newkey", "rsa:2048", "-nodes",
            "-keyout", leaf_key, "-out", leaf_csr, "-subj", "/CN=localhost",
        ],
        check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
    )
    with open(leaf_ext, "w") as f:
        f.write(
            "basicConstraints=CA:FALSE\n"
            "subjectAltName=DNS:localhost,IP:127.0.0.1\n"
            "keyUsage=digitalSignature,keyEncipherment\n"
            "extendedKeyUsage=serverAuth\n"
        )
    subprocess.run(
        [
            "openssl", "x509", "-req", "-sha256",
            "-in", leaf_csr, "-CA", root_crt, "-CAkey", root_key,
            "-CAcreateserial", "-out", leaf_crt, "-days", "2", "-extfile", leaf_ext,
        ],
        check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
    )

    srv, port, st = start_https_token_server(
        leaf_crt, leaf_key, delay_s=0.0, chunked=False, tls_version=ssl.TLSVersion.TLSv1_3
    )
    sdir = os.path.join(tmp_dir, "sha1_root_state")
    os.makedirs(sdir, mode=0o700, exist_ok=True)
    with open(os.path.join(sdir, "logins"), "w") as f:
        f.write("acct1\told-1\tref-1\t1000\t0\t\n")
    try:
        env = {
            "PATH": os.environ.get("PATH", "/usr/bin:/bin"),
            "AUTH_ROUTER_STATE_DIR": sdir,
            "CREST_AUTH_TOKEN_URL": f"https://localhost:{port}/token",
            "AUTH_ROUTER_CA_FILE": root_crt,
        }
        p = run_cmd(bin_path, ["--direct", "token", "anthropic", "claude-opus-5-5", "--json"], env)
        res = json.loads(p.stdout)
        assert res["ok"] is True and res["access"] == "fresh-tok-1", res
        assert st["count"] == 1, st
    finally:
        srv.shutdown()
        srv.server_close()

    print("PASS SHA-1 root CA + SHA-256 leaf chain verification")


def start_quota_server(crt, key):
    state = {"hits": {}, "lock": threading.Lock(), "slow_vercel": False, "token_posts": 0, "headers": {}}

    class Handler(http.server.BaseHTTPRequestHandler):
        def log_message(self, fmt, *args):
            pass

        def reply(self, code, payload, extra=None):
            body = json.dumps(payload).encode()
            self.send_response(code)
            self.send_header("Content-Type", "application/json")
            self.send_header("Content-Length", str(len(body)))
            for k, v in (extra or {}).items():
                self.send_header(k, v)
            self.end_headers()
            self.wfile.write(body)

        def count(self, key):
            with state["lock"]:
                state["hits"][key] = state["hits"].get(key, 0) + 1
                state["headers"][key] = dict(self.headers.items())

        def do_GET(self):
            auth = self.headers.get("Authorization", "")
            if self.path == "/api/oauth/usage":
                tok = auth.removeprefix("Bearer ")
                self.count("anthropic:" + tok)
                if self.headers.get("anthropic-beta") != "oauth-2025-04-20":
                    return self.reply(400, {"error": "missing beta"})
                if tok == "tok-b":
                    return self.reply(429, {"error": "slow down"}, {"Retry-After": "120"})
                if tok in ("tok-a", "fresh-tok-1"):
                    return self.reply(200, {
                        "five_hour": {"utilization": 12.4, "resets_at": "2099-01-01T05:00:00.250000+00:00"},
                        "seven_day": {"utilization": "40", "resets_at": "2099-01-07T00:00:00Z"},
                        "seven_day_sonnet": {"utilization": 7, "resets_at": 4070908800},
                        "seven_day_opus": None,
                        "limits": [{"kind": "weekly_scoped", "percent": 55, "resets_at": "2099-01-07T00:00:00Z", "scope": {"model": {"display_name": "Fable"}}}],
                        "extra_usage": {"is_enabled": True, "utilization": 65.2, "used_credits": 136923.0, "monthly_limit": 210000, "currency": "USD", "decimal_places": 2},
                        "subscription_type": "max",
                    })
                return self.reply(401, {"error": "bad token"})
            if self.path == "/backend-api/wham/usage":
                self.count("codex")
                if auth != "Bearer cx-tok" or self.headers.get("chatgpt-account-id") != "acct-1":
                    return self.reply(403, {"error": "denied"})
                return self.reply(200, {
                    "plan_type": "plus",
                    "rate_limit": {
                        "primary_window": {"used_percent": 40, "limit_window_seconds": 18000, "reset_at": 4070908800},
                        "secondary_window": {"used_percent": 7, "limit_window_seconds": 604800, "reset_after_seconds": 3600},
                    },
                    "spend_control": {"reached": False, "individual_limit": {"unit": "credit", "limit": "30000", "used": "21800.5", "used_percent": 73, "reset_at": 4070908800}},
                })
            if self.path == "/v1/credits":
                self.count("vercel")
                if state["slow_vercel"]:
                    time.sleep(4)
                if auth != "Bearer vck-secret-123" or self.headers.get("ai-gateway-auth-method") != "api-key":
                    return self.reply(401, {"error": "denied"})
                return self.reply(200, {"balance": "12.5", "total_used": "3"})
            self.reply(404, {})

        def do_POST(self):
            length = int(self.headers.get("Content-Length", "0"))
            _ = self.rfile.read(length) if length > 0 else b""
            if self.path == "/token":
                with state["lock"]:
                    state["token_posts"] += 1
                    n = state["token_posts"]
                return self.reply(200, {"access_token": f"fresh-tok-{n}", "refresh_token": f"fresh-ref-{n}", "expires_in": 3600})
            if self.path == "/v1internal:retrieveUserQuota":
                self.count("agy")
                if self.headers.get("Authorization") != "Bearer agy-access-tok":
                    return self.reply(401, {"error": "denied"})
                return self.reply(200, {"buckets": [
                    {"modelId": "gemini-4-carbon-low", "remainingFraction": 0.75, "resetTime": "2099-01-01T00:00:00Z"},
                    {"modelId": "gemini-4-carbon-high", "remainingFraction": 0.5, "resetTime": "2099-01-02T00:00:00Z"},
                    {"modelId": "gemini-4-neon", "resetTime": "2099-01-03T00:00:00Z"},
                    {"modelId": "claude-opus-5-5", "remainingFraction": 1, "resetTime": "2099-01-01T00:00:00Z"},
                    {"modelId": "gpt-oss-120b", "remainingFraction": 0.9, "resetTime": "2099-01-01T00:00:00Z"},
                    {"modelId": "internal-feature", "remainingFraction": 1},
                ]})
            self.reply(404, {})

    srv = http.server.ThreadingHTTPServer(("127.0.0.1", 0), Handler)
    ctx = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER)
    ctx.load_cert_chain(certfile=crt, keyfile=key)
    srv.socket = ctx.wrap_socket(srv.socket, server_side=True)
    t = threading.Thread(target=srv.serve_forever, daemon=True)
    t.start()
    return srv, srv.server_address[1], state


def test_quota_and_atop(bin_path, tmp_dir):
    crt, key = gen_self_signed_cert(tmp_dir, "qcert")
    srv, port, st = start_quota_server(crt, key)
    sdir = os.path.join(tmp_dir, "quota_state")
    os.makedirs(os.path.join(sdir, "antigravity", "gem"), mode=0o700, exist_ok=True)
    future = int(time.time() * 1000) + 3600000
    with open(os.path.join(sdir, "logins"), "w") as f:
        f.write(f"alpha\ttok-a\tref-a\t{future}\t0\t\n")
        f.write(f"beta\ttok-b\tref-b\t{future}\t0\t\n")
        f.write("gamma\texpired-tok\tref-gamma\t1000\t0\t\n")
        f.write("unfin\t\t\t0\t0\tverif\n")
    with open(os.path.join(sdir, "auth.json"), "w") as f:
        json.dump({
            "openai-codex": {"type": "oauth", "provider": "openai-codex", "access": "cx-tok", "refresh": "cx-ref", "expires": future, "extra": {"account_id": "acct-1"}},
            "vercel-ai-gateway": {"type": "api_key", "key": "vck-secret-123"},
            "gem": {"type": "acp", "provider": "antigravity-acp"},
            "deepseek": {"type": "api_key", "provider": "deepseek", "key": "sk-deep-777"},
        }, f)
    with open(os.path.join(sdir, "antigravity", "gem", "crest-login.json"), "w") as f:
        json.dump({"version": 2, "provider": "antigravity-cli", "email": "gem@example.com"}, f)
    agy = os.path.join(tmp_dir, "agy")
    for sub, email, tok in (("aaa", "other@example.com", "agy-wrong-tok"), ("bbb", "gem@example.com", "agy-access-tok")):
        d = os.path.join(agy, "gem", sub, "antigravity-cli")
        os.makedirs(d, exist_ok=True)
        with open(os.path.join(d, "antigravity-oauth-token"), "w") as f:
            json.dump({"token": {"access_token": tok, "refresh_token": "agy-ref", "token_type": "Bearer", "expiry": "2099-01-01T00:00:00.000Z"}, "auth_method": "consumer", "id_token_email": email}, f)

    base = f"https://localhost:{port}"
    denv = {
        "PATH": os.environ.get("PATH", "/usr/bin:/bin"),
        "AUTH_ROUTER_STATE_DIR": sdir,
        "AUTH_ROUTER_CA_FILE": crt,
        "CREST_AUTH_TOKEN_URL": f"{base}/token",
        "AUTH_ROUTER_ANTHROPIC_USAGE_URL": f"{base}/api/oauth/usage",
        "CODEX_BASE_URL": f"{base}/backend-api/codex",
        "AUTH_ROUTER_VERCEL_BASE": base,
        "GOOGLE_ANTIGRAVITY_URL": base,
        "AUTH_ROUTER_AGY_ROOT": agy,
        "AUTH_ROUTER_QUOTA_MIN_MS": "0",
        "AUTH_ROUTER_QUOTA_TIMEOUT_MS": "1500",
    }
    sock = os.path.join(tmp_dir, "quota.sock")
    rsock = os.path.join(tmp_dir, "quota-r.sock")
    proc = subprocess.Popen(
        [bin_path, "daemon", "--socket", sock, "--restricted-socket", rsock, "--state-dir", sdir, "--no-bg-refresh"],
        env=denv, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
    )
    try:
        wait_for_daemon(bin_path, sock, denv)
        out = run_cmd(bin_path, ["--socket", sock, "quota", "--json"], env=denv).stdout
        for secret in ("tok-a", "tok-b", "ref-", "cx-tok", "cx-ref", "vck-secret-123", "agy-access-tok", "agy-ref", "fresh-tok", "sk-deep"):
            assert secret not in out, f"quota output leaked {secret}"
        q = json.loads(out)
        assert q["ok"] is True, q
        rows = {r["id"]: r for r in q["accounts"]}
        assert len(rows) == 8, sorted(rows)
        a = rows["anthropic:alpha"]
        wins = {w["label"]: w for w in a["windows"]}
        assert a["status"] == "ok" and a["plan"] == "max", a
        assert wins["5h"]["used"] == 12 and wins["5h"]["resets_ms"] == 4070926800250, wins["5h"]
        assert wins["7d"]["used"] == 40 and wins["7d"]["resets_ms"] == 4071427200000, wins["7d"]
        assert wins["7d sonnet"]["used"] == 7 and wins["7d sonnet"]["resets_ms"] == 4070908800000
        assert wins["7d Fable"]["used"] == 55 and "7d opus" not in wins
        assert wins["monthly"]["used"] == 65 and a["note"] == "USD 1369.23/2100.00", a
        b = rows["anthropic:beta"]
        assert b["status"] == "error" and b["error"] == "HTTP 429 (rate limited), retry after 120s" and b["retry_after_s"] == 120, b
        assert b["windows"] == [] and b["next_ms"] - b["fetched_ms"] >= 120000, b
        g = rows["anthropic:gamma"]
        assert g["status"] == "ok" and st["token_posts"] == 1, (g, st["token_posts"])
        with open(os.path.join(sdir, "logins")) as f:
            assert "fresh-ref-1" in f.read(), "refreshed login must be persisted through the store"
        u = rows["anthropic:unfin"]
        assert u["status"] == "error" and "never finished" in u["error"], u
        c = rows["openai-codex"]
        cw = {w["label"]: w for w in c["windows"]}
        assert c["status"] == "ok" and c["plan"] == "plus", c
        assert cw["5h"]["used"] == 40 and cw["5h"]["resets_ms"] == 4070908800000, cw
        assert cw["7d"]["used"] == 7 and abs(cw["7d"]["resets_ms"] - (q["now_ms"] + 3600000)) < 60000, cw
        assert cw["spend"]["used"] == 73 and c["note"] == "21800/30000 credits", c
        hdr = st["headers"]["codex"]
        assert hdr.get("originator") == "pi" and hdr.get("chatgpt-account-id") == "acct-1"
        v = rows["vercel-ai-gateway"]
        assert v["status"] == "ok" and v["balance"] == "12.50" and v["total_used"] == "3.00", v
        gm = rows["antigravity-acp:gem"]
        assert gm["status"] == "unsupported" and st["hits"].get("agy", 0) == 0, (gm, st["hits"])
        ds = rows["deepseek"]
        assert ds["status"] == "unsupported", ds

        b_hits = st["hits"]["anthropic:tok-b"]
        q2 = json.loads(run_cmd(bin_path, ["--socket", sock, "quota", "--json"], env=denv).stdout)
        rows2 = {r["id"]: r for r in q2["accounts"]}
        assert st["hits"]["anthropic:tok-b"] == b_hits, "retry-after must hold the 429 account back"
        assert rows2["anthropic:beta"].get("cached") is True and rows2["anthropic:beta"]["status"] == "error"
        assert rows2["deepseek"].get("cached") is True
        assert st["hits"]["codex"] == 2 and not rows2["openai-codex"].get("cached")

        denied = unix_rpc_raw(rsock, json.dumps({"v": 1, "op": "quota"}))
        assert denied["ok"] is False and "restricted" in denied["error"], denied

        st["slow_vercel"] = True
        box = {}

        def slow_call():
            t0 = time.time()
            box["out"] = run_cmd(bin_path, ["--socket", sock, "quota", "--json"], env=denv).stdout
            box["elapsed"] = time.time() - t0

        th = threading.Thread(target=slow_call)
        th.start()
        time.sleep(0.3)
        t0 = time.time()
        ping = unix_rpc_raw(sock, json.dumps({"v": 1, "op": "ping"}))
        assert ping["ok"] is True and time.time() - t0 < 1.0, "daemon must stay responsive during a quota round"
        th.join(timeout=20)
        q3 = json.loads(box["out"])
        rows3 = {r["id"]: r for r in q3["accounts"]}
        assert box["elapsed"] < 3.5, f"slow provider stalled the view: {box['elapsed']:.2f}s"
        assert rows3["vercel-ai-gateway"]["status"] == "error" and "timed out" in rows3["vercel-ai-gateway"]["error"], rows3["vercel-ai-gateway"]
        assert rows3["anthropic:alpha"]["status"] == "ok" and rows3["openai-codex"]["status"] == "ok"
        time.sleep(4)
        st["slow_vercel"] = False

        atop = os.path.join(os.path.dirname(bin_path), "atop")
        assert os.path.islink(atop) and os.readlink(atop) == "auth-router", "atop must be a symlink to auth-router"
        t0 = time.time()
        table = run_cmd(atop, ["--socket", sock], env=denv).stdout
        assert time.time() - t0 < 5
        assert "\x1b" not in table, "piped atop must not emit terminal escapes"
        lines = table.splitlines()
        assert lines[0].split()[:3] == ["PROVIDER", "ACCOUNT", "WINDOW"], lines[0]
        alpha = next(l for l in lines if " alpha " in l)
        assert "5h" in alpha and "12%" in alpha and "#---------" in alpha, alpha
        beta = next(l for l in lines if " beta " in l)
        assert "error" in beta and "HTTP 429" in beta, beta
        assert any("balance $12.50" in l for l in lines), table
        assert any("antigravity-acp" in l and "Antigravity direct quota probe disabled" in l for l in lines), table
        for secret in ("tok-a", "cx-tok", "vck-secret-123", "agy-access-tok"):
            assert secret not in table
        aj = json.loads(run_cmd(atop, ["--socket", sock, "--json"], env=denv).stdout)
        assert aj["ok"] is True and len(aj["accounts"]) == 8

        st["slow_vercel"] = True
        dt0 = time.time()
        dq = json.loads(run_cmd(bin_path, ["--state-dir", sdir, "--direct", "quota", "--json"], env=denv).stdout)
        assert time.time() - dt0 < 3.5, "direct mode must not wait on an abandoned probe"
        assert {r["id"]: r for r in dq["accounts"]}["vercel-ai-gateway"]["status"] == "error"
        st["slow_vercel"] = False

        tenv = dict(denv, TERM="xterm-256color", XDG_STATE_HOME=os.path.join(tmp_dir, "quota_xdg"))
        tv = AtopPty(atop, ["--direct"], tenv, 120, 40)
        ready = lambda s: "vercel" in s.text() and "fetching" not in s.text()
        assert tv.pump(ready, timeout=20), tv.scr.text()
        a0, b0 = st["hits"]["anthropic:tok-a"], st["hits"]["anthropic:tok-b"]
        os.write(tv.master, b"r")
        assert tv.pump(lambda s: st["hits"]["anthropic:tok-a"] > a0 and ready(s), timeout=20), "r must refetch in direct mode"
        assert st["hits"]["anthropic:tok-b"] == b0, "direct-mode atop must keep Retry-After across refreshes"
        os.write(tv.master, b"q")
        tv.finish()
        assert tv.proc.returncode == 0
        print("PASS quota op + atop table + parsers + retry-after cache + refresh lock + timeout isolation + restricted denial")
    finally:
        if proc.poll() is None:
            proc.send_signal(signal.SIGTERM)
            try:
                proc.wait(timeout=5)
            except subprocess.TimeoutExpired:
                proc.kill()
                proc.wait()
        srv.shutdown()
        srv.server_close()


ATOP_NOW = 1795224400000
ATOP_ALT_ON = "\x1b[?1049h"
ATOP_ALT_OFF = "\x1b[?1049l"


def atop_fake_quota():
    n = ATOP_NOW
    h, d = 3600000, 86400000
    gem = []
    for m in ("2.5-flash", "2.5-flash-lite", "2.5-flash-thinking", "2.5-pro", "3-flash", "3.1-flash-image",
              "3.1-flash-lite", "3.5-flash-lite", "3.8-flash", "4-argon", "4-carbon", "4-hydrogen",
              "4-hydrogen-sonar", "4-neon"):
        gem.append(("gemini-" + m, 100, n + 5 * d + 2 * h))
    gem2 = [(l, 40, n + 3 * h) for l, _, _ in gem]

    def acct(i, prov, name, kind, wins, **extra):
        row = {"id": i, "name": name, "provider": prov, "kind": kind,
               "windows": [dict({"label": l, "used": u}, **({"resets_ms": r} if r else {})) for l, u, r in wins],
               "status": "ok", "fetched_ms": n - 60000, "next_ms": n + 60000, "fails": 0}
        row.update(extra)
        return row

    return {"v": 1, "ok": True, "now_ms": n, "accounts": [
        acct("antigravity-acp:gemini", "antigravity-acp", "gemini", "acp", gem),
        acct("anthropic:personal", "anthropic", "personal", "login",
             [("5h", 16, n + 4 * h + 34 * 60000), ("7d", 64, n + 4 * d), ("7d Fable", 0, n + 4 * d)], plan="max"),
        acct("anthropic:anthropic", "anthropic", "anthropic", "login",
             [("5h", 0, 0), ("7d", 17, n + 3 * d + 18 * h), ("7d Fable", 0, n + 3 * d + 18 * h)]),
        acct("anthropic:CU-enterprise", "anthropic", "CU-enterprise", "login", [("monthly", 65, 0)],
             note="USD 1369.23/2100.00"),
        {"id": "anthropic:beta", "name": "beta", "provider": "anthropic", "kind": "login", "status": "error",
         "error": "HTTP 429 (rate limited), retry after 120s", "retry_after_s": 120, "windows": [],
         "fetched_ms": n - 240000, "next_ms": n + 60000, "fails": 1},
        acct("openai-codex", "openai-codex", "openai-codex", "oauth", [("spend", 73, n + 9 * d + 22 * h)],
             note="21801/30000 credits", plan="business"),
        dict(acct("vercel-ai-gateway", "vercel-ai-gateway", "vercel-ai-gateway", "api_key", []),
             balance="244.78", total_used="41295.29"),
        acct("antigravity-acp:work", "antigravity-acp", "work", "acp", gem2),
    ]}


def atop_seed_history(path):
    os.makedirs(os.path.dirname(path), mode=0o700, exist_ok=True)
    last = ATOP_NOW - 600000
    series = {
        ("anthropic:personal", "5h"): [min(100, (i * 7) % 60) for i in range(40)],
        ("anthropic:personal", "7d"): [30 + i for i in range(34)],
        ("anthropic:anthropic", "7d"): [5 + (i % 12) for i in range(50)],
        ("anthropic:CU-enterprise", "monthly"): [40 + i // 2 for i in range(48)],
        ("anthropic:CU-enterprise", "$left"): [126000 - i * 1100 for i in range(48)],
        ("openai-codex", "spend"): [50 + i // 3 for i in range(66)],
        ("vercel-ai-gateway", "$balance"): [30000 - i * 120 for i in range(46)],
        ("antigravity-acp:gemini", "gemini-4-neon"): [60 + i * 2 for i in range(20)] + [100] * 7,
        ("antigravity-acp:work", "gemini-4-neon"): [i % 20 for i in range(30)],
    }
    with open(path, "w") as f:
        f.write("atop-history 1\n")
        for (i, l), v in series.items():
            f.write(f"{i}\t{l}\t{last}\t{','.join(map(str, v))}\n")


def start_fake_quota_daemon(sock_path, payload, holds=None):
    state = {"quota": 0}
    srv = Listener(socket.AF_UNIX, socket.SOCK_STREAM)
    srv.bind(sock_path)
    srv.listen(8)
    body = payload if isinstance(payload, bytes) else (json.dumps(payload) + "\n").encode()

    def serve():
        while True:
            try:
                c, _ = srv.accept()
            except OSError:
                return
            with c:
                buf = b""
                while b"\n" not in buf:
                    chunk = c.recv(4096)
                    if not chunk:
                        break
                    buf += chunk
                try:
                    req = json.loads(buf.split(b"\n")[0] or b"{}")
                except ValueError:
                    req = {}
                if req.get("op") == "quota":
                    state["quota"] += 1
                    c.sendall(body)
                elif req.get("op") == "status" and holds is not None:
                    c.sendall((json.dumps({"v": 1, "ok": True, "holds": holds}) + "\n").encode())
                else:
                    c.sendall(b'{"v":1,"ok":false,"error":"unsupported"}\n')

    threading.Thread(target=serve, daemon=True).start()
    return srv, state


class VtScreen:
    def __init__(self, w, h):
        self.raw = ""
        self.snaps = []
        self.resize(w, h)

    def resize(self, w, h):
        self.w, self.h = w, h
        self.grid = [[" "] * w for _ in range(h)]
        self.x = self.y = 0

    def put(self, ch):
        if 0 <= self.y < self.h and 0 <= self.x < self.w:
            self.grid[self.y][self.x] = ch
        self.x += 1

    def csi(self, params, final):
        if final == "H":
            parts = [int(p) if p.isdigit() else 1 for p in (params.split(";") if params else [])] + [1, 1]
            self.y, self.x = parts[0] - 1, parts[1] - 1
        elif final == "J" and params == "2":
            self.grid = [[" "] * self.w for _ in range(self.h)]
        elif final in "hl" and params == "?1049":
            if final == "l":
                self.snaps.append(self.text())
            self.grid = [[" "] * self.w for _ in range(self.h)]

    def feed(self, data):
        self.raw += data
        i = 0
        while i < len(data):
            c = data[i]
            if c == "\x1b" and i + 1 < len(data) and data[i + 1] == "[":
                j = i + 2
                while j < len(data) and not ("\x40" <= data[j] <= "\x7e"):
                    j += 1
                if j >= len(data):
                    break
                self.csi(data[i + 2:j], data[j])
                i = j + 1
                continue
            if c == "\x1b":
                i += 2
                continue
            if c == "\r":
                self.x = 0
            elif c == "\n":
                self.y += 1
            elif c >= " ":
                self.put(c)
            i += 1

    def text(self):
        return "\n".join("".join(r).rstrip() for r in self.grid) + "\n"


class AtopPty:
    def __init__(self, atop, args, env, w, h):
        self.master, slave = pty.openpty()
        fcntl.ioctl(slave, termios.TIOCSWINSZ, struct.pack("HHHH", h, w, 0, 0))
        self.proc = subprocess.Popen([atop] + args, stdin=slave, stdout=slave, stderr=slave, env=env,
                                     close_fds=True, start_new_session=True)
        os.close(slave)
        self.scr = VtScreen(w, h)
        self.dec = __import__("codecs").getincrementaldecoder("utf-8")("replace")
        self.pending = ""

    def pump(self, pred, timeout=10.0, quiet=0.4):
        end = time.time() + timeout
        last = time.time()
        while time.time() < end:
            r, _, _ = select.select([self.master], [], [], 0.05)
            if r:
                try:
                    data = os.read(self.master, 65536)
                except OSError:
                    data = b""
                if not data:
                    return pred(self.scr)
                self.pending += self.dec.decode(data)
                cut = self.pending.rfind("\x1b")
                tail = ""
                if cut >= 0 and not any("\x40" <= ch <= "\x7e" for ch in self.pending[cut + 2:]):
                    self.pending, tail = self.pending[:cut], self.pending[cut:]
                self.scr.feed(self.pending)
                self.pending = tail
                last = time.time()
            elif pred(self.scr) and time.time() - last >= quiet:
                return True
        return pred(self.scr)

    def key(self, k, pred, what):
        os.write(self.master, k.encode())
        assert self.pump(pred), f"atop did not react to {k!r}: {what}\n{self.scr.text()}"

    def resize(self, w, h):
        fcntl.ioctl(self.master, termios.TIOCSWINSZ, struct.pack("HHHH", h, w, 0, 0))
        self.scr.resize(w, h)
        os.kill(self.proc.pid, signal.SIGWINCH)

    def finish(self, timeout=5):
        self.proc.wait(timeout=timeout)
        self.pump(lambda s: True, timeout=0.3, quiet=0.1)
        attrs = termios.tcgetattr(self.master)
        os.close(self.master)
        return attrs


def atop_golden(name, text):
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), name)
    out_dir = os.environ.get("ATOP_GOLDEN_OUT")
    if out_dir:
        with open(os.path.join(out_dir, name), "w") as f:
            f.write(text)
        return
    with open(path) as f:
        want = f.read()
    if want != text:
        import difflib
        diff = "".join(difflib.unified_diff(want.splitlines(True), text.splitlines(True), "golden/" + name, "got"))
        raise AssertionError(f"atop snapshot {name} differs:\n{diff}")


def test_atop_tty(bin_path, tmp_dir):
    atop = os.path.join(os.path.dirname(bin_path), "atop")
    sock = os.path.join(tmp_dir, "atop-fake.sock")
    payload = atop_fake_quota()
    srv, st = start_fake_quota_daemon(sock, payload)
    xdg = os.path.join(tmp_dir, "atop-xdg")
    hist = os.path.join(xdg, "atop", "history")
    atop_seed_history(hist)
    env = {"PATH": os.environ.get("PATH", "/usr/bin:/bin"), "TERM": "xterm-256color", "TZ": "UTC",
           "XDG_STATE_HOME": xdg, "LANG": "C.UTF-8"}
    args = ["--socket", sock, "--now-ms", str(ATOP_NOW)]
    try:
        piped = run_cmd(atop, args, env=env).stdout
        atop_golden("atop-piped.txt", piped)
        heads = [l.split()[0] for l in piped.splitlines()[1:] if l and not l.startswith(" ")]
        assert heads == ["antigravity-acp", "anthropic", "openai-codex", "vercel-ai-gateway"], piped
        assert "\x1b" not in piped
        with open(hist) as f:
            seeded = f.read()
        assert st["quota"] == 1

        has_data = lambda s: "vercel" in s.text() and "fetching" not in s.text()
        t = AtopPty(atop, args, env, 80, 24)
        assert t.pump(has_data), "atop never drew data at 80x24:\n" + t.scr.text()
        assert t.scr.raw.startswith(ATOP_ALT_ON), repr(t.scr.raw[:40])
        atop_golden("atop-80x24.txt", t.scr.text())
        assert t.scr.text().count("antigravity-acp") == 1 and "work" in t.scr.text(), t.scr.text()
        before = len(t.scr.raw)
        t.pump(lambda s: True, timeout=1.5, quiet=1.2)
        assert len(t.scr.raw) == before, f"idle frame repainted: {t.scr.raw[before:]!r}"
        t.resize(200, 50)
        assert t.pump(has_data), "atop never redrew at 200x50:\n" + t.scr.text()
        atop_golden("atop-200x50.txt", t.scr.text())
        t.key("v", lambda s: "cols" in s.text().splitlines()[0] and "╮╭" in s.text(), "toggle multi-column")
        t.key("v", lambda s: "cols" not in s.text().splitlines()[0] and "╮╭" not in s.text(), "toggle vertical")
        t.key("e", lambda s: "gemini-2.5-pro" in s.text() and "gemini-4-neon +13" not in s.text(), "expand pools")
        t.key("e", lambda s: "gemini-2.5-pro" not in s.text() and "gemini-4-neon +13" in s.text(), "collapse pools")
        t.key("1", lambda s: "gemini-4-neon" not in s.text() and "CU-enterprise" in s.text() and "hidden" in s.text(), "hide panel 1")
        t.key("1", lambda s: "gemini-4-neon" in s.text() and "hidden" not in s.text(), "show panel 1")
        t.key("h", lambda s: "refresh interval" in s.text(), "help")
        t.key("h", lambda s: "refresh interval" not in s.text(), "close help")
        t.key("+", lambda s: " 2m " in s.text().splitlines()[0], "slower refresh")
        t.key("r", lambda s: st["quota"] == 3, "refresh now")
        t.key("q", lambda s: True, "quit")
        attrs = t.finish()
        assert t.proc.returncode == 0, t.proc.returncode
        assert t.scr.raw.endswith(ATOP_ALT_OFF), repr(t.scr.raw[-40:])
        assert attrs[3] & termios.ECHO and attrs[3] & termios.ICANON, "terminal modes not restored"
        assert ";38;5;" in t.scr.raw and ";38;2;" not in t.scr.raw
        for ch in ("\u256d", "\u2570", "\u25a0", "\u00b9", "\u2074"):
            assert ch in t.scr.raw, f"missing {ch!r}"
        assert any(0x2801 <= ord(ch) <= 0x28ff for ch in t.scr.raw), "no braille sparkline drawn"

        with open(hist) as f:
            recorded = f.read()
        assert len(recorded) < 16384 and recorded.startswith("atop-history 1\n"), len(recorded)
        rows = {tuple(l.split("\t")[:2]): l.split("\t") for l in recorded.splitlines()[1:]}
        assert rows[("anthropic:personal", "5h")][2] == str(ATOP_NOW - 60000)
        assert rows[("anthropic:personal", "5h")][3].endswith(",16") and rows[("anthropic:personal", "5h")][3].count(",") == 40
        assert rows[("vercel-ai-gateway", "$balance")][3].endswith(",24478")
        assert rows[("anthropic:anthropic", "5h")][3] == "0"
        assert ("anthropic:beta", "5h") not in rows
        assert recorded != seeded

        nc = dict(env, NO_COLOR="1", COLORTERM="truecolor")
        t2 = AtopPty(atop, args, nc, 80, 24)
        assert t2.pump(has_data), t2.scr.text()
        os.kill(t2.proc.pid, signal.SIGTERM)
        attrs = t2.finish()
        assert t2.proc.returncode == -signal.SIGTERM, t2.proc.returncode
        assert t2.scr.raw.endswith(ATOP_ALT_OFF), repr(t2.scr.raw[-40:])
        assert attrs[3] & termios.ECHO, "SIGTERM left the terminal raw"
        assert ";38;" not in t2.scr.raw, "NO_COLOR output carried colour"
        assert "\u25a0\u00b7\u00b7" in t2.scr.snaps[-1] and "\x1b[0;1" in t2.scr.raw and "\x1b[0;2" in t2.scr.raw
        with open(hist) as f:
            assert f.read() == recorded, "re-reading the same daemon reading must not add samples"
        assert st["quota"] == 4, st

        evil = atop_fake_quota()
        evil["accounts"][2]["windows"][1]["label"] = "EVIL\u001b]52;c;aGk=\u0007\u001b[2J\u2705\u064b@@OVERLONG@@\u4e2dX"
        evil["accounts"][2]["name"] = "anthr\u0301opic"
        raw = (json.dumps(evil, ensure_ascii=False) + "\n").encode().replace(b"@@OVERLONG@@", b"\xc1\x9b[2J\xe0\x80\x9b")
        esock = os.path.join(tmp_dir, "atop-evil.sock")
        esrv, _ = start_fake_quota_daemon(esock, raw)
        try:
            t3 = AtopPty(atop, ["--socket", esock, "--now-ms", str(ATOP_NOW)], env, 80, 24)
            assert t3.pump(lambda s: "EVIL" in s.text() and "fetching" not in s.text()), t3.scr.text()
            screen = t3.scr.text()
            os.write(t3.master, b"q")
            t3.finish()
            body = t3.scr.raw.replace("\x1b[0m\x1b[H\x1b[2J", "")
            assert "\x1b]" not in body and "\x07" not in body and "\x1b[2J" not in body, "provider text reached the terminal as escapes"
            row = next(l for l in screen.splitlines() if "EVIL" in l)
            assert "\u2705" not in screen and "\u4e2d" not in screen and "\u0301" not in screen, row
            for l in screen.splitlines():
                assert len(l) <= 80, l
                if l.startswith("\u2502"):
                    assert len(l) == 80 and l[79] == "\u2502", f"box border shifted: {l!r}"
        finally:
            esrv.close()

        hold_sock = os.path.join(tmp_dir, "atop-holds.sock")
        holds = [
            {"id": "antigravity-acp:work", "model": "gemini-4-neon", "until": ATOP_NOW + 5400000, "reason": "limit"},
            {"id": "anthropic:personal", "model": "", "until": ATOP_NOW + 1800000, "reason": "disabled"},
            {"id": "antigravity-acp:work", "model": "expired-hold", "until": ATOP_NOW, "reason": "limit"},
        ]
        hsrv, _ = start_fake_quota_daemon(hold_sock, payload, holds)
        try:
            hargs = ["--socket", hold_sock, "--now-ms", str(ATOP_NOW)]
            table = run_cmd(atop, hargs, env=env).stdout
            assert any(l.split() == ["gemini-4-neon", "1h30m", "cooldown"] for l in table.splitlines()), table
            assert any(l.split() == ["all", "models", "30m", "disabled"] for l in table.splitlines()), table
            assert "expired-hold" not in table, table
            assert json.loads(run_cmd(atop, [*hargs, "--json"], env=env).stdout)["holds"] == holds
            with_holds = AtopPty(atop, hargs, env, 140, 40)
            assert with_holds.pump(lambda s: "gemini-4-neon · cooldown 1h30m" in s.text()), with_holds.scr.text()
            assert "all models · disabled 30m" in with_holds.scr.text() and "expired-hold" not in with_holds.scr.text()
            os.write(with_holds.master, b"q")
            with_holds.finish()
        finally:
            hsrv.close()
        print("PASS atop tty: 80x24 + 200x50 snapshots, SIGWINCH, keys, history, NO_COLOR, terminal restore, hostile text")
    finally:
        srv.close()


def test_oauth_disallowed_403(bin_path, tmp_dir):
    crest_path = os.path.join(os.path.dirname(bin_path), "crest-auth")
    sdir = os.path.join(tmp_dir, "oauth_disallowed_403")
    os.makedirs(sdir, mode=0o700, exist_ok=True)
    future = int(time.time() * 1000) + 3_600_000
    with open(os.path.join(sdir, "logins"), "w") as f:
        f.write(f"acct1\tacc-1\tref-1\t{future}\t0\t\n")
        f.write(f"acct2\tacc-2\tref-2\t{future}\t0\t\n")
    env = {"AUTH_ROUTER_STATE_DIR": sdir}
    run_cmd(bin_path, ["--direct", "order", "acct1", "acct2"], env=env)

    unrelated_403 = json.dumps({
        "type": "error",
        "error": {
            "type": "permission_error",
            "message": "You do not have access to this resource.",
            "details": {"error_code": "permission_denied"},
        },
    })
    org_disallowed_403 = json.dumps({
        "type": "error",
        "error": {
            "type": "permission_error",
            "message": "OAuth authentication is currently not allowed for this organization.",
            "details": {"error_code": "oauth_not_allowed_for_organization"},
        },
        "request_id": "req_test",
    })

    for args in (
        ["--direct", "json", "cool", "acct1", "claude-opus-5-5", "403"],
        ["--direct", "json", "cool", "acct1", "claude-opus-5-5", "403", "--body", unrelated_403],
        ["--direct", "json", "cool", "acct1", "claude-opus-5-5", "403", "--body", "not-json"],
        ["--direct", "json", "cool", "acct1", "claude-opus-5-5", "401", "--body", org_disallowed_403],
    ):
        res = json.loads(run_cmd(crest_path, args, env=env).stdout)
        assert res["ok"] is True and res["limited"] is False and res["retry"] is False, (args, res)
        tok = json.loads(run_cmd(crest_path, ["--direct", "json", "token", "anthropic", "claude-opus-5-5"], env=env).stdout)
        assert tok["login"] == "acct1", (args, tok)

    res = json.loads(
        run_cmd(
            crest_path,
            ["--direct", "json", "cool", "acct1", "claude-opus-5-5", "403", "x-should-retry=false", "--body", org_disallowed_403],
            env=env,
        ).stdout
    )
    assert res["ok"] is True and res["limited"] is False and res["retry"] is True, res
    assert res["cooldown_ms"] == 3_600_000, res

    for model_args in (["claude-opus-5-5"], ["claude-sonnet-5-5"], []):
        tok = json.loads(run_cmd(crest_path, ["--direct", "json", "token", "anthropic"] + model_args, env=env).stdout)
        assert tok["login"] == "acct2", (model_args, tok)

    st = json.loads(run_cmd(bin_path, ["--direct", "status", "--json"], env=env).stdout)
    holds = [h for h in st.get("holds", []) if h["id"] == "anthropic:acct1"]
    assert len(holds) == 1 and holds[0]["model"] == "", holds
    print("PASS oauth_not_allowed_for_organization 403 credential-wide skip vs unrelated 403 passthrough")


def test_acp_order(bin_path, tmp_dir):
    sdir = os.path.join(tmp_dir, "acp_order_state")
    root = os.path.join(tmp_dir, "acp_order_root")
    os.makedirs(sdir, mode=0o700, exist_ok=True)
    with open(os.path.join(sdir, "auth.json"), "w") as f:
        json.dump({n: {"type": "acp", "provider": "antigravity-acp"} for n in ("agy1", "agy2", "agy3")}, f)
    with open(os.path.join(sdir, "order"), "w") as f:
        f.write("agy1\nagy2\nagy3\n")
    for n in ("agy1", "agy2", "agy3"):
        acp_seed(root, n)
    env = {"AUTH_ROUTER_STATE_DIR": sdir, "AUTH_ROUTER_ACP_DIR": root}
    order = "antigravity-acp:agy2,antigravity-acp:agy1"

    def tok(only=order, now=None):
        args = ["--direct", "token", "antigravity-acp", "gemini-4-neon", "--json", "--only", only] + (["--now-ms", str(now)] if now else [])
        return json.loads(run_cmd(bin_path, args, env=env, check=False).stdout)

    def cool(name, dur, *extra):
        return json.loads(run_cmd(bin_path, ["--direct", "cool", name, *extra[:1], dur, *extra[1:]], env=env).stdout)

    first = tok()
    assert first["login"] == "agy2" and first["is_fallback"] is False, first
    assert tok("antigravity-acp:agy2,antigravity-acp:agy3")["login"] == "agy2"
    cool("agy2", "60s", "gemini-4-neon", "--status", "429")
    moved = tok()
    assert moved["login"] == "agy1" and moved["acp_dir"] == os.path.join(root, "agy1") and moved["is_fallback"] is True, moved
    later = int(time.time() * 1000) + 120000
    back = tok(now=later)
    assert back["login"] == "agy2", back
    cool("agy1", "30s", "gemini-4-neon", "--status", "429")
    both = tok()
    assert both["login_id"] == "" and both["http_status"] == 429 and 0 < both["retry_ms"] <= 30000 and "reason" not in both, both
    with open(os.path.join(sdir, "limits"), "w") as f:
        f.write("")
    off = cool("agy2", "24h", "", "--reason", "disabled")
    assert off["disabled"] is True and off["id"] == "antigravity-acp:agy2", off
    held = tok()
    assert held["login_id"] == "" and held["http_status"] == 429 and held["reason"] == "disabled" and held["held_id"] == "antigravity-acp:agy2", held
    assert 86000000 < held["retry_ms"] <= 86400000, held
    other = tok("antigravity-acp:agy1")
    assert other["login_id"] == "" and other["reason"] == "disabled" and other["held_id"] == "antigravity-acp:agy2", other
    status = json.loads(run_cmd(bin_path, ["--direct", "json", "status"], env=env).stdout)
    assert [h["reason"] for h in status["holds"] if h["id"] == "antigravity-acp:agy2"] == ["disabled"], status["holds"]
    plain = cool("agy2", "10m", "gemini-4-neon", "--status", "429")
    assert plain["limited"] is True, plain
    assert tok()["reason"] == "disabled"
    with open(os.path.join(sdir, "limits"), "w") as f:
        f.write("")
    cool("agy2", "60s", "gemini-4-neon", "--status", "429")
    cool("agy1", "24h", "", "--reason", "disabled")
    last = tok()
    assert last["reason"] == "disabled" and last["held_id"] == "antigravity-acp:agy1", last
    with open(os.path.join(sdir, "limits"), "w") as f:
        f.write("")
    acp_seed(root, "agy2", signed=False, token=False)
    unsigned = run_cmd(bin_path, ["--direct", "token", "antigravity-acp", "gemini-4-neon", "--json", "--only", order], env=env, check=False)
    assert unsigned.returncode == 1 and "no signed-in antigravity-acp account" in unsigned.stderr and "agy1" not in unsigned.stdout, unsigned
    acp_seed(root, "agy2")
    bad = run_cmd(bin_path, ["--direct", "route", "antigravity-acp:gemini-4-neon", "anthropic:claude-opus-5-5", "--only", order, "--json"], env=env, check=False)
    assert bad.returncode != 0 and "ordered only list is for token" in (bad.stdout + bad.stderr), bad
    sock = os.path.join(tmp_dir, "acp_order.sock")
    proc = subprocess.Popen(
        [bin_path, "daemon", "--socket", sock, "--state-dir", sdir, "--no-bg-refresh"],
        env=dict(env, PATH=os.environ.get("PATH", "/usr/bin:/bin")), stdout=subprocess.PIPE, stderr=subprocess.PIPE,
    )
    try:
        wait_for_daemon(bin_path, sock, env)
        ipc = lambda o: unix_rpc_raw(sock, json.dumps(dict(o, v=1)))
        ask = {"op": "token", "provider": "antigravity-acp", "model": "gemini-4-neon", "only": order}
        assert ipc(ask)["login"] == "agy2"
        assert ipc({"op": "cool", "id": "antigravity-acp:agy2", "model": "gemini-4-neon", "duration": "90s", "status": 429})["limited"] is True
        assert ipc(ask)["login"] == "agy1"
        assert ipc({"op": "cool", "id": "antigravity-acp:agy2", "model": "", "duration": "24h", "reason": "disabled"})["disabled"] is True
        h = ipc(ask)
        assert h["login_id"] == "" and h["reason"] == "disabled" and h["held_id"] == "antigravity-acp:agy2", h
        nodur = ipc({"op": "cool", "id": "antigravity-acp:agy1", "model": "", "reason": "disabled"})
        assert nodur["ok"] is False, nodur
        odd = ipc({"op": "cool", "id": "antigravity-acp:agy1", "model": "", "duration": "1h", "reason": "banned"})
        assert odd["ok"] is False, odd
    finally:
        proc.send_signal(signal.SIGTERM)
        proc.wait(timeout=10)
    print("PASS antigravity-acp ordered --only: agy2 then agy1 on a usage-limit cooldown only, back to agy2 when it clears, both limited held, a disabled account stops the walk")




def test_stencil_oauth_quota_and_restricted(bin_path, tmp_dir):
    import base64
    import hashlib
    import urllib.parse
    import urllib.request

    state = {
        "lock": threading.Lock(),
        "token_posts": [],
        "usage_hits": [],
        "userinfo_hits": [],
        "reject_scope_once": True,
        "omit_refresh_on_refresh": True,
        "usage_mode": "ok",
        "counter": 0,
    }

    class Handler(http.server.BaseHTTPRequestHandler):
        def log_message(self, fmt, *args):
            pass

        def reply(self, code, payload, extra=None):
            body = json.dumps(payload).encode()
            self.send_response(code)
            self.send_header("Content-Type", "application/json")
            self.send_header("Content-Length", str(len(body)))
            for k, v in (extra or {}).items():
                self.send_header(k, v)
            self.end_headers()
            self.wfile.write(body)

        def do_GET(self):
            auth = self.headers.get("Authorization", "")
            if self.path == "/oauth/userinfo":
                with state["lock"]:
                    state["userinfo_hits"].append(auth)
                return self.reply(200, {"email": "dev@stencil.test", "sub": "acct-stencil-42"})
            if self.path == "/v1/usage":
                with state["lock"]:
                    state["usage_hits"].append({
                        "auth": auth,
                        "client": self.headers.get("X-Stencil-Client", ""),
                        "ua": self.headers.get("User-Agent", ""),
                    })
                    mode = state["usage_mode"]
                if mode == "429":
                    return self.reply(429, {"error": "rate_limited"}, {"Retry-After": "120"})
                if mode == "401":
                    return self.reply(401, {"error": "unauthorized"})
                now_s = int(time.time())
                if auth == "Bearer sk-omp-testkey":
                    return self.reply(200, {
                        "workspaceId": "ws-key",
                        "plan": {"status": "active", "tier": "team", "exempt": True},
                        "windows": {
                            "rolling5h": {"usedFraction": 0.12, "resetsAt": now_s + 3600, "state": "ok"},
                            "weekly7d": {"usedFraction": 1.0, "resetsAt": now_s + 86400, "state": "exhausted"},
                        },
                        "resets": {"available": 2, "redeemable": 1},
                        "generatedAt": int(time.time() * 1000),
                        "pollAfter": 15,
                    })
                return self.reply(200, {
                    "workspaceId": "ws-oauth",
                    "plan": {"status": "active", "tier": "pro", "name": "Pro"},
                    "windows": {
                        "rolling5h": {"usedFraction": 0.42, "resetsAt": now_s + 7200, "state": "ok"},
                        "weekly7d": {"usedFraction": 0.15, "resetsAt": now_s + 172800, "state": "ok"},
                    },
                    "resets": {"available": 1, "redeemable": 1},
                    "generatedAt": int(time.time() * 1000),
                    "pollAfter": 15,
                })
            return self.reply(404, {"error": "not_found"})

        def do_POST(self):
            if self.path != "/oauth/token":
                return self.reply(404, {"error": "not_found"})
            n = int(self.headers.get("Content-Length", "0"))
            raw = self.rfile.read(n).decode()
            form = urllib.parse.parse_qs(raw, keep_blank_values=True)
            flat = {k: v[0] for k, v in form.items()}
            with state["lock"]:
                state["token_posts"].append({
                    "ct": self.headers.get("Content-Type", ""),
                    "form": flat,
                })
                gt = flat.get("grant_type")
                if gt == "authorization_code":
                    state["counter"] += 1
                    idx = state["counter"]
                    return self.reply(200, {
                        "access_token": f"st-access-{idx}",
                        "refresh_token": f"st-refresh-{idx}",
                        "expires_in": 3600,
                    })
                if gt == "refresh_token":
                    if "scope" in flat and state["reject_scope_once"]:
                        state["reject_scope_once"] = False
                        return self.reply(400, {"error": "invalid_scope"})
                    state["counter"] += 1
                    idx = state["counter"]
                    out = {
                        "access_token": f"st-access-{idx}",
                        "expires_in": 3600,
                    }
                    if not state["omit_refresh_on_refresh"]:
                        out["refresh_token"] = f"st-refresh-{idx}"
                    return self.reply(200, out)
            return self.reply(400, {"error": "unsupported_grant_type"})

    srv = http.server.ThreadingHTTPServer(("127.0.0.1", 0), Handler)
    port = srv.server_address[1]
    t = threading.Thread(target=srv.serve_forever, daemon=True)
    t.start()
    base = f"http://127.0.0.1:{port}"
    sdir = os.path.join(tmp_dir, "stencil_state")
    os.makedirs(sdir, exist_ok=True)
    env = {
        "AUTH_ROUTER_STATE_DIR": sdir,
        "STENCIL_AUTH_URL": base + "/",
        "STENCIL_CLOUD_URL": base + "/",
        "STENCIL_CLIENT_ID": "omp",
        "AUTH_ROUTER_QUOTA_MIN_MS": "0",
    }

    def run_login(extra_args, extra_env=None, bad_state=False):
        lenv = {"PATH": os.environ.get("PATH", "/usr/bin:/bin")}
        lenv.update(env)
        if extra_env:
            lenv.update(extra_env)
        proc = subprocess.Popen(
            [bin_path, "login"] + extra_args,
            env=lenv,
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )
        auth_url = proc.stdout.readline().strip()
        parsed = urllib.parse.urlparse(auth_url)
        qs = urllib.parse.parse_qs(parsed.query)
        assert parsed.path == "/oauth/authorize", auth_url
        assert qs.get("client_id") == ["omp"], qs
        assert qs.get("response_type") == ["code"], qs
        assert qs.get("scope") == ["openid profile email offline_access"], qs
        assert qs.get("code_challenge_method") == ["S256"], qs
        st_val = qs["state"][0]
        assert len(st_val) == 32 and all(c in "0123456789abcdef" for c in st_val), st_val
        redir = qs["redirect_uri"][0]
        cb_state = "deadbeef" if bad_state else st_val
        cb_url = f"{redir}?code=code-123&state={cb_state}"
        try:
            with urllib.request.urlopen(cb_url, timeout=5) as r:
                assert r.status == 200
        except Exception:
            proc.kill()
            raise
        out, err = proc.communicate(timeout=10)
        return proc.returncode, auth_url, qs, redir, out, err

    try:
        rc, _, qs, redir, _, err = run_login(
            ["stencil"],
            extra_env={"STENCIL_REDIRECT_URI": "http://127.0.0.1:0/callback"},
            bad_state=True,
        )
        assert rc != 0 and "state mismatch" in err.lower(), (rc, err)
        assert len(state["token_posts"]) == 0

        rc, _, qs, redir, out, err = run_login(
            ["stencil"],
            extra_env={"STENCIL_REDIRECT_URI": "http://127.0.0.1:0/callback"},
        )
        assert rc == 0, (out, err)
        assert "stencil	oauth	ready	provider stencil" in out, out
        assert len(state["token_posts"]) == 1
        post = state["token_posts"][0]
        assert "application/x-www-form-urlencoded" in post["ct"], post
        verifier = post["form"]["code_verifier"]
        expected_challenge = base64.urlsafe_b64encode(hashlib.sha256(verifier.encode()).digest()).rstrip(b"=").decode()
        assert qs["code_challenge"][0] == expected_challenge, (qs, verifier)
        assert post["form"]["redirect_uri"] == redir, (post, redir)
        assert post["form"]["code"] == "code-123", post
        assert post["form"]["client_id"] == "omp", post
        assert state["userinfo_hits"] == ["Bearer st-access-1"], state["userinfo_hits"]

        auth_path = os.path.join(sdir, "auth.json")
        stored = json.loads(open(auth_path).read())
        assert stored["stencil"]["provider"] == "stencil"
        assert stored["stencil"]["type"] == "oauth"
        assert stored["stencil"]["access"] == "st-access-1"
        assert stored["stencil"]["refresh"] == "st-refresh-1"
        assert stored["stencil"]["extra"]["email"] == "dev@stencil.test"
        assert stored["stencil"]["extra"]["account_id"] == "acct-stencil-42"

        blocker = None
        try:
            blocker = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
            blocker.bind(("127.0.0.1", 54547))
            blocker.listen(1)
            rc, _, _, redir2, out, err = run_login(["stencil", "work"])
            assert rc == 0, (out, err)
            p2 = urllib.parse.urlparse(redir2)
            assert p2.hostname == "127.0.0.1" and p2.port != 54547 and p2.path == "/callback", redir2
        finally:
            if blocker:
                blocker.close()

        stored = json.loads(open(auth_path).read())
        assert stored["work"]["provider"] == "stencil"
        assert stored["work"]["access"] == "st-access-2"
        stored["stencil"]["expires"] = int(time.time() * 1000) + 120000
        open(auth_path, "w").write(json.dumps(stored))

        sock = os.path.join(tmp_dir, "stencil.sock")
        rsock = os.path.join(tmp_dir, "stencil-r.sock")
        crest = os.path.join(tmp_dir, "crest-auth-stencil")
        if os.path.exists(crest):
            os.unlink(crest)
        os.symlink(bin_path, crest)
        dp = subprocess.Popen(
            [bin_path, "daemon", "--socket", sock, "--restricted-socket", rsock, "--state-dir", sdir, "--no-bg-refresh"],
            env={**{"PATH": os.environ.get("PATH", "/usr/bin:/bin")}, **env},
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )
        try:
            for _ in range(50):
                if os.path.exists(sock) and os.path.exists(rsock):
                    break
                time.sleep(0.05)

            r_list = json.loads(run_cmd(crest, ["--socket", rsock, "json", "list"], env=env).stdout)
            assert r_list["ok"] is True
            assert "st-refresh-" not in json.dumps(r_list)
            st_creds = [c for c in r_list["credentials"] if c["provider"] == "stencil"]
            assert {c["id"] for c in st_creds} == {"stencil", "stencil:work"}, st_creds

            r_tok = json.loads(run_cmd(crest, ["--socket", rsock, "json", "token", "stencil"], env=env).stdout)
            assert r_tok["ok"] is True, r_tok
            assert r_tok["provider"] == "stencil"
            assert r_tok["access"] == "st-access-3", r_tok
            assert r_tok["email"] == "dev@stencil.test", r_tok
            assert "refresh" not in json.dumps(r_tok).lower(), r_tok

            refresh_posts = [x["form"] for x in state["token_posts"] if x["form"].get("grant_type") == "refresh_token"]
            assert len(refresh_posts) == 2, refresh_posts
            assert refresh_posts[0].get("scope") == "openid profile email offline_access", refresh_posts[0]
            assert "scope" not in refresh_posts[1], refresh_posts[1]
            stored = json.loads(open(auth_path).read())
            assert stored["stencil"]["refresh"] == "st-refresh-1", stored["stencil"]

            state["omit_refresh_on_refresh"] = False
            stored["stencil"]["expires"] = int(time.time() * 1000) - 1000
            open(auth_path, "w").write(json.dumps(stored))
            r_tok2 = json.loads(run_cmd(crest, ["--socket", rsock, "json", "token", "stencil"], env=env).stdout)
            assert r_tok2["ok"] is True and r_tok2["access"] == "st-access-4", r_tok2
            stored = json.loads(open(auth_path).read())
            assert stored["stencil"]["refresh"] == "st-refresh-4", stored["stencil"]

            run_cmd(bin_path, ["--socket", sock, "add", "stencil", "keyacc", "sk-omp-testkey"], env=env)
            r_key = json.loads(run_cmd(bin_path, ["--socket", rsock, "token", "stencil", "--only", "stencil:keyacc", "--json"], env=env).stdout)
            assert r_key["ok"] is True and r_key["key"] == "sk-omp-testkey", r_key

            r_route = unix_rpc_raw(rsock, json.dumps({"v": 1, "op": "route", "routes": [{"provider": "stencil", "model": "whiskers-latest"}]}))
            assert r_route["ok"] is True and r_route["provider"] == "stencil", r_route
            assert "refresh" not in json.dumps(r_route).lower(), r_route

            r_deny_exp = unix_rpc_raw(rsock, json.dumps({"v": 1, "op": "export"}))
            assert r_deny_exp["ok"] is False and "restricted" in r_deny_exp["error"], r_deny_exp
            r_deny_q = unix_rpc_raw(rsock, json.dumps({"v": 1, "op": "quota"}))
            assert r_deny_q["ok"] is False and "restricted" in r_deny_q["error"], r_deny_q

            q_raw = run_cmd(bin_path, ["--socket", sock, "quota", "--json"], env=env).stdout
            for secret in ("st-access-4", "st-refresh-4", "sk-omp-testkey"):
                assert secret not in q_raw, f"quota leaked {secret}"
            q = json.loads(q_raw)
            rows = {a["id"]: a for a in q["accounts"]}
            so = rows["stencil"]
            assert so["status"] == "ok" and so["plan"] == "Pro", so
            sw = {w["label"]: w for w in so["windows"]}
            assert sw["5h"]["used"] == 42 and sw["7d"]["used"] == 15, sw
            assert sw["5h"]["resets_ms"] > 1000000000000 and sw["7d"]["resets_ms"] > 1000000000000, sw
            assert "1 reset available" in so["note"], so
            sk = rows["stencil:keyacc"]
            assert sk["status"] == "ok" and sk["plan"] == "team", sk
            assert "unmetered" in sk["note"] and "2 resets available" in sk["note"] and "limit reached" in sk["note"], sk
            skw = {w["label"]: w for w in sk["windows"]}
            assert skw["5h"]["used"] == 12 and skw["7d"]["used"] == 100, skw
            assert any(h["client"].startswith("omp/") and h["auth"] == "Bearer st-access-4" for h in state["usage_hits"]), state["usage_hits"]
            assert any(h["auth"] == "Bearer sk-omp-testkey" for h in state["usage_hits"]), state["usage_hits"]

            table = run_cmd(bin_path, ["--socket", sock, "quota"], env=env).stdout
            assert "stencil" in table and "42%" in table and "15%" in table, table

            state["usage_mode"] = "429"
            q429 = json.loads(run_cmd(bin_path, ["--socket", sock, "quota", "--json"], env=env).stdout)
            r429 = {a["id"]: a for a in q429["accounts"]}["stencil"]
            assert r429["status"] == "error" and r429["retry_after_s"] == 120, r429

            state["usage_mode"] = "401"
            q401 = json.loads(run_cmd(bin_path, ["--direct", "quota", "--json"], env=env).stdout)
            r401 = {a["id"]: a for a in q401["accounts"]}["stencil"]
            assert r401["status"] == "error" and "401" in r401["error"], r401
        finally:
            dp.terminate()
            try:
                dp.wait(timeout=5)
            except subprocess.TimeoutExpired:
                dp.kill()
                dp.wait(timeout=5)
    finally:
        srv.shutdown()
        srv.server_close()

    print("PASS stencil oauth login + PKCE/state + port fallback + refresh/invalid_scope/rotation + quota + restricted sealing")


def test_acp_signed_out_stops_google(bin_path, tmp_dir):
    creds = {n: {"provider": "antigravity-acp", "type": "acp"} for n in ("agy3", "agy1", "agy2")}
    creds["ag1"] = {"provider": "google-antigravity", "type": "oauth", "access": "old-ag1", "refresh": "ref-ag1", "expires": FAR}
    creds["k"] = {"provider": "anthropic", "type": "api_key", "key": "sk-claude"}
    victim = "antigravity-acp:agy3"
    for daemon in (True, False):
        for state in ("signed_out", "no_files", "bad_marker", "unrecorded_token"):
            r = FakeRouter(bin_path, tmp_dir, f"signed_out_{state}", daemon, creds=creds)
            try:
                root = os.path.join(r.root, "acp")
                for n in ("agy1", "agy2"):
                    acp_seed(root, n, email=f"{n}@example.com")

                def break_agy3():
                    if state == "signed_out":
                        acp_seed(root, "agy3", email="agy3@example.com", token=False)
                    elif state == "no_files":
                        shutil.rmtree(os.path.join(root, "agy3"), ignore_errors=True)
                    elif state == "bad_marker":
                        d = acp_seed(root, "agy3", token=False)
                        with open(os.path.join(d, "crest-login.json"), "w") as f:
                            f.write("{")
                    else:
                        acp_seed(root, "agy3", signed=False)

                def stopped():
                    for provider, extra in (("antigravity-acp", ()), ("antigravity-acp", ("--prefer", "agy1")),
                                            ("antigravity-acp", ("--top", "agy1")), ("antigravity-acp", ("--rotate-from", "agy3")),
                                            ("antigravity-acp", ("--only", "antigravity-acp:agy1")),
                                            ("antigravity-acp", ("--only", f"{victim},antigravity-acp:agy1")),
                                            ("antigravity-acp", ("--only", f"antigravity-acp:agy1,{victim}")),
                                            ("google-antigravity", ())):
                        got = r.ask(provider, *extra)
                        assert got["ok"] is False and f"{victim}: needs sign-in" in got["error"], (state, provider, extra, got)
                        assert "acp_dir" not in json.dumps(got) and "old-" not in json.dumps(got), got
                    raw = json.loads(r.cli("json", "token", "antigravity-acp", "gemini", check=False).stdout)
                    assert raw["reason"] == "sign_in" and raw["held_id"] == victim, raw
                    got = json.loads(r.cli("route", "antigravity-acp:gemini", "anthropic:claude", "--json").stdout)
                    assert got["login_id"] == "k" and got["key"] == "sk-claude", got
                    health = r.health()
                    assert health["agy3"] == "needs sign-in (all Google accounts are stopped)", (state, health)
                    for n in ("agy1", "agy2", "ag1"):
                        assert health[n] == f"stopped: {victim} needs sign-in", (state, health)
                    assert health["k"] == "ready", health
                    p = r.cli("enable", "google", check=False)
                    assert p.returncode != 0, p
                    for part in (victim, "auth-router login antigravity-acp agy3", "auth-router remove agy3"):
                        assert part in p.stderr, p.stderr

                break_agy3()
                stopped()
                acp_seed(root, "agy3", email="agy3@example.com")
                assert r.ask("antigravity-acp")["login_id"] == "agy3"
                assert r.ask("google-antigravity")["login_id"] == "ag1"
                break_agy3()
                stopped()
                r.cli("remove", "agy3")
                assert r.ask("antigravity-acp")["login_id"] == "agy1"
                assert r.ask("google-antigravity")["login_id"] == "ag1"
                assert set(r.health().values()) == {"ready"}, r.health()
            finally:
                r.close()
    print("PASS a signed-out antigravity-acp account stops every Google login until it is signed in again or removed")


class Listener(socket.socket):
    def close(self):
        if self.fileno() >= 0:
            self.shutdown(socket.SHUT_RDWR)
        super().close()


def start_refusing_token_server():
    state = {"plan": {}, "kept": set(), "hits": [], "gates": {}, "arrived": threading.Event(), "gate": threading.Event()}
    state["gate"].set()

    class Handler(http.server.BaseHTTPRequestHandler):
        def log_message(self, fmt, *args):
            pass

        def do_POST(self):
            body = self.rfile.read(int(self.headers.get("Content-Length", "0"))).decode()
            if body.startswith("{"):
                sent = json.loads(body)
                ref = sent.get("refresh_token") or sent["code"]
            else:
                ref = dict(p.split("=", 1) for p in body.split("&"))["refresh_token"]
            state["hits"].append(ref)
            state["arrived"].set()
            state["gates"].get(ref, state["gate"]).wait(10)
            status = state["plan"].get(ref, 200)
            reply = {
                200: {"access_token": f"new-{ref}", "refresh_token": ref if ref in state["kept"] else f"next-{ref}", "expires_in": 3600},
                400: {"error": "invalid_grant", "error_description": "Refresh token not found or invalid"},
                500: {"error": "server_error"},
            }[status]
            data = json.dumps(reply).encode()
            self.send_response(status)
            self.send_header("Content-Length", str(len(data)))
            self.end_headers()
            self.wfile.write(data)

    srv = http.server.ThreadingHTTPServer(("127.0.0.1", 0), Handler)
    threading.Thread(target=srv.serve_forever, daemon=True).start()
    return srv, state


class FakeRouter:
    def __init__(self, bin_path, tmp_dir, name, daemon, logins=(), creds=None, bg=False):
        self.bin = bin_path
        self.root = os.path.join(tmp_dir, f"{name}_{'daemon' if daemon else 'direct'}")
        self.state = os.path.join(self.root, "state")
        os.makedirs(self.state, mode=0o700)
        self.server, self.token = start_refusing_token_server()
        url = f"http://127.0.0.1:{self.server.server_port}/token"
        self.env = {
            "PATH": os.environ.get("PATH", "/usr/bin:/bin"),
            "HOME": self.root,
            "AUTH_ROUTER_STATE_DIR": self.state,
            "AUTH_ROUTER_ACP_DIR": os.path.join(self.root, "acp"),
            "CREST_AUTH_TOKEN_URL": url,
            "CODEX_OAUTH_TOKEN_URL": url,
            "GOOGLE_OAUTH_TOKEN_URL": url,
            "AUTH_ROUTER_BG_CHECK_MS": "50",
        }
        for login, expires in logins:
            self.write_login(login, f"ref-{login}", expires)
        if creds:
            with open(os.path.join(self.state, "auth.json"), "w") as f:
                json.dump(creds, f)
        self.proc = None
        self.sock = os.path.join(self.root, "s.sock")
        if daemon:
            args = [bin_path, "daemon", "--socket", self.sock] + ([] if bg else ["--no-bg-refresh"])
            self.proc = subprocess.Popen(args, env=self.env, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
            wait_for_daemon(bin_path, self.sock, self.env)

    def write_login(self, login, refresh, expires):
        path = os.path.join(self.state, "logins")
        rows = {}
        if os.path.exists(path):
            with open(path) as f:
                rows = {r.split("\t")[0]: r for r in f.read().splitlines() if r}
        rows[login] = f"{login}\told-{login}\t{refresh}\t{expires}\t0\t"
        with open(path, "w") as f:
            f.write("\n".join(rows.values()) + "\n")

    def args(self, args):
        return (["--socket", self.sock] if self.proc else ["--direct"]) + args

    def cli(self, *args, check=True):
        return run_cmd(self.bin, self.args(list(args)), env=self.env, check=check)

    def forget(self, cred_id):
        got = unix_rpc_raw(self.sock, json.dumps({"v": 1, "op": "forget", "id": cred_id}))
        assert got["ok"], got

    def ask(self, provider, *args):
        p = self.cli("token", provider, "--json", *args, check=False)
        if p.stdout.strip():
            return json.loads(p.stdout)
        return {"ok": False, "error": p.stderr}

    def start_ask(self, provider, *args):
        return subprocess.Popen(
            [self.bin] + self.args(["token", provider, "--json", *args]),
            env=self.env, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
        )

    def finish_ask(self, p):
        out, err = p.communicate(timeout=10)
        return json.loads(out) if out.strip() else {"ok": False, "error": err}

    def health(self):
        rows = [r.split("\t") for r in self.cli("status").stdout.splitlines()]
        return {r[0]: r[3] for r in rows if r[0] != "hold"}

    def close(self):
        if self.proc:
            self.proc.terminate()
            self.proc.wait(timeout=10)
        self.server.shutdown()
        self.server.server_close()


FAR = 9999999999999


def test_disabled_during_renewal_not_handed_out(bin_path, tmp_dir):
    for daemon in (True, False):
        for spare in (False, True):
            logins = [("a", 1000)] + ([("b", FAR)] if spare else [])
            r = FakeRouter(bin_path, tmp_dir, f"disabled_inflight_{spare}", daemon, logins=logins)
            try:
                r.token["gate"].clear()
                waiters = [r.start_ask("anthropic") for _ in range(2 if daemon else 1)]
                assert r.token["arrived"].wait(5)
                time.sleep(0.2)
                r.cli("cool", "anthropic:a", "1h", "--reason", "disabled")
                r.token["gate"].set()
                for w in waiters:
                    got = r.finish_ask(w)
                    assert "new-ref-a" not in json.dumps(got) and "old-a" not in json.dumps(got), got
                    if spare:
                        assert (got["login_id"], got["access"]) == ("b", "old-b"), got
                    else:
                        assert got["http_status"] == 429 and got["login_id"] == "", got
                assert r.token["hits"] == ["ref-a"], r.token["hits"]
            finally:
                r.token["gate"].set()
                r.close()
    print("PASS login disabled while its renewal is in flight is not handed to the waiting caller")


def test_only_bare_id_never_another(bin_path, tmp_dir):
    creds = {
        "deepseek": {"provider": "deepseek", "type": "api_key", "key": "sk-main"},
        "other": {"provider": "deepseek", "type": "api_key", "key": "sk-other"},
        "x1": {"provider": "xai", "type": "api_key", "key": "sk-x1"},
    }
    for daemon in (True, False):
        r = FakeRouter(bin_path, tmp_dir, "only_bare", daemon, creds=creds)
        try:
            got = r.ask("deepseek", "--only", "deepseek", "--prefer", "other")
            assert (got["login_id"], got["key"]) == ("deepseek", "sk-main"), got
            got = r.ask("xai", "--only", "xai")
            assert got["ok"] is False and "--only" in got["error"] and "sk-x1" not in json.dumps(got), got
            r.cli("cool", "deepseek", "10m")
            got = r.ask("deepseek", "--only", "deepseek")
            assert got["http_status"] == 429 and got["login_id"] == "" and "sk-other" not in json.dumps(got), got
            assert r.ask("deepseek")["key"] == "sk-other"
        finally:
            r.close()
    print("PASS --only with a bare id gives that login or none")


def test_invalid_grant_sets_login_aside(bin_path, tmp_dir):
    codex = {
        n: {"provider": "openai-codex", "type": "oauth", "access": f"old-{n}", "refresh": f"ref-{n}", "expires": e}
        for n, e in (("c1", 1000), ("c2", FAR))
    }
    for daemon in (True, False):
        r = FakeRouter(bin_path, tmp_dir, "set_aside", daemon, logins=[("dead", 1000), ("alive", FAR)], creds=codex)
        try:
            r.token["plan"] = {"ref-dead": 400, "ref-c1": 400}
            r.token["gate"].clear()
            waiters = [r.start_ask("anthropic") for _ in range(2 if daemon else 1)]
            assert r.token["arrived"].wait(5)
            time.sleep(0.2)
            r.token["gate"].set()
            for w in waiters:
                got = r.finish_ask(w)
                assert (got.get("login_id"), got.get("access")) == ("alive", "old-alive"), got
            got = r.ask("openai-codex")
            assert (got.get("login_id"), got.get("access")) == ("c2", "old-c2"), got
            assert r.ask("anthropic")["login_id"] == "alive"
            assert r.ask("openai-codex")["login_id"] == "c2"
            assert r.token["hits"] == ["ref-dead", "ref-c1"], r.token["hits"]
            health = r.health()
            assert health["dead"] == health["c1"] == "needs sign-in", health
            assert health["alive"] == health["c2"] == "ready", health
            got = r.ask("anthropic", "--only", "anthropic:dead")
            assert got["http_status"] == 404 and got["login_id"] == "", got
            got = r.ask("anthropic", "--only", "anthropic:dead,anthropic:alive")
            assert got["login_id"] == "alive" and got["is_fallback"], got

            r.write_login("dead", "ref-again", 1000)
            assert r.health()["dead"] == "ready"
            got = r.ask("anthropic")
            assert (got.get("login_id"), got.get("access")) == ("dead", "new-ref-again"), (daemon, got, r.token["hits"])

            if daemon:
                r.forget("openai-codex:c1")
                assert r.health()["c1"] == "ready"
                assert r.ask("openai-codex")["login_id"] == "c2"
                assert r.token["hits"][-1] == "ref-c1" and r.health()["c1"] == "needs sign-in"
        finally:
            r.token["gate"].set()
            r.close()

        r = FakeRouter(bin_path, tmp_dir, "set_aside_all", daemon, logins=[("a", 1000), ("b", 1000)])
        try:
            r.token["plan"] = {"ref-a": 500}
            assert not r.ask("anthropic")["ok"]
            assert not r.ask("anthropic")["ok"]
            assert r.token["hits"] == ["ref-a", "ref-a"] and r.health()["a"] == "ready"
            r.token["plan"] = {"ref-a": 400, "ref-b": 400}
            got = r.ask("anthropic")
            assert got["http_status"] == 404 and got["login_id"] == "", got
            assert r.token["hits"][2:] == ["ref-a", "ref-b"], r.token["hits"]
            assert r.health() == {"a": "needs sign-in", "b": "needs sign-in"}, r.health()
        finally:
            r.close()

    r = FakeRouter(bin_path, tmp_dir, "set_aside_bg", True, logins=[("a", FAR)], bg=True)
    try:
        r.token["plan"] = {"ref-a": 400}
        r.write_login("a", "ref-a", 1000)
        deadline = time.time() + 30
        while r.health()["a"] != "needs sign-in":
            assert time.time() < deadline, r.token["hits"]
            time.sleep(0.05)
        assert r.token["hits"] == ["ref-a"], r.token["hits"]
        time.sleep(0.5)
        assert r.token["hits"] == ["ref-a"], r.token["hits"]
    finally:
        r.close()
    print("PASS invalid_grant sets a Claude/Codex login aside, moves on, and status says it needs a sign-in")


def test_google_invalid_grant_stops(bin_path, tmp_dir):
    creds = {
        "g1": {"provider": "google-antigravity", "type": "oauth", "access": "old-g1", "refresh": "ref-g1", "expires": 1000},
        "g2": {"provider": "google-antigravity", "type": "oauth", "access": "old-g2", "refresh": "ref-g2", "expires": FAR},
        "g3": {"provider": "google-gemini-cli", "type": "oauth", "access": "old-g3", "refresh": "ref-g3", "expires": FAR},
        "agy2": {"provider": "antigravity-acp", "type": "acp"},
        "k": {"provider": "anthropic", "type": "api_key", "key": "sk-claude"},
    }
    chain = ["google-antigravity:gemini", "anthropic:claude", "--json"]

    def stopped(r, got):
        text = json.dumps(got)
        assert got["ok"] is False and "invalid_grant" in got["error"], got
        assert not any(t in text for t in ("old-g2", "old-g3", "acp_dir")), got

    for daemon in (True, False):
        r = FakeRouter(bin_path, tmp_dir, "google_refused", daemon, creds=creds)
        try:
            acp_seed(os.path.join(r.root, "acp"), "agy2", email="agy2@example.com")
            assert r.ask("antigravity-acp")["login_id"] == "agy2"
            r.token["plan"] = {"ref-g1": 400}
            r.token["gate"].clear()
            waiters = [r.start_ask("google-antigravity") for _ in range(2 if daemon else 1)]
            assert r.token["arrived"].wait(5)
            time.sleep(0.2)
            r.token["gate"].set()
            for w in waiters:
                stopped(r, r.finish_ask(w))
            for extra in ((), ("--prefer", "g2"), ("--top", "g2"), ("--rotate-from", "g1"),
                          ("--only", "google-antigravity:g2"), ("--only", "google-antigravity:g1,google-antigravity:g2")):
                stopped(r, r.ask("google-antigravity", *extra))
            stopped(r, r.ask("google-gemini-cli"))
            stopped(r, r.ask("antigravity-acp"))
            r.cli("cool", "google-antigravity:g1", "10m")
            stopped(r, r.ask("google-antigravity"))
            if daemon:
                r.forget("google-antigravity:g1")
                stopped(r, r.ask("google-antigravity"))
            r.cli("rotate", "google-antigravity")
            stopped(r, r.ask("google-antigravity"))
            assert json.loads(r.cli("route", *chain).stdout)["key"] == "sk-claude"
            assert r.health()["g1"] == "needs sign-in (all Google accounts are stopped)", r.health()
            assert r.token["hits"] == ["ref-g1"], r.token["hits"]
            r.cli("remove", "g1")
            assert r.ask("google-antigravity")["login_id"] == "g2"
        finally:
            r.token["gate"].set()
            r.close()

        both = {n: dict(creds[n], expires=1000) for n in ("g1", "g2")}
        r = FakeRouter(bin_path, tmp_dir, "google_refused_race", daemon, creds=both)
        try:
            r.token["plan"] = {"ref-g1": 400}
            r.token["gates"] = {"ref-g1": threading.Event(), "ref-g2": threading.Event()}
            asks = {}
            for n in ("g2", "g1"):
                asks[n] = r.start_ask("google-antigravity", "--prefer", n)
                deadline = time.time() + 5
                while f"ref-{n}" not in r.token["hits"]:
                    assert time.time() < deadline, r.token["hits"]
                    time.sleep(0.02)
            for n in ("g1", "g2"):
                r.token["gates"][f"ref-{n}"].set()
                got = r.finish_ask(asks[n])
                assert got["ok"] is False and "invalid_grant" in got["error"], got
                assert "new-ref-g2" not in json.dumps(got), got
        finally:
            for gate in r.token["gates"].values():
                gate.set()
            r.close()

        r = FakeRouter(bin_path, tmp_dir, "google_refused_chain", daemon, creds=creds)
        try:
            acp_seed(os.path.join(r.root, "acp"), "agy2", email="agy2@example.com")
            r.token["plan"] = {"ref-g1": 400}
            p = r.cli("route", *chain, check=False)
            assert p.returncode != 0 and "invalid_grant" in p.stdout + p.stderr, p
            assert not any(t in p.stdout + p.stderr for t in ("old-g2", "sk-claude")), p
        finally:
            r.close()
    print("PASS a refused Google login stops with an error and never falls through to another Google account")


GOOGLE = ("google-antigravity", "google-gemini-cli", "antigravity-acp")


GOOGLE_LOGINS = {"google-antigravity": ("ag1", "ag2"), "google-gemini-cli": ("gc1", "gc2"), "antigravity-acp": ("agy1", "agy2")}


def google_router(bin_path, tmp_dir, name, daemon):
    creds = {"k": {"provider": "anthropic", "type": "api_key", "key": "sk-claude"}}
    for provider, names in GOOGLE_LOGINS.items():
        for n in names:
            if provider == "antigravity-acp":
                creds[n] = {"provider": provider, "type": "acp"}
            else:
                creds[n] = {"provider": provider, "type": "oauth", "access": f"old-{n}", "refresh": f"ref-{n}", "expires": FAR}
    r = FakeRouter(bin_path, tmp_dir, name, daemon, creds=creds)
    for n in GOOGLE_LOGINS["antigravity-acp"]:
        acp_seed(os.path.join(r.root, "acp"), n, email=f"{n}@example.com")
    return r


def google_ids():
    return [f"{provider}:{n}" for provider, names in GOOGLE_LOGINS.items() for n in names]


def atop_stopped(r):
    atop = os.path.join(os.path.dirname(r.bin), "atop")
    data = json.loads(run_cmd(atop, r.args(["--json"]), env=r.env).stdout)
    table = run_cmd(atop, r.args(["--once"]), env=r.env).stdout
    return {a["id"]: a.get("stopped", "") for a in data["accounts"]}, table


def assert_google_stopped(r, victim, model):
    for provider, (first, second) in GOOGLE_LOGINS.items():
        orders = [(), ("--prefer", second), ("--top", second), ("--rotate-from", first),
                  ("--only", f"{provider}:{second}"), ("--only", f"{provider}:{first},{provider}:{second}")]
        for extra in orders:
            got = r.ask(provider, model, *extra)
            assert got.get("login_id") == "" and got["http_status"] in (404, 429), (victim, provider, extra, got)
            assert "old-" not in json.dumps(got) and "acp_dir" not in got, got
        got = json.loads(r.cli("route", f"{provider}:{model}", "anthropic:claude", "--json").stdout)
        assert got["login_id"] == "k" and got["key"] == "sk-claude", (victim, provider, got)
    health = r.health()
    stopped, table = atop_stopped(r)
    for cred_id in google_ids():
        name = cred_id.split(":")[1]
        assert "stopped" in health[name], (victim, name, health)
        assert "stopped" in stopped[cred_id], (victim, cred_id, stopped)
    assert health["k"] == "ready" and stopped["anthropic:k"] == "", (health, stopped)
    assert table.count("stopped") >= len(google_ids()), table


def test_google_single_rule(bin_path, tmp_dir):
    body = json.dumps({"error": {"code": "model_not_found", "message": "no such model"}})
    for daemon in (True, False):
        for provider, (first, second) in GOOGLE_LOGINS.items():
            victim = f"{provider}:{first}"
            for kind in ("402", "404", "disabled"):
                r = google_router(bin_path, tmp_dir, f"single_{provider}_{kind}", daemon)
                try:
                    assert r.ask(provider, "gemini")["login_id"] == first
                    if kind == "402":
                        r.cli("cool", victim, "gemini", "10m")
                        r.cli("json", "cool", victim, "gemini", "402")
                        r.cli("cool", victim, "10m")
                    elif kind == "404":
                        r.cli("json", "cool", victim, "gemini", "404", "--body", body)
                    else:
                        r.cli("cool", victim, "gemini", "1h", "--reason", "disabled")
                    assert_google_stopped(r, victim, "gemini")
                    if kind == "404":
                        assert r.ask(provider, "other")["login_id"] == first
                    else:
                        got = r.ask(provider, "other")
                        assert got["login_id"] == "" and got["http_status"] == 429, got
                    if kind == "disabled":
                        r.cli("enable", "google")
                        assert r.ask(provider, "gemini")["login_id"] == first
                    else:
                        r.cli("add", "google-gemini-cli", "gk", "sk-gk")
                        got = r.ask("google-gemini-cli", "gemini")
                        assert (got["login_id"], got["key"]) == ("gk", "sk-gk"), got
                        assert r.health()["gk"] == "ready"
                        r.cli("remove", first)
                        assert r.ask(provider, "gemini")["login_id"] == second
                finally:
                    r.close()

        r = google_router(bin_path, tmp_dir, "single_usage", daemon)
        try:
            for provider, (first, second) in GOOGLE_LOGINS.items():
                r.cli("cool", f"{provider}:{first}", "gemini", "10m")
                assert r.ask(provider, "gemini")["login_id"] == second
            assert not any("stopped" in h for h in r.health().values()), r.health()
            assert not any(atop_stopped(r)[0].values())
        finally:
            r.close()
    print("PASS 402, model_not_found and disabled on any Google provider never move to another Google login; a usage limit does")


def test_enable_google_keeps_refused_stopped(bin_path, tmp_dir):
    for daemon in (True, False):
        for way_out in ("sign_in", "remove"):
            r = google_router(bin_path, tmp_dir, f"enable_refused_{way_out}", daemon)
            try:
                path = os.path.join(r.state, "auth.json")

                def patch(**fields):
                    with open(path) as f:
                        creds = json.load(f)
                    creds["ag1"].update(fields)
                    with open(path, "w") as f:
                        json.dump(creds, f)

                patch(expires=1000)
                acp_seed(os.path.join(r.root, "acp"), "agy2", signed=False, token=False)
                assert r.health()["agy2"] == "needs sign-in", r.health()
                r.token["plan"] = {"ref-ag1": 400}
                got = r.ask("google-antigravity")
                assert got["ok"] is False and "invalid_grant" in got["error"], got
                acp_seed(os.path.join(r.root, "acp"), "agy2", email="agy2@example.com")
                r.cli("cool", "antigravity-acp:agy1", "1h", "--reason", "disabled")
                p = r.cli("enable", "google", check=False)
                assert p.returncode != 0, p
                for part in ("google-antigravity:ag1", "with the program that first signed it in", "auth-router remove ag1"):
                    assert part in p.stderr, p.stderr
                for provider in GOOGLE:
                    got = r.ask(provider)
                    assert not got.get("login_id"), got
                    assert "old-" not in json.dumps(got) and "acp_dir" not in got, got
                health = r.health()
                stopped, table = atop_stopped(r)
                for cred_id in google_ids():
                    name = cred_id.split(":")[1]
                    for text in (health[name], stopped[cred_id]):
                        assert "stopped" in text or "needs sign-in" in text, (name, text)
                assert "needs sign-in" in table and "stopped" in table, table
                atop = os.path.join(os.path.dirname(bin_path), "atop")
                tv = AtopPty(atop, r.args([]), dict(r.env, TERM="xterm-256color"), 200, 60)
                assert tv.pump(lambda sc: "stopped" in sc.text() and "needs sign-in" in sc.text(), timeout=20), tv.scr.text()
                os.write(tv.master, b"q")
                tv.finish()

                if way_out == "sign_in":
                    patch(refresh="ref-again", expires=FAR)
                else:
                    r.cli("remove", "ag1")
                got = r.ask("google-antigravity")
                assert got["login_id"] == "" and got["reason"] == "disabled", got
                assert r.cli("enable", "google").stdout == "enabled\tantigravity-acp:agy1\n"
                assert r.ask("antigravity-acp")["login_id"] == "agy1"
                assert r.ask("google-antigravity")["login_id"] == ("ag1" if way_out == "sign_in" else "ag2")
                assert set(r.health().values()) == {"ready"}, r.health()
            finally:
                r.close()
    print("PASS enable google refuses while a Google login is refused, naming it and both ways out; status and atop say so")


def test_only_unknown_name_is_an_error(bin_path, tmp_dir):
    creds = {
        "deepseek": {"provider": "deepseek", "type": "api_key", "key": "sk-main"},
        "d2": {"provider": "deepseek", "type": "api_key", "key": "sk-d2"},
        "x1": {"provider": "xai", "type": "api_key", "key": "sk-x1"},
    }
    for daemon in (True, False):
        r = FakeRouter(bin_path, tmp_dir, "only_unknown", daemon, creds=creds)
        try:
            for bad in ("d2", "deepsek:d2", "deepseek:d3", "xai:x1", "deepseek:d2,d2", "d2,deepseek:d2", ","):
                got = r.ask("deepseek", "--only", bad)
                assert got["ok"] is False and "--only" in got["error"] and "sk-" not in json.dumps(got), (bad, got)
            for args in (("token", "deepseek", "--only", ""), ("token", "deepseek", "--only"),
                         ("token", "deepseek", "--only=deepseek:d2"), ("json", "token", "deepseek", "--only"),
                         ("json", "token", "deepseek", "m", "--only", "d2"),
                         ("route", "deepseek:m", "--only", "d2"), ("route", "deepseek:m", "--only", "deepsek:d2"),
                         ("route", "deepseek:m", "--only", ""), ("route", "deepseek:m", "--only=deepseek:d2")):
                p = r.cli(*args, check=False)
                assert p.returncode != 0 and "sk-" not in p.stdout + p.stderr, (args, p)
            assert r.ask("deepseek", "--only", "deepseek:d2")["key"] == "sk-d2"
            for name, known in (("d2", True), ("xai:x1", True), ("deepsek:d2", False), ("d2 ", False), ("vercel:nosuch", False)):
                p = r.cli("cool", name, "never-used", "1s")
                assert json.loads(p.stdout)["ok"] and ("not in auth-router list" in p.stderr) != known, (name, p)
            got = json.loads(r.cli("route", "deepseek:m", "--only", "xai:x1", "--json").stdout)
            assert got["login_id"] == "deepseek", got
        finally:
            r.close()
    print("PASS --only that names no login is an error, never another login, and cool says when nobody has the name")

def test_only_cannot_pass_a_stopped_google_login(bin_path, tmp_dir):
    creds = {n: {"provider": "antigravity-acp", "type": "acp"} for n in ("agy1", "agy3")}
    for n, provider in (("ag1", "google-antigravity"), ("ag2", "google-antigravity"), ("gc1", "google-gemini-cli")):
        creds[n] = {"provider": provider, "type": "oauth", "access": f"old-{n}", "refresh": f"ref-{n}", "expires": FAR}
    creds["k"] = {"provider": "anthropic", "type": "api_key", "key": "sk-claude"}
    ids = {n: f"{c['provider']}:{n}" for n, c in creds.items()}
    asked = [
        ("antigravity-acp", "agy1"), ("antigravity-acp", "agy1,agy3"), ("antigravity-acp", "agy3,agy1"),
        ("google-antigravity", "ag2"), ("google-antigravity", "ag2,ag1"), ("google-antigravity", "ag1,ag2"),
        ("google-gemini-cli", "gc1"),
    ]
    for daemon in (True, False):
        for state in ("signed_out", "unrecorded_token", "refused"):
            refused = state == "refused"
            name = "ag1" if refused else "agy3"
            victim = ids[name]
            given = dict(creds, ag1=dict(creds["ag1"], expires=1000)) if refused else creds
            r = FakeRouter(bin_path, tmp_dir, f"only_stopped_{state}", daemon, creds=given)
            try:
                root = os.path.join(r.root, "acp")
                acp_seed(root, "agy1", email="agy1@example.com")
                acp_seed(root, "agy3", email="agy3@example.com", token=state != "signed_out")
                if state == "unrecorded_token":
                    acp_seed(root, "agy3", signed=False)
                if refused:
                    r.token["plan"] = {"ref-ag1": 400}
                    got = r.ask("google-antigravity", "gemini")
                    assert got["ok"] is False and "invalid_grant" in got["error"], got
                why = "Google refused this login (invalid_grant), which can mean a ban" if refused else "needs sign-in (signed out)"
                error = f"{victim}: {why}; no other Google account is used until it is signed in again or removed"
                want = {"v": 1, "ok": False, "error": error, "reason": "sign_in", "held_id": victim,
                        "http_status": 404, "retry_ms": 0, "retry": 0}
                for provider, names in asked:
                    only = ",".join(ids[n] for n in names.split(","))
                    p = r.cli("token", provider, "gemini", "--only", only, "--json", check=False)
                    assert (p.returncode, p.stdout, p.stderr) == (1, "", f"auth-router: {error}\n"), (state, daemon, only, p)
                    if daemon:
                        wire = {"v": 1, "op": "token", "provider": provider, "model": "gemini", "only": only}
                        got = unix_rpc_raw(r.sock, json.dumps(wire))
                        assert got == want, (state, only, got)
                got = json.loads(r.cli("route", "antigravity-acp:gemini", "anthropic:claude",
                                       "--only", ids["agy1"], "--json").stdout)
                assert (got["login_id"], got["key"]) == ("k", "sk-claude"), (state, got)
                health = r.health()
                assert health[name] == "needs sign-in (all Google accounts are stopped)", (state, health)
                for other in creds:
                    if other not in (name, "k"):
                        assert health[other] == f"stopped: {victim} needs sign-in", (state, other, health)
                p = r.cli("enable", "google", check=False)
                said = "Google refused this login (invalid_grant)" if refused else "this login needs sign-in (signed out)"
                how = (f"(auth-router login antigravity-acp {name})" if creds[name]["provider"] == "antigravity-acp"
                       else "with the program that first signed it in")
                assert (p.returncode, p.stderr) == (1, f"auth-router: {victim}: {said}, so Google stays stopped; sign it in again "
                        f"{how} or remove it (auth-router remove {name})\n"), (state, p)
                assert r.token["hits"] == (["ref-ag1"] if refused else []), (state, r.token["hits"])
            finally:
                r.close()
    print("PASS --only never passes a signed-out or refused Google login; the answer names the login to sign in")


def test_google_moves_only_at_a_usage_limit(bin_path, tmp_dir):
    chain = ("route", "google-antigravity:x", "google-gemini-cli:x", "--exclude-provider", "google-antigravity")
    refused = {"v": 1, "ok": True, "http_status": 404, "retry_ms": 0, "retry_s": 0, "primary_retry_ms": 0, "is_fallback": False,
               "route_rank": -1, "ready_cnt": 0, "provider": "", "model": "", "login_id": "", "error": "no login can serve the call",
               "retry": 0, "status": 404}
    for daemon in (True, False):
        r = google_router(bin_path, tmp_dir, "usage_limit_only", daemon)
        try:
            for spent in ((), ("ag1",), ("ag1", "ag2")):
                for n in spent[-1:]:
                    r.cli("cool", f"google-antigravity:{n}", "10m")
                asked = [r.ask("google-antigravity", "--rotate-from", n).get("login_id") for n in ("ag1", "google-antigravity:ag1")]
                assert asked == [("ag1", "ag2", "")[len(spent)]] * 2, (daemon, spent, asked)
                p = r.cli(*chain, "--json", check=False)
                got = json.loads(p.stdout)
                twice = chain[:3] + ("--exclude-provider", "google-gemini-cli") + chain[3:]
                assert r.cli(*twice, "--json", check=False).stdout == p.stdout, (daemon, spent, "the last --exclude-provider counts")
                if len(spent) == 2:
                    assert got["login_id"] == "gc1", (daemon, got)
                    continue
                assert (p.returncode, got) == (1, refused), (daemon, spent, p)
                p = r.cli(*chain, check=False)
                assert (p.returncode, p.stdout, p.stderr) == (1, "", "auth-router: no ready route (http 404, retry_s=0)\n"), (daemon, spent, p)
        finally:
            r.close()
    print("PASS --rotate-from and --exclude-provider never move to another Google login; a usage limit does")


def late_reply_case(bin_path, tmp_dir, provider, reply, mode):
    def put(access, refresh, expires):
        if provider == "anthropic":
            path, text = "logins", f"a\t{access}\t{refresh}\t{expires}\t0\t\n"
        else:
            path = "auth.json"
            text = json.dumps({"a": {"provider": provider, "type": "oauth", "access": access, "refresh": refresh, "expires": expires}})
        with open(os.path.join(r.state, path), "w") as f:
            f.write(text)

    def stored():
        if provider == "anthropic":
            with open(os.path.join(r.state, "logins")) as f:
                _, access, refresh, expires, _, _ = f.read().rstrip("\n").split("\t")
            return access, refresh, int(expires)
        with open(os.path.join(r.state, "auth.json")) as f:
            entry = json.load(f)["a"]
        return entry["access"], entry["refresh"], entry["expires"]

    def reply_on_disk():
        names = [n for n in os.listdir(r.state) if n.startswith("renew-") and n.endswith(".json")]
        return names and os.path.getsize(os.path.join(r.state, names[0])) > 0

    def start_daemon():
        args = [bin_path, "daemon", "--socket", r.sock, "--no-bg-refresh"]
        r.proc = subprocess.Popen(args, env=r.env, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        wait_for_daemon(bin_path, r.sock, r.env)

    r = FakeRouter(bin_path, tmp_dir, f"late_{provider}_{reply}_{mode}", mode == "daemon")
    held = []
    try:
        put("access-0", "ref-a", 1000)
        r.token["plan"] = {"ref-a": 400} if reply == "refused" else {}
        r.token["kept"] = {"ref-a"} if reply == "same" else set()
        r.token["gate"].clear()
        waiter = r.start_ask(provider)
        assert r.token["arrived"].wait(5)
        beside = mode == "killed beside the daemon"
        if beside:
            start_daemon()
        if mode.startswith("killed"):
            for name in ("logins.lock", "auth.json.lock"):
                held.append(open(os.path.join(r.state, name), "a"))
                fcntl.flock(held[-1], fcntl.LOCK_EX)
            r.token["gate"].set()
            deadline = time.time() + 10
            while not reply_on_disk():
                assert time.time() < deadline
                time.sleep(0.02)
            time.sleep(0.2)
            assert waiter.poll() is None and stored()[0] == "access-0"
            waiter.kill()
            waiter.communicate()
            put("access-2", "ref-a", 1000 if beside else FAR)
            for f in held:
                f.close()
            if mode == "killed, then the daemon":
                start_daemon()
            got = r.ask(provider)
        else:
            put("access-2", "ref-a", FAR)
            r.token["gate"].set()
            got = r.finish_ask(waiter)
        refresh = "next-ref-a" if reply == "new" else "ref-a"
        if beside:
            seen = (got.get("access"), stored()[0], r.token["hits"])
            assert seen == (f"new-{refresh}", f"new-{refresh}", ["ref-a", refresh]), seen
        else:
            seen = (got.get("access"), *stored(), r.token["hits"], r.ask(provider).get("access"))
            assert seen == ("access-2", "access-2", refresh, FAR, ["ref-a"], "access-2"), seen
        assert not [n for n in os.listdir(r.state) if n.startswith("renew-")], os.listdir(r.state)
    finally:
        r.token["gate"].set()
        for f in held:
            f.close()
        r.close()


def test_late_reply_keeps_the_newer_sign_in(bin_path, tmp_dir):
    failed = []
    for provider in ("anthropic", "openai-codex", "google-antigravity"):
        for reply in ("same", "new", "refused"):
            modes = ("direct", "daemon", "killed", "killed, then the daemon", "killed beside the daemon")
            for mode in modes[:4] if reply == "refused" else modes:
                try:
                    late_reply_case(bin_path, tmp_dir, provider, reply, mode)
                except AssertionError as e:
                    failed.append(f"{provider}, {reply} refresh token, {mode}: {e}")
    assert not failed, f"{len(failed)} of 42 cases\n" + "\n".join(failed)
    print("PASS a late token reply never replaces a newer sign-in, in flight or after a kill; only its new refresh token is taken")


def test_sign_in_link_keeps_a_renewed_sign_in(bin_path, tmp_dir):
    r = FakeRouter(bin_path, tmp_dir, "link_keeps", False, logins=[("a", 1000)])
    path = os.path.join(r.state, "logins")
    try:
        with socket.create_server(("127.0.0.1", 0)) as busy, open(path + ".lock", "a") as held:
            fcntl.flock(held, fcntl.LOCK_EX)
            p = subprocess.Popen([bin_path, "--direct", "login", "anthropic", "a"], stdout=subprocess.PIPE, text=True,
                                 env={**r.env, "CREST_AUTH_PORT": str(busy.getsockname()[1])})
            time.sleep(0.5)
            assert p.poll() is None
            with open(path, "w") as f:
                f.write(f"a\taccess-2\tref-2\t{FAR}\t0\t\n")
            fcntl.flock(held, fcntl.LOCK_UN)
            out, _ = p.communicate(timeout=10)
        assert p.returncode == 0 and "crest-auth login anthropic a\n" in out, out
        with open(path) as f:
            row = f.read().rstrip("\n").split("\t")
        assert row[:5] == ["a", "access-2", "ref-2", str(FAR), "0"] and row[5], row
    finally:
        r.close()
    print("PASS a sign-in that cannot listen keeps the tokens that were renewed meanwhile")


def test_sign_in_without_a_token_keeps_the_stored_one(bin_path, tmp_dir):
    class Handler(http.server.BaseHTTPRequestHandler):
        def log_message(self, fmt, *args):
            pass

        def do_POST(self):
            self.rfile.read(int(self.headers.get("Content-Length", "0")))
            data = json.dumps({"device_code": "d", "user_code": "U", "verification_uri": "https://fake.invalid", "interval": 1, "expires_in": 60}).encode()
            self.send_response(200)
            self.send_header("Content-Length", str(len(data)))
            self.end_headers()
            self.wfile.write(data)

    kept = {"xai": {"provider": "xai", "type": "oauth", "access": "access-0", "refresh": "ref-0", "expires": FAR}}
    r = FakeRouter(bin_path, tmp_dir, "no_token", False, creds=kept)
    srv = http.server.ThreadingHTTPServer(("127.0.0.1", 0), Handler)
    threading.Thread(target=srv.serve_forever, daemon=True).start()
    url = f"http://127.0.0.1:{srv.server_port}"
    try:
        p = run_cmd(bin_path, ["--direct", "login", "xai"], env={**r.env, "XAI_OAUTH_DEVICE_URL": url, "XAI_OAUTH_TOKEN_URL": url}, check=False)
        with open(os.path.join(r.state, "auth.json")) as f:
            left = json.load(f)
        assert p.returncode == 1 and "token poll failed" in p.stderr and left == kept, (p, left)
    finally:
        srv.shutdown()
        srv.server_close()
        r.close()
    print("PASS a sign-in reply without an access token leaves the stored sign-in")


def test_named_commands_are_accepted(bin_path, tmp_dir):
    def named(text):
        found = re.findall(r"\b(crest-auth|auth-router) ((?:login|remove)\b[^)\n]*)", text)
        return [(program, re.sub(r" again\b.*", "", rest).split()) for program, rest in found]

    def start(command, port="0"):
        program, args = command
        return subprocess.Popen([os.path.join(os.path.dirname(bin_path), program), "--direct", *args],
                                env={**r.env, "CREST_AUTH_PORT": port}, stdin=subprocess.PIPE,
                                stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)

    def paste(command, state=None):
        p = start(command)
        link = p.stdout.readline()
        if not link.startswith("https://claude.ai/"):
            raise AssertionError((command, link, p.communicate(timeout=10)))
        state = state or link.strip().split("&state=")[1]
        out, err = p.communicate(f"http://localhost/callback?code=c1&state={state}\n", timeout=10)
        return p.returncode, out, err

    creds = {"ag1": {"provider": "google-antigravity", "type": "oauth", "access": "old-ag1", "refresh": "ref-ag1", "expires": 1000}}
    r = FakeRouter(bin_path, tmp_dir, "named_commands", False, creds=creds)
    try:
        with socket.create_server(("127.0.0.1", 0)) as busy:
            out, err = start(("crest-auth", ["login", "anthropic", "openai"]), str(busy.getsockname()[1])).communicate(timeout=10)
        [command] = named(out)
        rc, out, err = paste(command, "wrong")
        assert rc == 1 and "state mismatch" in err, (rc, out, err)
        [command] = named(err)
        rc, out, err = paste(command)
        assert rc == 0 and "openai\tready" in out, (rc, out, err)
        with open(os.path.join(r.state, "logins")) as f:
            assert f.read().split("\t")[:3] == ["openai", "new-c1", "next-c1"]

        r.token["plan"] = {"ref-ag1": 400}
        assert "invalid_grant" in r.ask("google-antigravity")["error"]
        commands = named(r.cli("enable", "google", check=False).stderr)
        assert commands
        for command in commands:
            p = start(command)
            out, err = p.communicate(timeout=10)
            assert p.returncode == 0, (command, out, err)
        r.cli("enable", "google")
    finally:
        r.close()
    print("PASS the commands that sign-in and enable google tell a person to run are accepted and finish the job")


def main():
    args = [a for a in sys.argv[1:] if a != "--lean"]
    lean = "--lean" in sys.argv
    bin_path = args[0]
    closure_size_file = args[1] if len(args) > 1 else None
    store_paths_file = args[2] if len(args) > 2 else None
    test_static_binary(bin_path)
    test_sizes(bin_path, closure_size_file, store_paths_file)
    with tempfile.TemporaryDirectory(prefix="auth-router-e2e-") as tmp:
        test_tls_and_chunked(bin_path, tmp)
        test_http_tls_adversarial(bin_path, tmp)
        test_daemon_full(bin_path, tmp)
        test_aba_and_half_close(bin_path, tmp)
        test_proactive_bg_refresh(bin_path, tmp)
        test_unfinished_and_acp_filtering(bin_path, tmp)
        test_acp_dir_resolution(bin_path, tmp)
        test_acp_multi_instance(bin_path, tmp)
        test_acp_signed_out(bin_path, tmp, lean)
        test_acp_only(bin_path, tmp)
        test_acp_order(bin_path, tmp)
        test_acp_native_login(bin_path, tmp)
        test_signin_flows(bin_path, tmp)
        test_daemon_rss_ceiling(bin_path, tmp)
        test_cross_provider_routing_and_chunking(bin_path, tmp)
        test_crest_auth_compat(bin_path, tmp)
        test_oauth_proactive_and_preexpiry_and_ua(bin_path, tmp)
        test_unavail_and_order_validation(bin_path, tmp)
        test_restricted_now_ms_cool_validation_and_slow_reader(bin_path, tmp)
        test_sigterm_inflight_and_pipelined_refresh(bin_path, tmp)
        test_order_lock_atomic_rmw(bin_path, tmp)
        test_concurrent_direct_oauth_refresh_serialization(bin_path, tmp)
        test_crest_auth_dropin_compat(bin_path, tmp)
        test_oauth_disallowed_403(bin_path, tmp)
        test_forked_tls13_children(bin_path, tmp)
        test_sha1_root_ca_chain(bin_path, tmp)
        test_quota_and_atop(bin_path, tmp)
        test_atop_tty(bin_path, tmp)
        test_stencil_oauth_quota_and_restricted(bin_path, tmp)
        if lean:
            test_acp_signed_out_stops_google(bin_path, tmp)
            test_disabled_during_renewal_not_handed_out(bin_path, tmp)
            test_only_bare_id_never_another(bin_path, tmp)
            test_only_cannot_pass_a_stopped_google_login(bin_path, tmp)
            test_invalid_grant_sets_login_aside(bin_path, tmp)
            test_google_invalid_grant_stops(bin_path, tmp)
            test_google_single_rule(bin_path, tmp)
            test_enable_google_keeps_refused_stopped(bin_path, tmp)
            test_only_unknown_name_is_an_error(bin_path, tmp)
            test_google_moves_only_at_a_usage_limit(bin_path, tmp)
            test_late_reply_keeps_the_newer_sign_in(bin_path, tmp)
            test_sign_in_link_keeps_a_renewed_sign_in(bin_path, tmp)
            test_sign_in_without_a_token_keeps_the_stored_one(bin_path, tmp)
            test_named_commands_are_accepted(bin_path, tmp)
    print("ALL E2E PASSED")


if __name__ == "__main__":
    main()
