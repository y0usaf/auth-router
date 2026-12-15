#!/usr/bin/env python3
import hashlib
import json
import os
import resource
import shutil
import subprocess
import sys
import tempfile
import time


def run(bin_path, args, env, check=True):
    p = subprocess.run(
        [bin_path] + args,
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
        timeout=10,
    )
    if check and p.returncode != 0:
        raise AssertionError(f"command failed ({p.returncode}): {args}\nstdout={p.stdout}\nstderr={p.stderr}")
    return p


def main():
    started = time.perf_counter_ns()
    bin_path = os.path.abspath(sys.argv[1] if len(sys.argv) > 1 else "./auth-router")
    budget_ms = float(sys.argv[2]) if len(sys.argv) > 2 else 5000.0
    assert os.access(bin_path, os.X_OK), f"missing executable {bin_path}"

    readelf = shutil.which("readelf")
    assert readelf, "readelf not found"
    dyn = subprocess.run([readelf, "-d", bin_path], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, check=True).stdout
    assert "(NEEDED)" not in dyn, f"binary has DT_NEEDED: {dyn}"
    phdr = subprocess.run([readelf, "-l", bin_path], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, check=True).stdout
    assert "INTERP" not in phdr, f"binary has PT_INTERP: {phdr}"

    with tempfile.TemporaryDirectory(prefix="auth-router-oracle-") as tmp:
        sdir = os.path.join(tmp, "state")
        os.makedirs(sdir, mode=0o700)
        env = {"PATH": os.environ.get("PATH", "/usr/bin:/bin"), "AUTH_ROUTER_STATE_DIR": sdir}

        version = run(bin_path, ["--version"], env).stdout
        assert version.startswith("auth-router ") and version.endswith("\n"), version

        assert run(bin_path, ["--direct", "add", "deepseek", "d1", "sk-d1"], env).stdout == "d1\tdeepseek\tapi_key\tready\n"
        assert run(bin_path, ["--direct", "add", "deepseek", "d2", "sk-d2"], env).stdout == "d2\tdeepseek\tapi_key\tready\n"
        assert run(bin_path, ["--direct", "add", "anthropic", "a1", "sk-a1"], env).stdout == "a1\tanthropic\tapi_key\tready\n"

        route_args = ["--direct", "route", "deepseek:deepseek-chat", "anthropic:claude", "--now-ms", "1000", "--json"]
        r1 = json.loads(run(bin_path, route_args, env).stdout)
        assert (r1["provider"], r1["login_id"], r1["credential_id"], r1["key"]) == ("deepseek", "d1", "deepseek:d1", "sk-d1"), r1
        r2 = json.loads(run(bin_path, route_args + ["--only", "deepseek:d2"], env).stdout)
        assert (r2["provider"], r2["login_id"], r2["key"]) == ("deepseek", "d2", "sk-d2"), r2
        r3 = json.loads(run(bin_path, route_args + ["--exclude-provider", "deepseek"], env).stdout)
        assert (r3["provider"], r3["login_id"], r3["key"]) == ("anthropic", "a1", "sk-a1"), r3

        bench_n = 100
        digest = hashlib.sha256()
        cpu0 = resource.getrusage(resource.RUSAGE_CHILDREN)
        t0 = time.perf_counter_ns()
        for _ in range(bench_n):
            out = run(bin_path, route_args, env).stdout
            digest.update(out.encode())
        t1 = time.perf_counter_ns()
        cpu1 = resource.getrusage(resource.RUSAGE_CHILDREN)

    wall_ms = (t1 - t0) / 1e6
    cpu_ms = ((cpu1.ru_utime + cpu1.ru_stime) - (cpu0.ru_utime + cpu0.ru_stime)) * 1000
    total_ms = (time.perf_counter_ns() - started) / 1e6
    print(
        f"ORACLE PASS checks=6 bench_n={bench_n} bench_digest={digest.hexdigest()[:16]} "
        f"bench_wall_ms={wall_ms:.1f} bench_cpu_ms={cpu_ms:.1f} total_ms={total_ms:.1f} budget_ms={budget_ms:.0f}"
    )
    assert total_ms < budget_ms, f"oracle took {total_ms:.1f} ms, budget {budget_ms:.0f} ms"


if __name__ == "__main__":
    main()
