import collections
import random
import subprocess
import sys

sys.dont_write_bytecode = True
from seeds import ACP, GOOGLE, google, unmatched

UNTIL = 253402300799000
PROVIDERS = ["anthropic", "deepseek", "antigravity-acp", "openai-codex", "google-antigravity", "google-gemini-cli"]
NAMES = ["a", "b", "c", "agy1", "agy2", "anthropic", "deepseek"]
MODELS = ["m1", "m2", ""]
NOW = 1_000_000


def make(rng):
    providers = PROVIDERS[:4] + (PROVIDERS[4:] if rng.random() < 0.6 else [])
    pool = []
    for name in rng.sample(NAMES, rng.randint(0, 6)):
        provider = name if name in PROVIDERS else rng.choice(providers)
        cid = provider if provider == name else f"{provider}:{name}"
        kind = "acp" if provider == ACP else rng.choice(["login", "oauth", "apiKey"])
        signed = "1" if rng.random() < 0.85 else "0" if rng.random() < 0.7 else "x"
        pool.append(["cred", name, provider, cid, kind, signed, "-"])
    refused = [["refused", c[3]] for c in pool if c[4] in ("login", "oauth") and rng.random() < 0.08]
    ids = [c[3] for c in pool] + ["antigravity-acp:agy1", "deepseek"]
    holds = []
    for _ in range(rng.choice([0, 0, 1, 2, 3, 5])):
        cid = rng.choice(ids)
        kind = rng.choice(["cool", "cool", "reset", "disabled", "stop"])
        model = rng.choice(MODELS)
        ends = NOW + rng.choice([-1000, 0, 1, 500, 999, 1000, 5000, 86_400_000])
        if kind == "disabled" and google(cid):
            ends, model = UNTIL, ""
        if kind == "stop":
            kind, model = ("stop", "") if google(cid) else ("cool", model)
        holds.append(["hold", cid, model, str(ends), kind])
    miss = [["miss", rng.choice(ids), rng.choice(MODELS[:2])] for _ in range(rng.choice([0, 0, 0, 1, 2]))]
    routes = [["route", str(rng.randint(0, 2)), rng.choice(providers), rng.choice(MODELS)]
              for _ in range(rng.choice([1, 1, 2, 3]))]
    pick = lambda xs: "" if rng.random() < 0.65 or not xs else rng.choice(xs)
    names = [c[1] for c in pool]
    only = pick(ids + PROVIDERS + ["bogus", "deepseek:zzz", "anthropic:a"])
    chain = "1" if len(routes) > 1 or rng.random() < 0.3 else "0"
    ask = ["choose", str(NOW), pick(PROVIDERS), pick(names), pick(names), pick(names), only, chain]
    return pool, refused, holds, miss, routes, ask


def text(case):
    pool, refused, holds, miss, routes, ask = case
    return "".join("\t".join(x) + "\n" for x in [["reset"], *pool, *refused, *holds, *miss, *routes, ask])


def run(binary, cases):
    p = subprocess.run([binary], input="".join(map(text, cases)), capture_output=True, text=True, check=True)
    out = p.stdout.split("\n")[:-1]
    assert len(out) == len(cases), (binary, len(out), len(cases))
    return out


def turns(case):
    pool, refused, holds, miss, routes, ask = case
    now, exclude, prefer, top, rot, only, chain = int(ask[1]), *ask[2:]
    login = lambda c: c[2] in GOOGLE and c[4] != "apiKey"
    if any(c[1] == rot and login(c) for c in pool):
        rot = ""
    barred = {r[1] for r in refused}
    admits = lambda c: not only or c[3] == only or not any(x[3] == only and x[2] == c[2] for x in pool)
    listed = [((int(r[1]), (c[1] != prefer or not prefer, c[1] != top or not top, c[1] == rot and not login(c)), pos), c, r[3])
              for r in routes for pos, c in enumerate(pool) if c[2] == r[2] and c[5] != "0" and admits(c)]

    def limited(c, model):
        return (c[5] == "1" and c[3] not in barred and not (model and ["miss", c[3], model] in miss)
                and any(h[1] == c[3] and h[2] in ("", model) and int(h[3]) > now and h[4] in ("cool", "reset") for h in holds))

    def blocked(c):
        if not login(c):
            return False
        mine = min((k for k, x, _ in listed if x[3] == c[3] and x[5] == "1"), default=None)
        return mine is not None and any(login(d) and d[3] != c[3] and k < mine and not limited(d, m) for k, d, m in listed)

    ask = [*ask[:5], rot, only, chain]
    in_turn = [c[:5] + ["0" if blocked(c) else c[5]] + c[6:] for c in pool]
    unsigned = (any(r[2] == ACP and r[2] != exclude for r in routes)
                and not any(c[2] == ACP and c[5] == "1" and admits(c) for c in pool))
    return (pool, refused, holds, miss, routes, ask), (in_turn, refused, holds, miss, routes, ask), unsigned


def expect(every, in_turn, unsigned):
    a, b = every.split("\t"), in_turn.split("\t")
    b[10] = a[10] if b[1] == "1" else "0"
    b[11] = "1" if b[0] == "404" and b[14] == "0" and unsigned else "0"
    return "\t".join(b)


def signed_out_as_refused(row):
    return row[:-1] + "2" if row.endswith("\t3") else row


def unknown_only(case):
    pool, _, _, _, routes, ask = case
    only, chain = ask[6], ask[7]
    logins = {c[3]: c[2] for c in pool if not (c[4] == "login" and c[5] == "0")}
    providers = None if chain == "1" else {routes[0][2]}
    return unmatched(only, logins, providers)


def main():
    build, count, seed = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    rng = random.Random(seed)
    cases = [make(rng) for _ in range(count)]
    c = run(f"{build}/policy-c", cases)
    lean = run(f"{build}/policy-lean", cases)
    changed = [turns(case) for case in cases]
    every = run(f"{build}/policy-c", [a for a, _, _ in changed])
    in_turn = run(f"{build}/policy-c", [b for _, b, _ in changed])
    kinds, differences = collections.Counter(), collections.Counter()
    unexplained = []
    for case, a, b, x, y, (_, _, unsigned) in zip(cases, c, lean, every, in_turn, changed):
        f = b.split("\t")
        unknown = unknown_only(case)
        stop = ["", "disabled", "sign_in", "sign_in", "refused_call", "model_not_found"][int(f[14])]
        kinds["unknown_only" if f[0] == "400" else "give" if f[1] == "1" else stop or ("unsigned" if f[11] == "1" else f[0])] += 1
        wanted = expect(x, signed_out_as_refused(y), unsigned)
        if unknown != (f[0] == "400") or (not unknown and b != wanted):
            unexplained.append((case, a, b, wanted))
        elif unknown:
            differences["unmatched_only"] += 1
        elif signed_out_as_refused(a) != b:
            differences["google_turn"] += 1
    for case, a, b, wanted in unexplained[:5]:
        print(text(case), "C     ", a, "\nLean  ", b, "\nwanted", wanted)
    print(f"seed={seed} cases={count} identical={count - sum(differences.values()) - len(unexplained)} "
          f"differences={dict(sorted(differences.items()))} unexplained={len(unexplained)} outcomes={dict(sorted(kinds.items()))}")
    sys.exit(1 if unexplained else 0)


main()
