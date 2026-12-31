import collections
import random
import subprocess
import sys

sys.dont_write_bytecode = True
from seeds import ACP, GOOGLE, google, unmatched

UNTIL = 253402300799000
PROVIDERS = ["anthropic", "deepseek", "antigravity-acp", "openai-codex"]
NAMES = ["a", "b", "c", "agy1", "agy2", "anthropic", "deepseek"]
MODELS = ["m1", "m2", ""]


def make(rng):
    now = 1_000_000
    both = rng.random() < 0.3
    providers = PROVIDERS + (["google-antigravity"] if both else [])
    pool = []
    for name in rng.sample(NAMES, rng.randint(0, 6)):
        provider = name if name in PROVIDERS else rng.choice(providers)
        cid = provider if provider == name else f"{provider}:{name}"
        kind = "acp" if provider == "antigravity-acp" else rng.choice(["login", "oauth", "apiKey"])
        signed = "1" if rng.random() < 0.85 else rng.choice("00x")
        pool.append(["cred", name, provider, cid, kind, signed, "-"])
    ids = [c[3] for c in pool] + ["antigravity-acp:agy1", "deepseek"]
    holds = []
    for _ in range(rng.choice([0, 0, 1, 2, 3, 5])):
        cid = rng.choice(ids)
        kind = rng.choice(["cool", "cool", "reset", "disabled"])
        model = rng.choice(MODELS)
        ends = now + rng.choice([-1000, 0, 1, 500, 999, 1000, 5000, 86_400_000])
        if kind == "disabled" and google(cid):
            if not both and rng.random() < 0.6:
                ends, model = UNTIL, ""
            else:
                kind = "cool"
        holds.append(["hold", cid, model, str(ends), kind])
    miss = [["miss", rng.choice(ids), rng.choice(MODELS[:2])] for _ in range(rng.choice([0, 0, 0, 1, 2]))]
    routes = [["route", str(rng.randint(0, 2)), rng.choice(providers), rng.choice(MODELS)]
              for _ in range(rng.choice([1, 1, 2, 3]))]
    pick = lambda xs: "" if rng.random() < 0.65 or not xs else rng.choice(xs)
    names = [c[1] for c in pool]
    only = pick(ids + PROVIDERS + ["bogus", "deepseek:zzz", "anthropic:a"])
    ask = ["choose", str(now), pick(PROVIDERS), pick(names), pick(names), pick(names), only]
    return pool, holds, miss, routes, ask


def text(case):
    pool, holds, miss, routes, ask = case
    return "".join("\t".join(x) + "\n" for x in [["reset"], *pool, *holds, *miss, *routes, ask])


def as_c(case):
    pool, holds, miss, routes, ask = case
    return [c[:5] + ["0" if c[5] == "x" else c[5]] + c[6:] for c in pool], holds, miss, routes, ask


def stopped(case):
    return any(c[2] in GOOGLE and c[5] == "x" for c in case[0])


def without_google(case):
    pool, holds, miss, routes, ask = as_c(case)
    return [c for c in pool if c[2] not in GOOGLE], holds, miss, routes, ask


def expect_stopped(case, rest):
    ask, f = case[4], rest.split("\t")
    asked = any(r[2] in GOOGLE and r[2] != ask[2] for r in case[3])
    if f[1] != "1" and f[0] == "404" and asked and f[12] != "1":
        return "\t".join(["401", "0", "", "", "", "-1", "0", "0", "0", "0", "0", "0", "0", ""])
    f[11] = "0" if f[1] == "1" or f[0] != "404" else f[11]
    return "\t".join(f)


def run(binary, cases):
    p = subprocess.run([binary], input="".join(map(text, cases)), capture_output=True, text=True, check=True)
    out = p.stdout.split("\n")[:-1]
    assert len(out) == len(cases), (binary, len(out), len(cases))
    return out


def turns(case):
    pool, holds, miss, routes, ask = case
    now, exclude, prefer, top, rot, only = int(ask[1]), *ask[2:]
    miss = miss + [["miss", c[3], m[2]] for m in miss if google(m[1]) for c in pool if c[2] in GOOGLE]
    if any(c[1] == rot and c[2] in GOOGLE for c in pool):
        rot = ""
    pool = [c for c in pool if not (only == c[2] and c[3] != only and any(x[3] == only and x[2] == only for x in pool))]
    admits = lambda c: not only or c[3] == only or not any(x[3] == only and x[2] == c[2] for x in pool)
    listed = [((int(r[1]), (c[1] != prefer or not prefer, c[1] != top or not top, c[1] == rot and c[2] not in GOOGLE), pos), c, r[3])
              for r in routes for pos, c in enumerate(pool) if c[2] == r[2] and admits(c)]

    def limited(c, model):
        return (c[5] == "1" and not (model and ["miss", c[3], model] in miss)
                and any(h[1] == c[3] and h[2] in ("", model) and int(h[3]) > now and h[4] != "disabled" for h in holds))

    def blocked(c):
        if c[2] not in GOOGLE:
            return False
        mine = min((k for k, x, _ in listed if x[3] == c[3] and x[5] == "1"), default=None)
        return mine is not None and any(d[2] in GOOGLE and d[5] == "1" and d[3] != c[3] and k < mine and not limited(d, m)
                                        for k, d, m in listed)

    ask = [*ask[:5], rot, only]
    in_turn = [c[:5] + ["0" if blocked(c) else c[5]] + c[6:] for c in pool]
    unsigned = (any(r[2] == ACP and r[2] != exclude for r in routes)
                and not any(c[2] == ACP and c[5] == "1" and admits(c) for c in pool))
    return (pool, holds, miss, routes, ask), (in_turn, holds, miss, routes, ask), unsigned


def expect(every, in_turn, unsigned):
    a, b = every.split("\t"), in_turn.split("\t")
    b[10] = a[10] if b[1] == "1" else "0"
    b[11] = "1" if b[0] == "404" and unsigned else "0"
    return "\t".join(b)


def main():
    build, count, seed = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    rng = random.Random(seed)
    cases = [make(rng) for _ in range(count)]
    c = run(f"{build}/policy-c", [as_c(case) for case in cases])
    lean = run(f"{build}/policy-lean", cases)
    changed = [turns(as_c(case)) for case in cases]
    rest = run(f"{build}/policy-c", [turns(without_google(case))[0] for case in cases])
    every = run(f"{build}/policy-c", [a for a, _, _ in changed])
    in_turn = run(f"{build}/policy-c", [b for _, b, _ in changed])
    kinds, differences = collections.Counter(), collections.Counter()
    unexplained = []
    for case, a, b, x, y, (_, _, unsigned), other in zip(cases, c, lean, every, in_turn, changed, rest):
        f = b.split("\t")
        only = case[4][6]
        unknown = unmatched(only, {p[3]: p[2] for p in case[0]}, {r[2] for r in case[3]})
        kinds["needs_sign_in" if f[0] == "401" else "unknown_only" if f[0] == "400" else "give" if f[1] == "1" else "disabled" if f[12] == "1"
              else "unsigned" if f[11] == "1" else f[0]] += 1
        wanted = expect_stopped(case, other) if stopped(case) else expect(x, y, unsigned)
        if unknown != (f[0] == "400") or (not unknown and b != wanted):
            unexplained.append((case, a, b))
        elif a != b:
            differences["unmatched_only" if unknown else "signed_out_stops" if stopped(case)
                        else "google_turn" if a != x or x != y else "never_signed_in" if any(p[5] == "0" for p in case[0])
                        else "other"] += 1
    for case, a, b in unexplained[:5]:
        print(text(case), "C   ", a, "\nLean", b)
    print(f"seed={seed} cases={count} identical={sum(1 for a, b in zip(c, lean) if a == b)} "
          f"differences={dict(sorted(differences.items()))} unexplained={len(unexplained)} outcomes={dict(sorted(kinds.items()))}")
    sys.exit(1 if unexplained else 0)


main()
