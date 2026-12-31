import collections
import random
import subprocess
import sys

UNTIL = 253402300799000
PROVIDERS = ["anthropic", "deepseek", "antigravity-acp", "openai-codex"]
NAMES = ["a", "b", "c", "agy1", "agy2", "anthropic", "deepseek"]
MODELS = ["m1", "m2", ""]


def make(rng):
    now = 1_000_000
    pool = []
    for name in rng.sample(NAMES, rng.randint(0, 6)):
        provider = name if name in PROVIDERS else rng.choice(PROVIDERS)
        cid = provider if provider == name else f"{provider}:{name}"
        kind = "acp" if provider == "antigravity-acp" else rng.choice(["login", "oauth", "apiKey"])
        signed = "1" if rng.random() < 0.85 else "0"
        pool.append(["cred", name, provider, cid, kind, signed, "-"])
    ids = [c[3] for c in pool] + ["antigravity-acp:agy1", "deepseek"]
    holds = []
    for _ in range(rng.choice([0, 0, 1, 2, 3, 5])):
        cid = rng.choice(ids)
        kind = rng.choice(["cool", "cool", "reset", "disabled"])
        model = rng.choice(MODELS)
        ends = now + rng.choice([-1000, 0, 1, 500, 999, 1000, 5000, 86_400_000])
        if kind == "disabled" and cid.startswith("antigravity-acp"):
            if rng.random() < 0.6:
                ends, model = UNTIL, ""
            else:
                kind = "cool"
        holds.append(["hold", cid, model, str(ends), kind])
    miss = [["miss", rng.choice(ids), rng.choice(MODELS[:2])] for _ in range(rng.choice([0, 0, 0, 1, 2]))]
    routes = [["route", str(rng.randint(0, 2)), rng.choice(PROVIDERS), rng.choice(MODELS)]
              for _ in range(rng.choice([1, 1, 2, 3]))]
    pick = lambda xs: "" if rng.random() < 0.65 or not xs else rng.choice(xs)
    names = [c[1] for c in pool]
    only = pick(ids + PROVIDERS + ["bogus", "deepseek:zzz", "anthropic:a"])
    ask = ["choose", str(now), pick(PROVIDERS), pick(names), pick(names), pick(names), only]
    return pool, holds, miss, routes, ask


def text(case):
    pool, holds, miss, routes, ask = case
    return "".join("\t".join(x) + "\n" for x in [["reset"], *pool, *holds, *miss, *routes, ask])


def run(binary, cases):
    p = subprocess.run([binary], input="".join(map(text, cases)), capture_output=True, text=True, check=True)
    out = p.stdout.split("\n")[:-1]
    assert len(out) == len(cases), (binary, len(out), len(cases))
    return out


def main():
    build, count, seed = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    rng = random.Random(seed)
    cases = [make(rng) for _ in range(count)]
    c = run(f"{build}/policy-c", cases)
    lean = run(f"{build}/policy-lean", cases)
    kinds = collections.Counter()
    bare, unexplained = [], []
    for case, a, b in zip(cases, c, lean):
        f = b.split("\t")
        kinds["give" if f[1] == "1" else "disabled" if f[12] == "1" else "unsigned" if f[11] == "1" else f[0]] += 1
        if a == b:
            continue
        only = case[4][6]
        if only and ":" not in only and any(x[2] == only for x in case[0]):
            narrowed = [x for x in case[0] if x[2] != only or x[3] == only]
            bare.append((case, b, narrowed))
        else:
            unexplained.append((case, a, b))
    if bare:
        again = run(f"{build}/policy-c", [(n, case[1], case[2], case[3], case[4]) for case, _, n in bare])
        unexplained += [(case, x, b) for (case, b, _), x in zip(bare, again) if x != b]
    for case, a, b in unexplained[:5]:
        print(text(case), "C   ", a, "\nLean", b)
    print(f"seed={seed} cases={count} identical={count - sum(1 for a, b in zip(c, lean) if a != b)} "
          f"bare_only_differences={len(bare)} unexplained={len(unexplained)} outcomes={dict(sorted(kinds.items()))}")
    sys.exit(1 if unexplained else 0)


main()
