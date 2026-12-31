import json
import os

ACP = "antigravity-acp"
GOOGLE = (ACP, "google-antigravity", "google-gemini-cli")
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


def google(cid_):
    return any(cid_ == p or cid_.startswith(p + ":") for p in GOOGLE)


def unmatched(only, logins, providers):
    wanted = [x for x in only.split(",") if x]
    return bool(only) and (not wanted or any(x not in logins or providers is not None and logins[x] not in providers for x in wanted))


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
