#define _POSIX_C_SOURCE 200809L

#include "oauth.h"
#include "http.h"
#include "util.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

static const char *AUTH_SCOPE =
    "org:create_api_key user:profile user:inference user:sessions:claude_code user:mcp_servers user:file_upload";
static const char *AUTH_PAGE =
    "<!doctype html><meta charset=utf-8><title>Signed in</title><p>Signed in. You can close this tab.</p>";

void oa_tok_free(oa_tok_t *t) {
    free(t->access);
    free(t->refresh);
    j_free(t->extra);
    memset(t, 0, sizeof(*t));
}

static const char *KNOWN_IDS[] = {
    "openai-codex", "xai", "kimi-coding", "github-copilot", "openrouter", "meta",
    "qwen-oauth", "nous", "minimax", "openai", "google-gemini-cli", "google-antigravity", "cursor", "stencil", NULL
};

#define CURSOR_CLIENT_ID "KbZUR41cY7W6zRSdpSUJ7I7mLYBKOCmB"
#define CURSOR_POLL_MAX_ATTEMPTS 150
#define CURSOR_POLL_BASE_MS 1000
#define CURSOR_POLL_MAX_MS 10000
#define CURSOR_POLL_MAX_ERRORS 3

static const char *DEVICE_IDS[] = {
    "xai", "kimi-coding", "github-copilot", "meta", "qwen-oauth", "nous", "minimax", NULL
};

bool oa_known(const char *id) {
    for (int i = 0; KNOWN_IDS[i]; i++) {
        if (strcmp(KNOWN_IDS[i], id) == 0) return true;
    }
    return false;
}

const char *oa_flow_kind(const char *id) {
    for (int i = 0; DEVICE_IDS[i]; i++) {
        if (strcmp(DEVICE_IDS[i], id) == 0) return "device";
    }
    if (strcmp(id, "cursor") == 0) return "poll";
    if (strcmp(id, "stencil") == 0) return "browser";
    return "";
}

void auth_link(const char *redirect, const char *challenge, const char *state, sb_t *out) {
    sb_puts(out, AUTH_AUTHORIZE_URL "?code=true&client_id=" AUTH_CLIENT_ID "&response_type=code&redirect_uri=");
    url_encode(redirect, out);
    sb_puts(out, "&scope=");
    url_encode(AUTH_SCOPE, out);
    sb_puts(out, "&code_challenge=");
    url_encode(challenge, out);
    sb_puts(out, "&code_challenge_method=S256&state=");
    url_encode(state, out);
}

static bool query_get(const char *query, const char *key, char *out, size_t out_n) {
    const char *p = query;
    size_t klen = strlen(key);
    while (*p) {
        const char *amp = strchr(p, '&');
        size_t len = amp ? (size_t)(amp - p) : strlen(p);
        const char *eq = memchr(p, '=', len);
        if (eq && (size_t)(eq - p) == klen && memcmp(p, key, klen) == 0) {
            size_t vlen = len - klen - 1;
            char *raw = malloc(vlen + 1);
            memcpy(raw, eq + 1, vlen);
            raw[vlen] = '\0';
            sb_t dec;
            sb_init(&dec);
            url_decode(raw, &dec);
            snprintf(out, out_n, "%s", dec.data);
            sb_free(&dec);
            free(raw);
            return true;
        }
        if (!amp) break;
        p = amp + 1;
    }
    return false;
}

bool auth_code_parse(const char *heard, const char *verifier, char *code_out, size_t code_n, char *state_out, size_t state_n, char *err, size_t err_n) {
    char buf[4096];
    snprintf(buf, sizeof(buf), "%s", heard ? heard : "");
    char *s = str_trim(buf);
    if (!*s) {
        snprintf(err, err_n, "the callback had no authorization code");
        return false;
    }
    char *q = strchr(s, '?');
    if (q) s = q + 1;
    char *hash = strchr(s, '#');
    if (hash && !strchr(s, '=')) {
        *hash = '\0';
        snprintf(code_out, code_n, "%s", s);
        snprintf(state_out, state_n, "%s", hash + 1);
        return true;
    }
    if (strchr(s, '=')) {
        char ebuf[256];
        if (query_get(s, "error", ebuf, sizeof(ebuf)) && ebuf[0]) {
            snprintf(err, err_n, "the sign-in was refused: %s", ebuf);
            return false;
        }
        if (!query_get(s, "code", code_out, code_n) || !code_out[0]) {
            snprintf(err, err_n, "the callback had no authorization code");
            return false;
        }
        if (!query_get(s, "state", state_out, state_n)) {
            snprintf(state_out, state_n, "%s", verifier ? verifier : "");
        }
        return true;
    }
    snprintf(code_out, code_n, "%s", s);
    snprintf(state_out, state_n, "%s", verifier ? verifier : "");
    return true;
}

static bool is_invalid_grant(int status, const char *body) {
    if (status >= 500 || !body || !body[0]) return false;
    jval_t *root = j_parse(body);
    jval_t *e = (root && root->type == J_OBJ) ? j_obj_get(root, "error") : NULL;
    bool match = e && ((e->type == J_STR && strcmp(e->s, "invalid_grant") == 0) ||
                       (e->type == J_OBJ && (strcmp(j_str_at(e, "code"), "invalid_grant") == 0 ||
                                             strcmp(j_str_at(e, "type"), "invalid_grant") == 0)));
    j_free(root);
    return match;
}

static void set_aside(const char *id, const char *refresh) {
    char err[256];
    if (!auth_refuse(id, refresh, err, sizeof(err))) fprintf(stderr, "auth-router: %s: %s\n", id, err);
}

static bool auth_token_call(const char *what, const jval_t *payload, char **access_out, char **refresh_out, int64_t *expires_out, bool *refused_out, char *err, size_t err_n) {
    const char *url = env_or("CREST_AUTH_TOKEN_URL", AUTH_TOKEN_URL);
    const char *hdrs[3] = {
        "Content-Type: application/json",
        "Accept: application/json",
        "User-Agent: " AUTH_AGENT
    };
    char *body = j_show(payload);
    http_resp_t resp;
    char herr[256];
    bool ok = http_request("POST", url, body, hdrs, 3, 120000, &resp, herr, sizeof(herr));
    free(body);
    if (!ok) {
        snprintf(err, err_n, "%s: %s", what, herr);
        return false;
    }
    if (refused_out) *refused_out = is_invalid_grant(resp.status, resp.body);
    if (resp.status != 200) {
        snprintf(err, err_n, "%s: HTTP %d: %s", what, resp.status, resp.body ? resp.body : "");
        http_resp_free(&resp);
        return false;
    }
    jval_t *j = j_parse(resp.body ? resp.body : "");
    http_resp_free(&resp);
    if (!j) {
        snprintf(err, err_n, "%s: invalid JSON response", what);
        return false;
    }
    const char *acc = j_str_at(j, "access_token");
    const char *ref = j_str_at(j, "refresh_token");
    int64_t secs = 0;
    if (!*acc) {
        j_free(j);
        snprintf(err, err_n, "the token reply has no access_token");
        return false;
    }
    if (!*ref) {
        j_free(j);
        snprintf(err, err_n, "the token reply has no refresh_token");
        return false;
    }
    if (!j_int_at(j, "expires_in", &secs)) {
        j_free(j);
        snprintf(err, err_n, "the token reply has no whole-number expires_in");
        return false;
    }
    *access_out = xstrdup(acc);
    *refresh_out = xstrdup(ref);
    *expires_out = now_ms() + secs * 1000;
    j_free(j);
    return true;
}

static bool order_append_cb(const str_list_t *cur, str_list_t *next, void *ctx, char *err, size_t err_n) {
    const char *name = (const char *)ctx;
    (void)err;
    (void)err_n;
    for (size_t i = 0; i < cur->len; i++) {
        if (strcmp(cur->items[i], name) != 0) str_list_push(next, cur->items[i]);
    }
    str_list_push(next, name);
    return true;
}

bool auth_complete(const login_t *current, const char *code, const char *state, const char *redirect, bool quiet, char *err, size_t err_n) {
    if (strcmp(state, current->verifier) != 0) {
        snprintf(err, err_n, "OAuth state mismatch; run crest-auth login again and use the newest link");
        return false;
    }
    jval_t *p = j_obj();
    j_obj_set(p, "grant_type", j_str("authorization_code"));
    j_obj_set(p, "client_id", j_str(AUTH_CLIENT_ID));
    j_obj_set(p, "code", j_str(code));
    j_obj_set(p, "state", j_str(state));
    j_obj_set(p, "redirect_uri", j_str(redirect));
    j_obj_set(p, "code_verifier", j_str(current->verifier));
    char what[256];
    snprintf(what, sizeof(what), "login %s", current->name);
    char *acc = NULL, *ref = NULL;
    int64_t exp = 0;
    bool ok = auth_token_call(what, p, &acc, &ref, &exp, NULL, err, err_n);
    j_free(p);
    if (!ok) return false;

    login_t done = {current->name, acc, ref, exp, ""};
    if (!auth_store_login(&done, err, err_n)) {
        free(acc);
        free(ref);
        return false;
    }
    char id[256];
    auth_id_for_login(current->name, id, sizeof(id));
    auth_forget(id, err, err_n);

    auth_order_update(order_append_cb, (void *)current->name, err, err_n);

    if (!quiet) {
        hold_list_t empty = {0};
        sb_t line;
        sb_init(&line);
        auth_line(&done, &empty, now_ms(), &line);
        printf("%s\n", line.data);
        fflush(stdout);
        sb_free(&line);
    }
    free(acc);
    free(ref);
    return true;
}

static void refresh_lock_path(const char *kind, const char *name, char *out, size_t n) {
    char hex[65];
    sha256_hex(name ? name : "", hex);
    char rel[128];
    snprintf(rel, sizeof(rel), "/refresh-%s-%s.lock", kind, hex);
    state_path(rel, out, n);
}

static void login_token_copy(login_t *out, const login_t *in) {
    out->name = xstrdup(in->name);
    out->access = xstrdup(in->access);
    out->refresh = xstrdup(in->refresh);
    out->expires = in->expires;
    out->verifier = xstrdup(in->verifier);
}

bool auth_fresh(const login_t *l, login_t *out, char *err, size_t err_n) {
    memset(out, 0, sizeof(*out));
    if (l->expires - AUTH_MARGIN_MS > now_ms()) {
        login_token_copy(out, l);
        return true;
    }

    char rlock[1088];
    refresh_lock_path("login", l->name, rlock, sizeof(rlock));
    int rfd = -1;
    if (!file_lock(rlock, &rfd, err, err_n)) return false;

    char lock_path[1088];
    state_path("/logins.lock", lock_path, sizeof(lock_path));
    int fd = -1;
    bool ok = false;
    char *refresh_tok = NULL;
    login_list_t cur = {0};
    char id[256];
    auth_id_for_login(l->name, id, sizeof(id));
    if (!file_lock(lock_path, &fd, err, err_n)) goto done;
    ok = auth_load(&cur, err, err_n);
    bool already_fresh = false;
    if (ok) {
        const login_t *found = login_find(&cur, l->name);
        if (!found) {
            snprintf(err, err_n, "login %s was removed while it waited to refresh", l->name);
            ok = false;
        } else if (found->expires - AUTH_MARGIN_MS > now_ms()) {
            login_token_copy(out, found);
            already_fresh = true;
        } else {
            bool refused = false;
            ok = auth_refused(id, found->refresh, &refused, err, err_n);
            if (ok && refused) {
                snprintf(err, err_n, "login %s needs sign-in: its refresh token was refused (invalid_grant)", l->name);
                ok = false;
            }
            if (ok) refresh_tok = xstrdup(found->refresh);
        }
    }
    login_list_free(&cur);
    file_unlock(fd);

    if (!ok || already_fresh) {
        free(refresh_tok);
        goto done;
    }

    jval_t *p = j_obj();
    j_obj_set(p, "grant_type", j_str("refresh_token"));
    j_obj_set(p, "client_id", j_str(AUTH_CLIENT_ID));
    j_obj_set(p, "refresh_token", j_str(refresh_tok));
    char what[256];
    snprintf(what, sizeof(what), "login %s refresh", l->name);
    char *acc = NULL;
    char *ref = NULL;
    int64_t exp = 0;
    bool refused = false;
    ok = auth_token_call(what, p, &acc, &ref, &exp, &refused, err, err_n);
    j_free(p);
    if (!ok && refused) set_aside(id, refresh_tok);
    free(refresh_tok);
    if (!ok) goto done;

    fd = -1;
    if (!file_lock(lock_path, &fd, err, err_n)) {
        free(acc);
        free(ref);
        ok = false;
        goto done;
    }

    ok = auth_load(&cur, err, err_n);
    if (ok) {
        login_t *found = (login_t *)login_find(&cur, l->name);
        if (!found) {
            snprintf(err, err_n, "login %s was removed while refreshing", l->name);
            free(acc);
            free(ref);
            ok = false;
        } else {
            free(found->access);
            free(found->refresh);
            found->access = acc;
            found->refresh = ref;
            found->expires = exp;
            ok = auth_save(&cur, err, err_n);
            if (ok) login_token_copy(out, found);
        }
    } else {
        free(acc);
        free(ref);
    }
    login_list_free(&cur);
    file_unlock(fd);
done:
    file_unlock(rfd);
    return ok;
}

bool auth_login_interactive(const char *name, char *err, size_t err_n) {
    if (!auth_valid_name(name, err, err_n)) return false;
    bool is_l = false;
    if (!auth_is_login(name, &is_l, err, err_n)) return false;
    if (!is_l) {
        jval_t *e = NULL;
        if (!ak_get(name, &e, err, err_n)) return false;
        if (e) {
            j_free(e);
            snprintf(err, err_n, "a provider credential already uses %s", name);
            return false;
        }
    }
    char verifier[64];
    random_b64url(32, verifier);
    uint8_t dig[32];
    sha256_bytes((const uint8_t *)verifier, strlen(verifier), dig);
    char challenge[64];
    base64url_encode(dig, 32, challenge);

    int port = 53692;
    const char *penv = getenv("CREST_AUTH_PORT");
    if (penv && *penv) {
        int64_t pv = 0;
        if (str_to_i64(penv, &pv) && pv >= 0 && pv <= 65535) port = (int)pv;
    }

    int sock = -1, bound_port = 0;
    char lerr[256];
    if (!callback_open("127.0.0.1", port, &sock, &bound_port, lerr, sizeof(lerr))) {
        login_list_t cur = {0};
        login_t save = {(char *)name, "", "", 0, verifier};
        if (auth_load(&cur, err, err_n)) {
            const login_t *found = login_find(&cur, name);
            if (found) {
                save = *found;
                save.verifier = verifier;
            }
        }
        bool ok = auth_store_login(&save, err, err_n);
        login_list_free(&cur);
        if (!ok) return false;
        sb_t link;
        sb_init(&link);
        auth_link(AUTH_COPY_REDIRECT, challenge, verifier, &link);
        printf("The browser cannot call back here (%s), so sign in by copying the code instead.\n", lerr);
        printf("%s\n", link.data);
        printf("Open the link, sign in, then run: crest-auth login %s CODE\n", name);
        fflush(stdout);
        sb_free(&link);
        return true;
    }

    char redirect[128];
    snprintf(redirect, sizeof(redirect), "http://localhost:%d%s", bound_port, AUTH_CALLBACK_PATH);
    sb_t link;
    sb_init(&link);
    auth_link(redirect, challenge, verifier, &link);
    printf("%s\n", link.data);
    printf("Open the link to sign in. If the browser is on another machine, paste the address it ends on here.\n");
    fflush(stdout);
    sb_free(&link);

    char query[4096];
    bool from_stdin = false, timed_out = false;
    bool ok = callback_wait(sock, AUTH_CALLBACK_PATH, AUTH_PAGE, AUTH_WAIT_MS, true,
                            query, sizeof(query), &from_stdin, &timed_out, err, err_n);
    close(sock);
    if (!ok) return false;
    if (timed_out) {
        snprintf(err, err_n, "nothing arrived in %d minutes; run crest-auth login %s again",
                 (int)(AUTH_WAIT_MS / 60000), name);
        return false;
    }
    char code[512], state[512];
    if (!auth_code_parse(query, verifier, code, sizeof(code), state, sizeof(state), err, err_n)) {
        return false;
    }
    login_t blank = {(char *)name, "", "", 0, verifier};
    return auth_complete(&blank, code, state, redirect, false, err, err_n);
}

bool oa_load(const char *name, oa_tok_t *out, bool *found, char *err, size_t err_n) {
    memset(out, 0, sizeof(*out));
    *found = false;
    jval_t *entry = NULL;
    if (!ak_get(name, &entry, err, err_n)) return false;
    if (!entry) return true;
    if (strcmp(j_str_at(entry, "type"), "oauth") != 0) {
        j_free(entry);
        return true;
    }
    out->access = xstrdup(j_str_at(entry, "access"));
    out->refresh = xstrdup(j_str_at(entry, "refresh"));
    j_int_at(entry, "expires", &out->expires);
    out->extra = j_obj();
    jval_t *nested = j_obj_get(entry, "extra");
    if (nested && nested->type == J_OBJ) {
        for (size_t i = 0; i < nested->obj_len; i++) {
            const char *k = nested->obj[i].key;
            if (k && k[0]) j_obj_set(out->extra, k, j_clone(nested->obj[i].val));
        }
    }
    for (size_t i = 0; i < entry->obj_len; i++) {
        const char *k = entry->obj[i].key;
        if (strcmp(k, "type") == 0 || strcmp(k, "provider") == 0 ||
            strcmp(k, "access") == 0 || strcmp(k, "refresh") == 0 ||
            strcmp(k, "expires") == 0 || strcmp(k, "extra") == 0) {
            continue;
        }
        if (entry->obj[i].val->type == J_STR && !j_obj_get(out->extra, k)) {
            j_obj_set(out->extra, k, j_str(entry->obj[i].val->s));
        }
    }
    j_free(entry);
    *found = true;
    return true;
}

bool oa_save_named(const char *provider, const char *name, const oa_tok_t *t, char *err, size_t err_n) {
    jval_t *e = j_obj();
    j_obj_set(e, "provider", j_str(provider));
    j_obj_set(e, "type", j_str("oauth"));
    j_obj_set(e, "access", j_str(t->access));
    j_obj_set(e, "refresh", j_str(t->refresh));
    j_obj_set(e, "expires", j_int(t->expires));
    if (t->extra && t->extra->type == J_OBJ && t->extra->obj_len > 0) {
        j_obj_set(e, "extra", j_clone(t->extra));
    }
    return ak_put(name, e, err, err_n);
}

int64_t oa_margin_ms(const char *provider) {
    return (provider && strcmp(provider, "stencil") == 0) ? STENCIL_MARGIN_MS : 60000;
}

bool oa_fresh(const oa_tok_t *t, int64_t now) {
    return t->access && t->access[0] && (t->expires == 0 || (t->expires - 60000) > now);
}

static const char *stencil_client_id(void) {
    return env_or("STENCIL_CLIENT_ID", "omp");
}

static void stencil_url(const char *path, sb_t *out) {
    const char *base = env_or("STENCIL_AUTH_URL", "https://auth.stencil.so");
    size_t n = strlen(base);
    while (n > 0 && base[n - 1] == '/') n--;
    sb_putn(out, base, n);
    sb_puts(out, path);
}

static bool stencil_is_invalid_scope(int status, const char *body) {
    if (status != 400 || !body || !*body) return false;
    jval_t *ej = j_parse(body);
    bool match = false;
    if (ej && ej->type == J_OBJ) {
        match = strcmp(j_str_at(ej, "error"), "invalid_scope") == 0;
    } else {
        match = strstr(body, "invalid_scope") != NULL;
    }
    j_free(ej);
    return match;
}

static const char *device_url_for(const char *provider) {
    if (strcmp(provider, "xai") == 0) return env_or("XAI_OAUTH_DEVICE_URL", "https://auth.x.ai/oauth/device/code");
    if (strcmp(provider, "kimi-coding") == 0) return env_or("KIMI_OAUTH_DEVICE_URL", "https://auth.kimi.com/api/oauth/device_authorization");
    if (strcmp(provider, "github-copilot") == 0) return env_or("COPILOT_OAUTH_DEVICE_URL", "https://github.com/login/device/code");
    if (strcmp(provider, "meta") == 0) return env_or("META_OAUTH_DEVICE_URL", "https://auth.meta.com/oauth/device/code");
    if (strcmp(provider, "qwen-oauth") == 0) return env_or("QWEN_OAUTH_DEVICE_URL", "https://chat.qwen.ai/api/v1/oauth2/device/code");
    if (strcmp(provider, "nous") == 0) return env_or("NOUS_OAUTH_DEVICE_URL", "https://portal.nousresearch.com/api/oauth/device");
    if (strcmp(provider, "minimax") == 0) return env_or("MINIMAX_OAUTH_DEVICE_URL", "https://api.minimax.io/oauth/code");
    return "";
}

static const char *token_url_for(const char *provider) {
    if (strcmp(provider, "xai") == 0) return env_or("XAI_OAUTH_TOKEN_URL", "https://auth.x.ai/oauth/token");
    if (strcmp(provider, "kimi-coding") == 0) return env_or("KIMI_OAUTH_TOKEN_URL", "https://auth.kimi.com/api/oauth/token");
    if (strcmp(provider, "github-copilot") == 0) return env_or("COPILOT_OAUTH_TOKEN_URL", "https://github.com/login/oauth/access_token");
    if (strcmp(provider, "meta") == 0) return env_or("META_OAUTH_TOKEN_URL", "https://auth.meta.com/oauth/token");
    if (strcmp(provider, "qwen-oauth") == 0) return env_or("QWEN_OAUTH_TOKEN_URL", "https://chat.qwen.ai/api/v1/oauth2/token");
    if (strcmp(provider, "nous") == 0) return env_or("NOUS_OAUTH_TOKEN_URL", "https://portal.nousresearch.com/api/oauth/token");
    if (strcmp(provider, "minimax") == 0) return env_or("MINIMAX_OAUTH_TOKEN_URL", "https://api.minimax.io/oauth/token");
    if (strcmp(provider, "openai-codex") == 0) return env_or("CODEX_OAUTH_TOKEN_URL", "https://auth.openai.com/oauth/token");
    if (strcmp(provider, "google-gemini-cli") == 0 || strcmp(provider, "google-antigravity") == 0)
        return env_or("GOOGLE_OAUTH_TOKEN_URL", "https://oauth2.googleapis.com/token");
    if (strcmp(provider, "cursor") == 0) return env_or("CURSOR_OAUTH_TOKEN_URL", "https://api2.cursor.sh/oauth/token");
    return "";
}

static const char *client_id_for(const char *provider) {
    if (strcmp(provider, "xai") == 0) return "xai-cli";
    if (strcmp(provider, "kimi-coding") == 0) return "17e5f671-d194-4dfb-9706-5516cb48c098";
    if (strcmp(provider, "github-copilot") == 0) return "Iv1.b507a08c87ecfe98";
    if (strcmp(provider, "qwen-oauth") == 0) return "f0304373b74a44d2b584a3fb70ca9e56";
    if (strcmp(provider, "openai-codex") == 0) return "app_EMoamEEZ73f0CkXaXp7hrann";
    if (strcmp(provider, "cursor") == 0) return CURSOR_CLIENT_ID;
    return provider;
}

static int b64url_val(char c) {
    if (c >= 'A' && c <= 'Z') return c - 'A';
    if (c >= 'a' && c <= 'z') return c - 'a' + 26;
    if (c >= '0' && c <= '9') return c - '0' + 52;
    if (c == '-' || c == '+') return 62;
    if (c == '_' || c == '/') return 63;
    return -1;
}

jval_t *jwt_claims(const char *token) {
    const char *a = token ? strchr(token, '.') : NULL;
    const char *b = a ? strchr(a + 1, '.') : NULL;
    if (!b || strchr(b + 1, '.')) return NULL;
    size_t n = (size_t)(b - (a + 1));
    char *raw = malloc(n + 1);
    if (!raw) abort();
    size_t len = 0;
    uint32_t acc = 0;
    int bits = 0;
    for (const char *p = a + 1; p < b; p++) {
        if (*p == '=') break;
        int v = b64url_val(*p);
        if (v < 0) {
            free(raw);
            return NULL;
        }
        acc = (acc << 6) | (uint32_t)v;
        bits += 6;
        if (bits >= 8) {
            bits -= 8;
            raw[len++] = (char)((acc >> bits) & 0xff);
        }
    }
    raw[len] = '\0';
    jval_t *j = j_parse(raw);
    free(raw);
    return j;
}

static int64_t cursor_expiry(const char *token) {
    int64_t fallback = now_ms() + 3600 * 1000;
    jval_t *j = jwt_claims(token);
    jval_t *exp = j && j->type == J_OBJ ? j_obj_get(j, "exp") : NULL;
    int64_t out = fallback;
    if (exp && exp->type == J_INT && exp->i >= 0 && exp->i <= 253402300799LL) {
        out = exp->i * 1000 - 5 * 60 * 1000;
    } else if (exp && exp->type == J_NUM && exp->d >= 0 && exp->d <= 253402300799.0) {
        out = (int64_t)(exp->d * 1000) - 5 * 60 * 1000;
    }
    j_free(j);
    return out;
}

bool oa_freshen_at(const char *name, const oa_tok_t *stored, int64_t at_ms, oa_tok_t *out, char *err, size_t err_n) {
    memset(out, 0, sizeof(*out));
    if (stored->access && stored->access[0] && (stored->expires == 0 || stored->expires > at_ms)) {
        out->access = xstrdup(stored->access);
        out->refresh = xstrdup(stored->refresh);
        out->expires = stored->expires;
        out->extra = j_clone(stored->extra);
        return true;
    }

    char rlock[1088];
    refresh_lock_path("oauth", name, rlock, sizeof(rlock));
    int rfd = -1;
    if (!file_lock(rlock, &rfd, err, err_n)) return false;

    bool result = false;
    oa_tok_t cur = {0};
    bool found = false;
    if (!oa_load(name, &cur, &found, err, err_n)) goto done;
    if (!found) {
        snprintf(err, err_n, "OAuth login %s was removed while waiting to refresh", name);
        goto done;
    }
    if (cur.access && cur.access[0] && (cur.expires == 0 || cur.expires > at_ms)) {
        *out = cur;
        memset(&cur, 0, sizeof(cur));
        result = true;
        goto done;
    }
    if (!cur.refresh || !cur.refresh[0]) {
        snprintf(err, err_n, "OAuth login %s has expired and has no refresh token", name);
        goto done;
    }

    jval_t *entry = NULL;
    if (!ak_get(name, &entry, err, err_n)) goto done;
    const char *prov = entry ? ak_provider(name, entry) : name;
    char prov_copy[128];
    snprintf(prov_copy, sizeof(prov_copy), "%s", prov);
    j_free(entry);
    char id[256];
    auth_credential_id(prov_copy, name, id, sizeof(id));
    bool refused = false;
    if (!auth_refused(id, cur.refresh, &refused, err, err_n)) goto done;
    if (refused) {
        snprintf(err, err_n, "%s needs sign-in: its refresh token was refused (invalid_grant)", name);
        goto done;
    }

    bool is_stencil = strcmp(prov_copy, "stencil") == 0;
    bool is_cursor = strcmp(prov_copy, "cursor") == 0;
    sb_t turl_sb;
    sb_init(&turl_sb);
    const char *turl = token_url_for(prov_copy);
    if (is_stencil) {
        stencil_url("/oauth/token", &turl_sb);
        turl = turl_sb.data;
    }
    if (!*turl) {
        sb_free(&turl_sb);
        snprintf(err, err_n, "%s: token refresh URL not configured", prov_copy);
        goto done;
    }
    sb_t form;
    sb_init(&form);
    if (is_cursor) {
        jval_t *pb = j_obj();
        j_obj_set(pb, "grant_type", j_str("refresh_token"));
        j_obj_set(pb, "client_id", j_str(CURSOR_CLIENT_ID));
        j_obj_set(pb, "refresh_token", j_str(cur.refresh));
        j_emit(pb, &form);
        j_free(pb);
    } else if (is_stencil) {
        sb_puts(&form, "grant_type=refresh_token&refresh_token=");
        url_encode(cur.refresh, &form);
        sb_puts(&form, "&client_id=");
        url_encode(stencil_client_id(), &form);
        sb_puts(&form, "&scope=");
        url_encode(STENCIL_SCOPE, &form);
    } else {
        sb_puts(&form, "grant_type=refresh_token&client_id=");
        url_encode(client_id_for(prov_copy), &form);
        sb_puts(&form, "&refresh_token=");
        url_encode(cur.refresh, &form);
    }

    const char *hdrs[2] = {
        is_cursor ? "Content-Type: application/json" : "Content-Type: application/x-www-form-urlencoded",
        "Accept: application/json"
    };
    http_resp_t resp;
    char herr[256];
    bool got = http_request("POST", turl, form.data, hdrs, 2, 120000, &resp, herr, sizeof(herr));
    if (got && is_stencil && stencil_is_invalid_scope(resp.status, resp.body)) {
        http_resp_free(&resp);
        sb_free(&form);
        sb_init(&form);
        sb_puts(&form, "grant_type=refresh_token&refresh_token=");
        url_encode(cur.refresh, &form);
        sb_puts(&form, "&client_id=");
        url_encode(stencil_client_id(), &form);
        got = http_request("POST", turl, form.data, hdrs, 2, 120000, &resp, herr, sizeof(herr));
    }
    sb_free(&form);
    sb_free(&turl_sb);
    if (!got) {
        snprintf(err, err_n, "%s refresh: %s", name, herr);
        goto done;
    }
    if (is_invalid_grant(resp.status, resp.body)) set_aside(id, cur.refresh);
    if (is_cursor ? (resp.status < 200 || resp.status > 299) : resp.status != 200) {
        snprintf(err, err_n, "%s refresh: HTTP %d: %s", name, resp.status, resp.body ? resp.body : "");
        http_resp_free(&resp);
        goto done;
    }
    jval_t *j = j_parse(resp.body ? resp.body : "");
    http_resp_free(&resp);
    if (!j) {
        snprintf(err, err_n, "%s refresh: invalid JSON", name);
        goto done;
    }
    jval_t *logout = is_cursor ? j_obj_get(j, "shouldLogout") : NULL;
    if (logout && logout->type == J_BOOL && logout->b) {
        j_free(j);
        set_aside(id, cur.refresh);
        snprintf(err, err_n, "%s refresh: invalid_grant: Cursor ended this session; run auth-router login %s again", name, name);
        goto done;
    }
    const char *acc = j_str_at(j, "access_token");
    const char *ref = j_str_at(j, "refresh_token");
    int64_t secs = 3600;
    j_int_at(j, "expires_in", &secs);
    if (!*acc) {
        j_free(j);
        snprintf(err, err_n, "%s refresh: missing access_token", name);
        goto done;
    }
    out->access = xstrdup(acc);
    out->refresh = xstrdup(*ref ? ref : cur.refresh);
    out->expires = is_cursor ? cursor_expiry(acc) : now_ms() + secs * 1000;
    out->extra = j_clone(cur.extra);
    j_free(j);
    result = oa_save_named(prov_copy, name, out, err, err_n);
    if (!result) oa_tok_free(out);
done:
    oa_tok_free(&cur);
    file_unlock(rfd);
    return result;
}
static bool flows_read(jval_t **out, char *err, size_t err_n) {
    char path[1024];
    state_path("/flows.json", path, sizeof(path));
    char *text = NULL;
    bool nf = false;
    if (!file_read(path, &text, NULL, &nf)) {
        if (nf) {
            *out = j_obj();
            return true;
        }
        snprintf(err, err_n, "/flows.json: read failed");
        return false;
    }
    jval_t *j = j_parse(text);
    free(text);
    if (!j || j->type != J_OBJ) {
        j_free(j);
        *out = j_obj();
        return true;
    }
    *out = j;
    return true;
}

static bool flows_write(const jval_t *obj, char *err, size_t err_n) {
    char path[1024];
    state_path("/flows.json", path, sizeof(path));
    sb_t sb;
    sb_init(&sb);
    j_emit(obj, &sb);
    sb_putc(&sb, '\n');
    bool ok = file_write_0600(path, sb.data, sb.len);
    sb_free(&sb);
    if (!ok) snprintf(err, err_n, "/flows.json: write failed");
    return ok;
}

static bool cursor_flow_start(const char *name, oa_dev_t *out, char *err, size_t err_n) {
    uint8_t vb[96];
    uint8_t ub[16];
    if (!random_bytes(vb, sizeof(vb)) || !random_bytes(ub, sizeof(ub))) {
        snprintf(err, err_n, "cursor: no randomness available");
        return false;
    }
    char verifier[160];
    base64url_encode(vb, sizeof(vb), verifier);
    uint8_t dig[32];
    sha256_bytes((const uint8_t *)verifier, strlen(verifier), dig);
    char challenge[64];
    base64url_encode(dig, 32, challenge);
    ub[6] = (uint8_t)((ub[6] & 0x0f) | 0x40);
    ub[8] = (uint8_t)((ub[8] & 0x3f) | 0x80);
    char uuid[37];
    snprintf(uuid, sizeof(uuid),
             "%02x%02x%02x%02x-%02x%02x-%02x%02x-%02x%02x-%02x%02x%02x%02x%02x%02x",
             ub[0], ub[1], ub[2], ub[3], ub[4], ub[5], ub[6], ub[7],
             ub[8], ub[9], ub[10], ub[11], ub[12], ub[13], ub[14], ub[15]);

    sb_t link;
    sb_init(&link);
    sb_puts(&link, env_or("CURSOR_LOGIN_URL", "https://cursor.com/loginDeepControl"));
    sb_puts(&link, "?challenge=");
    url_encode(challenge, &link);
    sb_puts(&link, "&uuid=");
    url_encode(uuid, &link);
    sb_puts(&link, "&mode=login&redirectTarget=cli");
    if (link.len >= sizeof(out->url)) {
        sb_free(&link);
        snprintf(err, err_n, "cursor: sign-in URL too long");
        return false;
    }
    snprintf(out->url, sizeof(out->url), "%s", link.data);
    sb_free(&link);
    snprintf(out->code, sizeof(out->code), "%s", uuid);
    out->interval = 1;
    out->expires = 0;

    jval_t *flows = NULL;
    if (!flows_read(&flows, err, err_n)) return false;
    jval_t *f = j_obj();
    j_obj_set(f, "provider", j_str("cursor"));
    j_obj_set(f, "code", j_str(uuid));
    j_obj_set(f, "verifier", j_str(verifier));
    j_obj_set(f, "url", j_str(out->url));
    j_obj_set(f, "delay_ms", j_int(CURSOR_POLL_BASE_MS));
    j_obj_set(f, "attempts", j_int(0));
    j_obj_set(f, "errors", j_int(0));
    j_obj_set(flows, name, f);
    bool ok = flows_write(flows, err, err_n);
    j_free(flows);
    return ok;
}

static void cursor_flow_drop(jval_t *flows, const char *name, char *err, size_t err_n) {
    j_obj_del(flows, name);
    flows_write(flows, err, err_n);
    j_free(flows);
}

static int cursor_flow_poll(jval_t *flows, jval_t *f, const char *name, int64_t *delay_out, char *err, size_t err_n) {
    char uuid[64], verifier[160];
    snprintf(uuid, sizeof(uuid), "%s", j_str_at(f, "code"));
    snprintf(verifier, sizeof(verifier), "%s", j_str_at(f, "verifier"));
    int64_t delay = CURSOR_POLL_BASE_MS, attempts = 0, errors = 0;
    j_int_at(f, "delay_ms", &delay);
    j_int_at(f, "attempts", &attempts);
    j_int_at(f, "errors", &errors);
    if (attempts >= CURSOR_POLL_MAX_ATTEMPTS) {
        cursor_flow_drop(flows, name, err, err_n);
        snprintf(err, err_n, "Cursor sign-in for %s timed out", name);
        return -1;
    }

    sb_t url;
    sb_init(&url);
    sb_puts(&url, env_or("CURSOR_POLL_URL", "https://api2.cursor.sh/auth/poll"));
    sb_puts(&url, "?uuid=");
    url_encode(uuid, &url);
    sb_puts(&url, "&verifier=");
    url_encode(verifier, &url);
    const char *hdrs[1] = {"Accept: application/json"};
    http_resp_t resp;
    char herr[256];
    bool ok = http_request("GET", url.data, NULL, hdrs, 1, 30000, &resp, herr, sizeof(herr));
    sb_free(&url);
    attempts++;

    if (ok && resp.status == 404) {
        http_resp_free(&resp);
        errors = 0;
        delay = delay * 6 / 5;
        if (delay > CURSOR_POLL_MAX_MS) delay = CURSOR_POLL_MAX_MS;
    } else {
        jval_t *j = NULL;
        if (ok) {
            if (resp.status >= 200 && resp.status <= 299) j = j_parse(resp.body ? resp.body : "");
            if (!j || !*j_str_at(j, "accessToken")) {
                snprintf(herr, sizeof(herr), "HTTP %d", resp.status);
            }
            http_resp_free(&resp);
        }
        if (j && *j_str_at(j, "accessToken")) {
            oa_tok_t tok = {0};
            tok.access = xstrdup(j_str_at(j, "accessToken"));
            tok.refresh = xstrdup(j_str_at(j, "refreshToken"));
            tok.expires = cursor_expiry(tok.access);
            tok.extra = j_obj();
            j_free(j);
            bool saved = oa_save_named("cursor", name, &tok, err, err_n);
            oa_tok_free(&tok);
            cursor_flow_drop(flows, name, err, err_n);
            return saved ? 1 : -1;
        }
        j_free(j);
        errors++;
        if (errors >= CURSOR_POLL_MAX_ERRORS) {
            cursor_flow_drop(flows, name, err, err_n);
            snprintf(err, err_n, "too many consecutive errors during Cursor sign-in polling (last: %s)", herr);
            return -1;
        }
    }

    j_obj_set(f, "delay_ms", j_int(delay));
    j_obj_set(f, "attempts", j_int(attempts));
    j_obj_set(f, "errors", j_int(errors));
    bool wrote = flows_write(flows, err, err_n);
    j_free(flows);
    *delay_out = delay;
    return wrote ? 0 : -1;
}

bool oa_flow_start_named(const char *provider, const char *name, oa_dev_t *out, char *err, size_t err_n) {
    memset(out, 0, sizeof(*out));
    if (strcmp(provider, "cursor") == 0) return cursor_flow_start(name, out, err, err_n);
    const char *durl = device_url_for(provider);
    if (!*durl) {
        snprintf(err, err_n, "%s: no frontend sign-in flow yet; run crest-auth login %s", provider, provider);
        return false;
    }
    sb_t form;
    sb_init(&form);
    sb_puts(&form, "client_id=");
    url_encode(client_id_for(provider), &form);
    const char *hdrs[2] = {
        "Content-Type: application/x-www-form-urlencoded",
        "Accept: application/json"
    };
    http_resp_t resp;
    char herr[256];
    bool ok = http_request("POST", durl, form.data, hdrs, 2, 120000, &resp, herr, sizeof(herr));
    sb_free(&form);
    if (!ok) {
        snprintf(err, err_n, "%s: %s", provider, herr);
        return false;
    }
    if (resp.status != 200) {
        snprintf(err, err_n, "%s: HTTP %d: %s", provider, resp.status, resp.body ? resp.body : "");
        http_resp_free(&resp);
        return false;
    }
    jval_t *j = j_parse(resp.body ? resp.body : "");
    http_resp_free(&resp);
    if (!j) {
        snprintf(err, err_n, "%s: invalid JSON from device endpoint", provider);
        return false;
    }
    const char *dc = j_str_at(j, "device_code");
    const char *uc = j_str_at(j, "user_code");
    const char *uri = j_str_at(j, "verification_uri_complete");
    if (!*uri) uri = j_str_at(j, "verification_uri");
    int64_t interval = 5, exp_in = 600;
    j_int_at(j, "interval", &interval);
    j_int_at(j, "expires_in", &exp_in);
    snprintf(out->code, sizeof(out->code), "%s", dc);
    snprintf(out->user, sizeof(out->user), "%s", uc);
    snprintf(out->url, sizeof(out->url), "%s", uri);
    out->interval = interval > 0 ? interval : 5;
    out->expires = now_ms() + exp_in * 1000;
    j_free(j);

    jval_t *flows = NULL;
    if (!flows_read(&flows, err, err_n)) return false;
    jval_t *f = j_obj();
    j_obj_set(f, "provider", j_str(provider));
    j_obj_set(f, "code", j_str(out->code));
    j_obj_set(f, "user", j_str(out->user));
    j_obj_set(f, "url", j_str(out->url));
    j_obj_set(f, "interval", j_int(out->interval));
    j_obj_set(f, "expires", j_int(out->expires));
    j_obj_set(flows, name, f);
    ok = flows_write(flows, err, err_n);
    j_free(flows);
    return ok;
}

int oa_flow_poll(const char *name, int64_t *interval_out, char *err, size_t err_n) {
    *interval_out = 5000;
    jval_t *flows = NULL;
    if (!flows_read(&flows, err, err_n)) return -1;
    jval_t *f = j_obj_get(flows, name);
    if (!f) {
        j_free(flows);
        snprintf(err, err_n, "no pending sign-in for %s", name);
        return -1;
    }
    char prov[128], dcode[256];
    snprintf(prov, sizeof(prov), "%s", j_str_at(f, "provider"));
    if (strcmp(prov, "cursor") == 0) return cursor_flow_poll(flows, f, name, interval_out, err, err_n);
    snprintf(dcode, sizeof(dcode), "%s", j_str_at(f, "code"));
    int64_t interval = 5, expires = 0;
    j_int_at(f, "interval", &interval);
    j_int_at(f, "expires", &expires);
    if (expires > 0 && now_ms() > expires) {
        j_obj_del(flows, name);
        flows_write(flows, err, err_n);
        j_free(flows);
        snprintf(err, err_n, "sign-in for %s expired", name);
        return -1;
    }

    const char *turl = token_url_for(prov);
    sb_t form;
    sb_init(&form);
    sb_puts(&form, "grant_type=urn%3Aietf%3Aparams%3Aoauth%3Agrant-type%3Adevice_code&client_id=");
    url_encode(client_id_for(prov), &form);
    sb_puts(&form, "&device_code=");
    url_encode(dcode, &form);
    const char *hdrs[2] = {
        "Content-Type: application/x-www-form-urlencoded",
        "Accept: application/json"
    };
    http_resp_t resp;
    char herr[256];
    bool ok = http_request("POST", turl, form.data, hdrs, 2, 120000, &resp, herr, sizeof(herr));
    sb_free(&form);
    if (!ok) {
        j_free(flows);
        snprintf(err, err_n, "%s", herr);
        return -1;
    }
    jval_t *j = j_parse(resp.body ? resp.body : "");
    int status = resp.status;
    http_resp_free(&resp);
    if (!j) {
        j_free(flows);
        snprintf(err, err_n, "HTTP %d: invalid JSON", status);
        return -1;
    }
    const char *ec = j_str_at(j, "error");
    if (strcmp(ec, "authorization_pending") == 0) {
        *interval_out = interval * 1000;
        j_free(j);
        j_free(flows);
        return 0;
    }
    if (strcmp(ec, "slow_down") == 0) {
        interval += 5;
        j_obj_set(f, "interval", j_int(interval));
        flows_write(flows, err, err_n);
        *interval_out = interval * 1000;
        j_free(j);
        j_free(flows);
        return 0;
    }
    if (*ec || status != 200) {
        snprintf(err, err_n, "%s", *ec ? ec : "token poll failed");
        j_obj_del(flows, name);
        flows_write(flows, err, err_n);
        j_free(j);
        j_free(flows);
        return -1;
    }
    oa_tok_t tok = {0};
    tok.access = xstrdup(j_str_at(j, "access_token"));
    tok.refresh = xstrdup(j_str_at(j, "refresh_token"));
    int64_t secs = 3600;
    j_int_at(j, "expires_in", &secs);
    tok.expires = now_ms() + secs * 1000;
    tok.extra = j_obj();
    j_free(j);

    ok = oa_save_named(prov, name, &tok, err, err_n);
    oa_tok_free(&tok);
    j_obj_del(flows, name);
    flows_write(flows, err, err_n);
    j_free(flows);
    return ok ? 1 : -1;
}

static bool parse_loopback_redirect(const char *uri, char *host, size_t host_n, int *port, char *path, size_t path_n) {
    if (!uri || strncmp(uri, "http://", 7) != 0) return false;
    const char *p = uri + 7;
    const char *slash = strchr(p, '/');
    const char *end = slash ? slash : p + strlen(p);
    const char *colon = memchr(p, ':', (size_t)(end - p));
    if (!colon) return false;
    size_t hlen = (size_t)(colon - p);
    if (hlen == 0 || hlen >= host_n) return false;
    memcpy(host, p, hlen);
    host[hlen] = '\0';
    char pbuf[16];
    size_t plen = (size_t)(end - (colon + 1));
    if (plen == 0 || plen >= sizeof(pbuf)) return false;
    memcpy(pbuf, colon + 1, plen);
    pbuf[plen] = '\0';
    int64_t pv = 0;
    if (!str_to_i64(pbuf, &pv) || pv < 0 || pv > 65535) return false;
    *port = (int)pv;
    snprintf(path, path_n, "%s", (slash && *slash) ? slash : "/");
    return true;
}

static bool stencil_parse_callback(const char *heard, const char *expect_state, char *code_out, size_t code_n, char *err, size_t err_n) {
    char buf[4096];
    snprintf(buf, sizeof(buf), "%s", heard ? heard : "");
    char *s = str_trim(buf);
    if (!*s) {
        snprintf(err, err_n, "stencil: callback had no authorization code");
        return false;
    }
    char *q = strchr(s, '?');
    if (q) s = q + 1;
    char *hash = strchr(s, '#');
    if (hash) *hash = '\0';
    char ebuf[256];
    if (query_get(s, "error", ebuf, sizeof(ebuf)) && ebuf[0]) {
        char desc[256];
        if (query_get(s, "error_description", desc, sizeof(desc)) && desc[0]) {
            snprintf(err, err_n, "stencil: sign-in refused: %s (%s)", ebuf, desc);
        } else {
            snprintf(err, err_n, "stencil: sign-in refused: %s", ebuf);
        }
        return false;
    }
    if (!query_get(s, "code", code_out, code_n) || !code_out[0]) {
        snprintf(err, err_n, "stencil: callback had no authorization code");
        return false;
    }
    char state[256];
    if (!query_get(s, "state", state, sizeof(state)) || !state[0]) {
        snprintf(err, err_n, "stencil: callback missing OAuth state");
        return false;
    }
    if (strcmp(state, expect_state) != 0) {
        snprintf(err, err_n, "stencil: OAuth state mismatch");
        return false;
    }
    return true;
}

static void stencil_fetch_userinfo(const char *access, jval_t *extra) {
    if (!access || !*access || !extra) return;
    sb_t url;
    sb_init(&url);
    stencil_url("/oauth/userinfo", &url);
    sb_t auth;
    sb_init(&auth);
    sb_puts(&auth, "Authorization: Bearer ");
    sb_puts(&auth, access);
    const char *hdrs[2] = {auth.data, "Accept: application/json"};
    http_resp_t resp;
    char herr[256];
    if (http_request("GET", url.data, NULL, hdrs, 2, 10000, &resp, herr, sizeof(herr))) {
        if (resp.status == 200 && resp.body) {
            jval_t *j = j_parse(resp.body);
            if (j && j->type == J_OBJ) {
                const char *email = j_str_at(j, "email");
                const char *sub = j_str_at(j, "sub");
                if (email[0]) j_obj_set(extra, "email", j_str(email));
                if (sub[0]) j_obj_set(extra, "account_id", j_str(sub));
            }
            j_free(j);
        }
        http_resp_free(&resp);
    }
    sb_free(&auth);
    sb_free(&url);
    if (!j_str_at(extra, "account_id")[0]) {
        jval_t *claims = jwt_claims(access);
        if (claims && claims->type == J_OBJ) {
            const char *sub = j_str_at(claims, "sub");
            if (sub[0]) j_obj_set(extra, "account_id", j_str(sub));
        }
        j_free(claims);
    }
}

static bool stencil_login_interactive(const char *name, char *err, size_t err_n) {
    if (!auth_valid_name(name, err, err_n)) return false;
    bool is_l = false;
    if (!auth_is_login(name, &is_l, err, err_n)) return false;
    if (is_l) {
        snprintf(err, err_n, "a login already uses %s", name);
        return false;
    }
    jval_t *existing = NULL;
    if (!ak_get(name, &existing, err, err_n)) return false;
    if (existing) {
        bool same = strcmp(j_str_at(existing, "type"), "oauth") == 0 &&
                    strcmp(ak_provider(name, existing), "stencil") == 0;
        j_free(existing);
        if (!same) {
            snprintf(err, err_n, "a provider credential already uses %s", name);
            return false;
        }
    }

    uint8_t sb[16];
    if (!random_bytes(sb, sizeof(sb))) {
        snprintf(err, err_n, "stencil: no randomness available");
        return false;
    }
    char state[33];
    for (size_t i = 0; i < sizeof(sb); i++) {
        snprintf(state + i * 2, 3, "%02x", sb[i]);
    }
    char verifier[64];
    random_b64url(32, verifier);
    uint8_t dig[32];
    sha256_bytes((const uint8_t *)verifier, strlen(verifier), dig);
    char challenge[64];
    base64url_encode(dig, 32, challenge);

    char host[64];
    char cb_path[256];
    int port = STENCIL_CALLBACK_PORT;
    const char *redir_env = getenv("STENCIL_REDIRECT_URI");
    bool has_env_redir = redir_env && redir_env[0];
    if (has_env_redir) {
        if (!parse_loopback_redirect(redir_env, host, sizeof(host), &port, cb_path, sizeof(cb_path))) {
            snprintf(err, err_n, "stencil: invalid STENCIL_REDIRECT_URI: %s", redir_env);
            return false;
        }
    } else {
        snprintf(host, sizeof(host), "127.0.0.1");
        snprintf(cb_path, sizeof(cb_path), "%s", STENCIL_CALLBACK_PATH);
    }

    int sock = -1, bound_port = 0;
    char lerr[256];
    if (!callback_open(host, port, &sock, &bound_port, lerr, sizeof(lerr))) {
        if (has_env_redir || port == 0 ||
            !callback_open(host, 0, &sock, &bound_port, lerr, sizeof(lerr))) {
            snprintf(err, err_n, "stencil: %s", lerr);
            return false;
        }
    }

    char redirect[384];
    if (has_env_redir && port != 0) {
        snprintf(redirect, sizeof(redirect), "%s", redir_env);
    } else {
        snprintf(redirect, sizeof(redirect), "http://%s:%d%s", host, bound_port, cb_path);
    }

    const char *cid = stencil_client_id();
    sb_t link;
    sb_init(&link);
    stencil_url("/oauth/authorize", &link);
    sb_puts(&link, "?client_id=");
    url_encode(cid, &link);
    sb_puts(&link, "&response_type=code&redirect_uri=");
    url_encode(redirect, &link);
    sb_puts(&link, "&scope=");
    url_encode(STENCIL_SCOPE, &link);
    sb_puts(&link, "&code_challenge=");
    url_encode(challenge, &link);
    sb_puts(&link, "&code_challenge_method=S256&state=");
    url_encode(state, &link);
    printf("%s\n", link.data);
    printf("Open the link to sign in to Stencil. If the browser is on another machine, paste the address it ends on here.\n");
    fflush(stdout);
    sb_free(&link);

    char query[4096];
    bool from_stdin = false, timed_out = false;
    bool ok = callback_wait(sock, cb_path, AUTH_PAGE, AUTH_WAIT_MS, true,
                            query, sizeof(query), &from_stdin, &timed_out, err, err_n);
    close(sock);
    if (!ok) return false;
    if (timed_out) {
        snprintf(err, err_n, "stencil: nothing arrived in %d minutes; run auth-router login stencil %s again",
                 (int)(AUTH_WAIT_MS / 60000), name);
        return false;
    }

    char code[512];
    if (!stencil_parse_callback(query, state, code, sizeof(code), err, err_n)) {
        return false;
    }

    sb_t turl;
    sb_init(&turl);
    stencil_url("/oauth/token", &turl);
    sb_t form;
    sb_init(&form);
    sb_puts(&form, "grant_type=authorization_code&client_id=");
    url_encode(cid, &form);
    sb_puts(&form, "&code=");
    url_encode(code, &form);
    sb_puts(&form, "&redirect_uri=");
    url_encode(redirect, &form);
    sb_puts(&form, "&code_verifier=");
    url_encode(verifier, &form);
    const char *hdrs[2] = {
        "Content-Type: application/x-www-form-urlencoded",
        "Accept: application/json"
    };
    http_resp_t resp;
    char herr[256];
    ok = http_request("POST", turl.data, form.data, hdrs, 2, 120000, &resp, herr, sizeof(herr));
    sb_free(&form);
    sb_free(&turl);
    if (!ok) {
        snprintf(err, err_n, "stencil token exchange: %s", herr);
        return false;
    }
    if (resp.status < 200 || resp.status > 299) {
        snprintf(err, err_n, "stencil token exchange: HTTP %d: %s", resp.status, resp.body ? resp.body : "");
        http_resp_free(&resp);
        return false;
    }
    jval_t *j = j_parse(resp.body ? resp.body : "");
    http_resp_free(&resp);
    if (!j || j->type != J_OBJ) {
        j_free(j);
        snprintf(err, err_n, "stencil token exchange: invalid JSON response");
        return false;
    }
    const char *acc = j_str_at(j, "access_token");
    if (!*acc) {
        j_free(j);
        snprintf(err, err_n, "stencil token exchange: missing access_token");
        return false;
    }
    oa_tok_t tok = {0};
    tok.access = xstrdup(acc);
    tok.refresh = xstrdup(j_str_at(j, "refresh_token"));
    int64_t secs = 3600;
    j_int_at(j, "expires_in", &secs);
    tok.expires = now_ms() + secs * 1000;
    tok.extra = j_obj();
    j_free(j);

    stencil_fetch_userinfo(tok.access, tok.extra);
    ok = oa_save_named("stencil", name, &tok, err, err_n);
    oa_tok_free(&tok);
    return ok;
}

bool oa_login_named_interactive(const char *provider, const char *name, char *err, size_t err_n) {
    if (strcmp(provider, "stencil") == 0) return stencil_login_interactive(name, err, err_n);
    const char *kind = oa_flow_kind(provider);
    if (strcmp(kind, "device") != 0 && strcmp(kind, "poll") != 0) {
        snprintf(err, err_n, "%s: interactive browser login not implemented in this build", provider);
        return false;
    }
    oa_dev_t dev;
    if (!oa_flow_start_named(provider, name, &dev, err, err_n)) return false;
    if (strcmp(kind, "poll") == 0) printf("Open %s to sign in, then wait here.\n", dev.url);
    else printf("Open %s and enter code: %s\n", dev.url, dev.user);
    fflush(stdout);
    int64_t delay = strcmp(kind, "poll") == 0 ? CURSOR_POLL_BASE_MS : 0;
    for (;;) {
        if (delay > 0) sleep_ms(delay);
        int r = oa_flow_poll(name, &delay, err, err_n);
        if (r < 0) return false;
        if (r == 1) return true;
    }
}
