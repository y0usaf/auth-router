#define _POSIX_C_SOURCE 200809L

#include "store.h"
#include "util.h"
#include <ctype.h>
#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
#include <sys/stat.h>

void login_free(login_t *l) {
    free(l->name);
    free(l->access);
    free(l->refresh);
    free(l->verifier);
    memset(l, 0, sizeof(*l));
}

void login_list_free(login_list_t *l) {
    for (size_t i = 0; i < l->len; i++) login_free(&l->items[i]);
    free(l->items);
    memset(l, 0, sizeof(*l));
}

static void login_list_push(login_list_t *l, const login_t *item) {
    if (l->len == l->cap) {
        size_t ncap = l->cap ? l->cap * 2 : 8;
        l->items = realloc(l->items, ncap * sizeof(login_t));
        if (!l->items) abort();
        l->cap = ncap;
    }
    l->items[l->len].name = xstrdup(item->name);
    l->items[l->len].access = xstrdup(item->access);
    l->items[l->len].refresh = xstrdup(item->refresh);
    l->items[l->len].expires = item->expires;
    l->items[l->len].verifier = xstrdup(item->verifier);
    l->len++;
}

const login_t *login_find(const login_list_t *l, const char *name) {
    for (size_t i = 0; i < l->len; i++) {
        if (strcmp(l->items[i].name, name) == 0) return &l->items[i];
    }
    return NULL;
}

void hold_list_free(hold_list_t *h) {
    for (size_t i = 0; i < h->len; i++) {
        free(h->items[i].id);
        free(h->items[i].model);
    }
    free(h->items);
    memset(h, 0, sizeof(*h));
}

static void hold_list_push(hold_list_t *h, hold_t item) {
    if (h->len == h->cap) {
        size_t ncap = h->cap ? h->cap * 2 : 8;
        h->items = realloc(h->items, ncap * sizeof(hold_t));
        if (!h->items) abort();
        h->cap = ncap;
    }
    item.id = xstrdup(item.id);
    item.model = xstrdup(item.model);
    h->items[h->len++] = item;
}

void unavail_list_free(unavail_list_t *u) {
    for (size_t i = 0; i < u->len; i++) {
        free(u->items[i].id);
        free(u->items[i].model);
    }
    free(u->items);
    memset(u, 0, sizeof(*u));
}

static void unavail_list_push(unavail_list_t *u, const char *id, const char *model) {
    if (u->len == u->cap) {
        size_t ncap = u->cap ? u->cap * 2 : 8;
        u->items = realloc(u->items, ncap * sizeof(unavail_t));
        if (!u->items) abort();
        u->cap = ncap;
    }
    u->items[u->len].id = xstrdup(id);
    u->items[u->len].model = xstrdup(model);
    u->len++;
}

void cred_list_free(cred_list_t *c) {
    for (size_t i = 0; i < c->len; i++) {
        free(c->items[i].name);
        free(c->items[i].provider);
        free(c->items[i].id);
        free(c->items[i].kind);
    }
    free(c->items);
    memset(c, 0, sizeof(*c));
}

static void cred_list_push(cred_list_t *c, const char *name, const char *provider, const char *id, const char *kind, bool ready, bool refused, bool signed_out) {
    if (c->len == c->cap) {
        size_t ncap = c->cap ? c->cap * 2 : 8;
        c->items = realloc(c->items, ncap * sizeof(cred_t));
        if (!c->items) abort();
        c->cap = ncap;
    }
    c->items[c->len].name = xstrdup(name);
    c->items[c->len].provider = xstrdup(provider);
    c->items[c->len].id = xstrdup(id);
    c->items[c->len].kind = xstrdup(kind);
    c->items[c->len].ready = ready;
    c->items[c->len].refused = refused;
    c->items[c->len].signed_out = signed_out;
    c->len++;
}

void str_list_free(str_list_t *s) {
    for (size_t i = 0; i < s->len; i++) free(s->items[i]);
    free(s->items);
    memset(s, 0, sizeof(*s));
}

void str_list_push(str_list_t *s, const char *v) {
    if (s->len == s->cap) {
        size_t ncap = s->cap ? s->cap * 2 : 8;
        s->items = realloc(s->items, ncap * sizeof(char *));
        if (!s->items) abort();
        s->cap = ncap;
    }
    s->items[s->len++] = xstrdup(v);
}

bool str_list_has(const str_list_t *s, const char *v) {
    for (size_t i = 0; i < s->len; i++) {
        if (strcmp(s->items[i], v) == 0) return true;
    }
    return false;
}

bool auth_valid_name(const char *name, char *err, size_t err_n) {
    if (!name || !*name) {
        snprintf(err, err_n, "a login name is not empty and has no space, tab or newline");
        return false;
    }
    for (const char *p = name; *p; p++) {
        if (*p == ' ' || *p == '\t' || *p == '\n') {
            snprintf(err, err_n, "a login name is not empty and has no space, tab or newline");
            return false;
        }
    }
    return true;
}

static bool valid_id(const char *id, char *err, size_t err_n) {
    if (!id || !id[0] || strchr(id, '\t') || strchr(id, '\r') || strchr(id, '\n')) {
        snprintf(err, err_n, "invalid credential id");
        return false;
    }
    return true;
}

static bool valid_model(const char *model, char *err, size_t err_n) {
    if (model && (strchr(model, '\t') || strchr(model, '\r') || strchr(model, '\n'))) {
        snprintf(err, err_n, "a model id has no tab or newline");
        return false;
    }
    return true;
}

bool ak_valid(const char *id) {
    if (!id || !*id) return false;
    for (const unsigned char *p = (const unsigned char *)id; *p; p++) {
        if (*p == ':' || isspace(*p)) return false;
    }
    return true;
}

void ak_mask(const char *key, char *out, size_t out_n) {
    size_t n = strlen(key);
    if (n <= 4) snprintf(out, out_n, "****");
    else snprintf(out, out_n, "****%s", key + n - 4);
}

void auth_credential_id(const char *provider, const char *name, char *out, size_t out_n) {
    if (strcmp(provider, name) == 0) snprintf(out, out_n, "%s", provider);
    else snprintf(out, out_n, "%s:%s", provider, name);
}

void auth_id_for_login(const char *name, char *out, size_t out_n) {
    snprintf(out, out_n, "anthropic:%s", name);
}

static bool state_read_text(const char *rel, char **out, char *err, size_t err_n) {
    char path[1024];
    state_path(rel, path, sizeof(path));
    bool nf = false;
    if (!file_read(path, out, NULL, &nf)) {
        if (nf) {
            *out = xstrdup("");
            return true;
        }
        snprintf(err, err_n, "%s: %s", rel, strerror(errno));
        return false;
    }
    return true;
}

static bool state_write_text(const char *rel, const char *data, size_t len, char *err, size_t err_n) {
    char path[1024];
    state_path(rel, path, sizeof(path));
    if (!file_write_0600(path, data, len)) {
        snprintf(err, err_n, "%s: %s", rel, strerror(errno));
        return false;
    }
    return true;
}

static bool state_lock(const char *rel, int *fd, char *err, size_t err_n) {
    char lock_path[1088];
    state_path(rel, lock_path, sizeof(lock_path));
    return file_lock(lock_path, fd, err, err_n);
}

static int split_tabs(char *p, int max, char **fields) {
    int fc = 0;
    for (;;) {
        if (fc < max) fields[fc++] = p;
        char *tab = strchr(p, '\t');
        if (!tab) break;
        *tab = '\0';
        p = tab + 1;
    }
    return fc;
}

bool auth_load(login_list_t *out, char *err, size_t err_n) {
    memset(out, 0, sizeof(*out));
    char *text = NULL;
    if (!state_read_text("/logins", &text, err, err_n)) return false;
    char *p = text;
    while (*p) {
        char *nl = strchr(p, '\n');
        if (nl) *nl = '\0';
        if (*p) {
            char *fields[8];
            if (split_tabs(p, 8, fields) != 6) {
                free(text);
                login_list_free(out);
                snprintf(err, err_n, "/logins: a row does not have 6 tab-separated fields");
                return false;
            }
            int64_t exp = 0;
            if (!str_to_i64(fields[3], &exp)) {
                free(text);
                login_list_free(out);
                snprintf(err, err_n, "/logins: a row has no number in its expires field");
                return false;
            }
            login_t row = {fields[0], fields[1], fields[2], exp, fields[5]};
            login_list_push(out, &row);
        }
        if (!nl) break;
        p = nl + 1;
    }
    free(text);
    return true;
}

bool auth_save(const login_list_t *list, char *err, size_t err_n) {
    sb_t sb;
    sb_init(&sb);
    for (size_t i = 0; i < list->len; i++) {
        if (i > 0) sb_putc(&sb, '\n');
        sb_printf(&sb, "%s\t%s\t%s\t%lld\t0\t%s",
                  list->items[i].name,
                  list->items[i].access,
                  list->items[i].refresh,
                  (long long)list->items[i].expires,
                  list->items[i].verifier);
    }
    sb_putc(&sb, '\n');
    bool ok = state_write_text("/logins", sb.data, sb.len, err, err_n);
    sb_free(&sb);
    return ok;
}

static bool auth_mutate_logins(const char *name, const login_t *add, char *err, size_t err_n) {
    int fd = -1;
    if (!state_lock("/logins.lock", &fd, err, err_n)) return false;
    login_list_t cur = {0};
    bool ok = auth_load(&cur, err, err_n);
    if (ok) {
        login_list_t next = {0};
        for (size_t i = 0; i < cur.len; i++) {
            if (strcmp(cur.items[i].name, name) != 0) login_list_push(&next, &cur.items[i]);
        }
        if (add) login_list_push(&next, add);
        ok = auth_save(&next, err, err_n);
        login_list_free(&next);
    }
    login_list_free(&cur);
    file_unlock(fd);
    return ok;
}

bool auth_store_login(const login_t *l, char *err, size_t err_n) {
    return auth_mutate_logins(l->name, l, err, err_n);
}

bool auth_remove_login(const char *name, char *err, size_t err_n) {
    return auth_mutate_logins(name, NULL, err, err_n);
}

bool auth_is_login(const char *name, bool *out, char *err, size_t err_n) {
    login_list_t cur = {0};
    if (!auth_load(&cur, err, err_n)) return false;
    *out = login_find(&cur, name) != NULL;
    login_list_free(&cur);
    return true;
}

bool auth_names(str_list_t *out, char *err, size_t err_n) {
    memset(out, 0, sizeof(*out));
    char *text = NULL;
    if (!state_read_text("/order", &text, err, err_n)) return false;
    char *p = text;
    while (*p) {
        char *nl = strchr(p, '\n');
        if (nl) *nl = '\0';
        char *t = str_trim(p);
        if (*t) str_list_push(out, t);
        if (!nl) break;
        p = nl + 1;
    }
    free(text);
    return true;
}

static bool auth_write_names_unlocked(const str_list_t *names, char *err, size_t err_n) {
    for (size_t i = 0; i < names->len; i++) {
        const char *n = names->items[i];
        if (!n || !n[0] || strchr(n, '\n') || strchr(n, '\r')) {
            snprintf(err, err_n, "invalid credential name in order");
            return false;
        }
        for (size_t j = 0; j < i; j++) {
            if (strcmp(names->items[j], n) == 0) {
                snprintf(err, err_n, "duplicate credential name in order: %s", n);
                return false;
            }
        }
    }
    sb_t sb;
    sb_init(&sb);
    for (size_t i = 0; i < names->len; i++) {
        if (i > 0) sb_putc(&sb, '\n');
        sb_puts(&sb, names->items[i]);
    }
    sb_putc(&sb, '\n');
    bool ok = state_write_text("/order", sb.data, sb.len, err, err_n);
    sb_free(&sb);
    return ok;
}

bool auth_write_names(const str_list_t *names, char *err, size_t err_n) {
    int fd = -1;
    if (!state_lock("/order.lock", &fd, err, err_n)) return false;
    bool ok = auth_write_names_unlocked(names, err, err_n);
    file_unlock(fd);
    return ok;
}

bool auth_order_update(auth_order_fn fn, void *ctx, char *err, size_t err_n) {
    int fd = -1;
    if (!state_lock("/order.lock", &fd, err, err_n)) return false;
    str_list_t cur = {0};
    str_list_t next = {0};
    bool ok = auth_names(&cur, err, err_n);
    if (ok) ok = fn(&cur, &next, ctx, err, err_n);
    if (ok) ok = auth_write_names_unlocked(&next, err, err_n);
    str_list_free(&next);
    str_list_free(&cur);
    file_unlock(fd);
    return ok;
}

bool ak_read(jval_t **out, char *err, size_t err_n) {
    *out = NULL;
    char *text = NULL;
    if (!state_read_text("/auth.json", &text, err, err_n)) return false;
    char *t = str_trim(text);
    if (!*t) {
        free(text);
        *out = j_obj();
        return true;
    }
    jval_t *j = j_parse(t);
    free(text);
    if (!j || j->type != J_OBJ) {
        j_free(j);
        snprintf(err, err_n, "/auth.json must be a JSON object");
        return false;
    }
    *out = j;
    return true;
}

bool ak_write(const jval_t *obj, char *err, size_t err_n) {
    sb_t sb;
    sb_init(&sb);
    j_emit(obj, &sb);
    sb_putc(&sb, '\n');
    bool ok = state_write_text("/auth.json", sb.data, sb.len, err, err_n);
    sb_free(&sb);
    return ok;
}

const char *ak_provider(const char *name, const jval_t *entry) {
    const char *p = j_str_at(entry, "provider");
    return (*p) ? p : name;
}

bool ak_get(const char *name, jval_t **out, char *err, size_t err_n) {
    *out = NULL;
    jval_t *root = NULL;
    if (!ak_read(&root, err, err_n)) return false;
    jval_t *v = j_obj_get(root, name);
    if (v) *out = j_clone(v);
    j_free(root);
    return true;
}

static bool ak_update(const char *name, jval_t *entry, char *err, size_t err_n) {
    char lock_path[1088];
    state_path("/auth.json.lock", lock_path, sizeof(lock_path));
    int lfd = -1;
    if (!file_lock(lock_path, &lfd, err, err_n)) {
        j_free(entry);
        return false;
    }
    jval_t *root = NULL;
    if (!ak_read(&root, err, err_n)) {
        file_unlock(lfd);
        j_free(entry);
        return false;
    }
    bool ok;
    if (entry) {
        j_obj_set(root, name, entry);
        ok = ak_write(root, err, err_n);
    } else if (!j_obj_del(root, name)) {
        snprintf(err, err_n, "no stored credential for %s", name);
        ok = false;
    } else {
        ok = ak_write(root, err, err_n);
    }
    j_free(root);
    file_unlock(lfd);
    return ok;
}

bool ak_put(const char *name, jval_t *entry, char *err, size_t err_n) {
    if (!ak_valid(name)) {
        j_free(entry);
        snprintf(err, err_n, "invalid credential name");
        return false;
    }
    return ak_update(name, entry, err, err_n);
}

bool ak_remove(const char *name, char *err, size_t err_n) {
    return ak_update(name, NULL, err, err_n);
}

bool ak_set_named(const char *provider, const char *name, const char *key, char *err, size_t err_n) {
    if (!ak_valid(provider)) {
        snprintf(err, err_n, "invalid provider name");
        return false;
    }
    char *kcopy = xstrdup(key);
    char *kt = str_trim(kcopy);
    if (!*kt) {
        free(kcopy);
        snprintf(err, err_n, "a key is empty");
        return false;
    }
    jval_t *e = j_obj();
    j_obj_set(e, "provider", j_str(provider));
    j_obj_set(e, "type", j_str("api_key"));
    j_obj_set(e, "key", j_str(kt));
    free(kcopy);
    return ak_put(name, e, err, err_n);
}

static bool parse_whole(const char *v, int64_t *out) {
    char buf[64];
    snprintf(buf, sizeof(buf), "%s", v ? v : "");
    char *t = str_trim(buf);
    char *dot = strchr(t, '.');
    if (dot) *dot = '\0';
    return str_to_i64(t, out);
}

static bool ends_with(const char *s, const char *suf) {
    size_t sl = strlen(s), fl = strlen(suf);
    return sl >= fl && strcmp(s + sl - fl, suf) == 0;
}

static bool auth_when(const char *name, const char *v, int64_t now, int64_t *out) {
    int64_t n = 0;
    if (parse_whole(v, &n)) {
        if (n >= 100000000000LL) *out = n;
        else if (n >= 1000000000LL) *out = n * 1000;
        else *out = now + n * (ends_with(name, "-ms") ? 1 : 1000);
        return true;
    }
    char buf[64];
    snprintf(buf, sizeof(buf), "%s", v ? v : "");
    return parse_iso8601_ms(str_trim(buf), out);
}

static const char *hdr_get(const kv_t *headers, size_t hcnt, const char *name) {
    for (size_t i = 0; i < hcnt; i++) {
        if (strcmp(headers[i].k, name) == 0) return headers[i].v;
    }
    return NULL;
}

static bool auth_spent(const kv_t *headers, size_t hcnt, const char *stem, const char *tail) {
    char key[256];
    int64_t n = 0;
    snprintf(key, sizeof(key), "%sremaining%s", stem, tail);
    const char *v = hdr_get(headers, hcnt, key);
    if (v && parse_whole(v, &n) && n <= 0) return true;
    snprintf(key, sizeof(key), "%sused-percent", stem);
    v = hdr_get(headers, hcnt, key);
    if (v && parse_whole(v, &n) && n >= 100) return true;
    snprintf(key, sizeof(key), "%sutilization", stem);
    v = hdr_get(headers, hcnt, key);
    if (v && parse_whole(v, &n) && n >= 1) return true;
    snprintf(key, sizeof(key), "%sstatus", stem);
    v = hdr_get(headers, hcnt, key);
    if (v && strcmp(v, "rejected") == 0) return true;
    return false;
}

static bool auth_reset(const kv_t *headers, size_t hcnt, int64_t now, int64_t *out) {
    const char *v = hdr_get(headers, hcnt, "retry-after-ms");
    int64_t t = 0;
    if (v && auth_when("retry-after-ms", v, now, &t) && t > now) {
        *out = t;
        return true;
    }
    v = hdr_get(headers, hcnt, "retry-after");
    if (v && auth_when("retry-after", v, now, &t) && t > now) {
        *out = t;
        return true;
    }
    int64_t best = 0;
    for (size_t i = 0; i < hcnt; i++) {
        const char *r = strstr(headers[i].k, "reset");
        if (!r || strstr(r + 5, "reset")) continue;
        char stem[128];
        size_t sl = (size_t)(r - headers[i].k);
        if (sl >= sizeof(stem)) continue;
        memcpy(stem, headers[i].k, sl);
        stem[sl] = '\0';
        const char *tail = r + 5;
        if (auth_spent(headers, hcnt, stem, tail)) {
            if (auth_when(headers[i].k, headers[i].v, now, &t) && t > best) best = t;
        }
    }
    if (best > now) {
        *out = best;
        return true;
    }
    return false;
}

bool auth_google_account(const char *id) {
    static const char *const providers[] = {ACP_PROVIDER, "google-antigravity", "google-gemini-cli"};
    for (size_t i = 0; i < sizeof(providers) / sizeof(providers[0]); i++) {
        size_t n = strlen(providers[i]);
        if (strncmp(id, providers[i], n) == 0 && (id[n] == ':' || id[n] == '\0')) return true;
    }
    return false;
}

bool auth_google_login(const cred_t *c) {
    return auth_google_account(c->provider) && strcmp(c->kind, "api_key") != 0;
}

const cred_t *auth_cred_by_id(const cred_list_t *pool, const char *id) {
    for (size_t i = 0; pool && i < pool->len; i++) {
        if (strcmp(pool->items[i].id, id) == 0) return &pool->items[i];
    }
    return NULL;
}

static void google_take(google_stop_t *out, google_why_t why, const char *id, int64_t until) {
    if (out->why != GOOGLE_RUNS && out->why <= why) return;
    out->why = why;
    out->until = until;
    snprintf(out->id, sizeof(out->id), "%s", id);
}

static bool google_hold_id(const cred_list_t *pool, const char *id) {
    const cred_t *c = auth_cred_by_id(pool, id);
    return auth_google_account(id) && (!c || auth_google_login(c));
}

void auth_google_stop(const cred_list_t *pool, const hold_list_t *holds, const unavail_list_t *unavail, const char *model, int64_t now, google_stop_t *out) {
    for (size_t i = 0; holds && i < holds->len; i++) {
        const hold_t *h = &holds->items[i];
        bool lasting = h->until == AUTH_UNTIL_ENABLED;
        if ((!lasting && (!h->stop || h->until <= now)) || !google_hold_id(pool, h->id)) continue;
        google_take(out, lasting ? GOOGLE_DISABLED : GOOGLE_HELD, h->id, h->until);
    }
    for (size_t i = 0; pool && i < pool->len; i++) {
        const cred_t *c = &pool->items[i];
        if (!auth_google_login(c)) continue;
        if (c->refused) google_take(out, GOOGLE_REFUSED, c->id, 0);
        if (c->signed_out) google_take(out, GOOGLE_SIGNED_OUT, c->id, 0);
    }
    for (size_t i = 0; unavail && i < unavail->len; i++) {
        const unavail_t *u = &unavail->items[i];
        if (model && strcmp(u->model, model) != 0) continue;
        if (google_hold_id(pool, u->id)) google_take(out, GOOGLE_NO_MODEL, u->id, 0);
    }
}

bool auth_refused(const char *id, const char *refresh, bool *out, char *err, size_t err_n) {
    *out = false;
    if (!refresh || !refresh[0]) return true;
    char *text = NULL;
    if (!state_read_text("/refused", &text, err, err_n)) return false;
    char hex[65];
    sha256_hex(refresh, hex);
    char *p = text;
    while (*p) {
        char *nl = strchr(p, '\n');
        if (nl) *nl = '\0';
        char *fields[3];
        if (split_tabs(p, 3, fields) == 2 && strcmp(fields[0], id) == 0 && strcmp(fields[1], hex) == 0) *out = true;
        if (!nl) break;
        p = nl + 1;
    }
    free(text);
    return true;
}

static bool refused_rewrite(const char *id, const char *refresh, char *err, size_t err_n) {
    char *text = NULL;
    if (!state_read_text("/refused", &text, err, err_n)) return false;
    sb_t sb;
    sb_init(&sb);
    bool changed = false;
    char *p = text;
    while (*p) {
        char *nl = strchr(p, '\n');
        if (nl) *nl = '\0';
        size_t n = strlen(id);
        if (strncmp(p, id, n) == 0 && p[n] == '\t') changed = true;
        else if (*p) sb_printf(&sb, "%s\n", p);
        if (!nl) break;
        p = nl + 1;
    }
    if (refresh) {
        char hex[65];
        sha256_hex(refresh, hex);
        sb_printf(&sb, "%s\t%s\n", id, hex);
        changed = true;
    }
    bool ok = !changed || state_write_text("/refused", sb.data ? sb.data : "", sb.len, err, err_n);
    sb_free(&sb);
    free(text);
    return ok;
}

bool auth_refuse(const char *id, const char *refresh, char *err, size_t err_n) {
    if (!valid_id(id, err, err_n)) return false;
    int fd = -1;
    if (!state_lock("/logins.lock", &fd, err, err_n)) return false;
    bool ok = refused_rewrite(id, refresh, err, err_n);
    file_unlock(fd);
    return ok;
}

bool auth_holds(hold_list_t *out, char *err, size_t err_n) {
    memset(out, 0, sizeof(*out));
    char *text = NULL;
    if (!state_read_text("/limits", &text, err, err_n)) return false;
    char *p = text;
    while (*p) {
        char *nl = strchr(p, '\n');
        if (nl) *nl = '\0';
        if (*p) {
            char *fields[6];
            int fc = split_tabs(p, 6, fields);
            int64_t u = 0;
            if (fc == 4 && str_to_i64(fields[2], &u)) {
                bool disabled = strcmp(fields[3], "disabled") == 0;
                bool lasting = disabled && auth_google_account(fields[0]);
                hold_list_push(out, (hold_t){fields[0], lasting ? "" : fields[1], lasting ? AUTH_UNTIL_ENABLED : u, strcmp(fields[3], "reset") == 0, disabled, strcmp(fields[3], "stop") == 0});
            }
        }
        if (!nl) break;
        p = nl + 1;
    }
    free(text);
    return true;
}

static bool write_holds(const hold_list_t *holds, char *err, size_t err_n) {
    sb_t sb;
    sb_init(&sb);
    for (size_t i = 0; i < holds->len; i++) {
        sb_printf(&sb, "%s\t%s\t%lld\t%s\n",
                  holds->items[i].id,
                  holds->items[i].model,
                  (long long)holds->items[i].until,
                  holds->items[i].disabled ? "disabled" : holds->items[i].stop ? "stop" : holds->items[i].reset ? "reset" : "cool");
    }
    bool ok = state_write_text("/limits", sb.data, sb.len, err, err_n);
    sb_free(&sb);
    if (ok) {
        char dir[1024];
        state_dir(dir, sizeof(dir));
        int fd = open(dir, O_RDONLY | O_DIRECTORY | O_CLOEXEC);
        ok = fd >= 0 && fsync(fd) == 0;
        if (!ok) snprintf(err, err_n, "/limits: %s", strerror(errno));
        if (fd >= 0) close(fd);
    }
    return ok;
}

static bool write_google_note(const char *id, const char *by, int64_t now, char *err, size_t err_n) {
    char name[48];
    size_t n = 0;
    for (const char *p = by ? by : ""; *p && n + 1 < sizeof(name); p++) {
        if (isalnum((unsigned char)*p) || strchr("-_. ", *p)) name[n++] = *p;
    }
    name[n] = '\0';
    sb_t sb;
    sb_init(&sb);
    sb_printf(&sb, "%s\t%s\t%lld\n", id, name, (long long)now);
    bool ok = state_write_text("/disabled", sb.data, sb.len, err, err_n);
    sb_free(&sb);
    return ok;
}

bool auth_google_note(const hold_list_t *holds, disabled_note_t *out) {
    memset(out, 0, sizeof(*out));
    char *text = NULL;
    char err[256];
    if (!state_read_text("/disabled", &text, err, sizeof(err))) return false;
    char *nl = strchr(text, '\n');
    if (nl) *nl = '\0';
    char *fields[4];
    bool ok = split_tabs(text, 4, fields) == 3 && str_to_i64(fields[2], &out->at);
    if (ok) {
        snprintf(out->id, sizeof(out->id), "%s", fields[0]);
        snprintf(out->by, sizeof(out->by), "%s", fields[1]);
        ok = auth_google_account(out->id) && auth_disabled_hold(holds, out->id, now_ms(), NULL);
    }
    free(text);
    return ok;
}

static bool same_slot(const hold_t *h, const char *id, const char *model) {
    return strcmp(h->id, id) == 0 && strcmp(h->model, model) == 0;
}

static bool record_hold(const char *id, const char *model, const char *by, int64_t now, int64_t until, bool has_reset, bool disabled, bool usage, char *err, size_t err_n) {
    bool stop = !disabled && !usage && auth_google_account(id);
    if (stop) model = "";
    if (disabled && auth_google_account(id)) {
        until = AUTH_UNTIL_ENABLED;
        model = "";
    }
    int fd = -1;
    if (!state_lock("/logins.lock", &fd, err, err_n)) return false;
    hold_list_t cur = {0};
    bool ok = auth_holds(&cur, err, err_n);
    if (ok && until == AUTH_UNTIL_ENABLED) {
        bool first = true;
        for (size_t i = 0; i < cur.len; i++) first = first && cur.items[i].until != AUTH_UNTIL_ENABLED;
        if (first) ok = write_google_note(id, by, now, err, err_n);
    }
    if (ok) {
        hold_list_t active = {0};
        bool keep_existing = false;
        for (size_t i = 0; i < cur.len; i++) {
            const hold_t *h = &cur.items[i];
            if (h->until <= now) continue;
            hold_list_push(&active, *h);
            if (!same_slot(h, id, model)) continue;
            if (!disabled && h->disabled) {
                keep_existing = true;
            } else if (stop) {
                if (h->until > until) until = h->until;
            } else if (!disabled && h->stop) {
                keep_existing = true;
            } else if (!has_reset && (!disabled || h->disabled) && h->until > until) {
                keep_existing = true;
            }
        }
        if (keep_existing) {
            ok = write_holds(&active, err, err_n);
        } else {
            hold_list_t next = {0};
            hold_list_push(&next, (hold_t){(char *)id, (char *)model, until, has_reset, disabled, stop});
            for (size_t i = 0; i < active.len; i++) {
                if (!same_slot(&active.items[i], id, model)) hold_list_push(&next, active.items[i]);
            }
            ok = write_holds(&next, err, err_n);
            hold_list_free(&next);
        }
        hold_list_free(&active);
    }
    hold_list_free(&cur);
    file_unlock(fd);
    return ok;
}

bool auth_limit(const char *id, const char *model, int status, const kv_t *headers, size_t hcnt, int64_t cooldown_ms, bool *limited_out, char *err, size_t err_n) {
    *limited_out = false;
    if (!valid_id(id, err, err_n) || !valid_model(model, err, err_n)) return false;
    if (cooldown_ms < 0 || cooldown_ms > AUTH_MAX_COOLDOWN_MS) {
        snprintf(err, err_n, "cooldown_ms out of range");
        return false;
    }
    if (status != 429 && status != 402) return true;
    int64_t now = now_ms();
    int64_t until = now + cooldown_ms;
    bool has_reset = auth_reset(headers, hcnt, now, &until);
    if (until > now + AUTH_MAX_COOLDOWN_MS) until = now + AUTH_MAX_COOLDOWN_MS;
    bool ok = record_hold(id, model ? model : "", NULL, now, until, has_reset, false, status == 429, err, err_n);
    if (ok) *limited_out = true;
    return ok;
}

bool auth_disable(const char *id, const char *model, const char *by, int64_t cooldown_ms, char *err, size_t err_n) {
    if (!valid_id(id, err, err_n) || !valid_model(model, err, err_n)) return false;
    if (cooldown_ms <= 0 || cooldown_ms > AUTH_MAX_COOLDOWN_MS) {
        snprintf(err, err_n, "cooldown_ms out of range");
        return false;
    }
    int64_t now = now_ms();
    return record_hold(id, model ? model : "", by, now, now + cooldown_ms, false, true, false, err, err_n);
}

bool auth_disabled_hold(const hold_list_t *holds, const char *id, int64_t now, int64_t *until_out) {
    int64_t best = 0;
    for (size_t i = 0; holds && i < holds->len; i++) {
        const hold_t *h = &holds->items[i];
        if (h->disabled && h->id && strcmp(h->id, id) == 0 && h->until > now && h->until > best) best = h->until;
    }
    if (until_out) *until_out = best;
    return best > now;
}

bool auth_oauth_disallowed(const char *id, int status, const char *body, int64_t cooldown_ms, bool *disallowed_out, char *err, size_t err_n) {
    *disallowed_out = false;
    if (!valid_id(id, err, err_n)) return false;
    if (cooldown_ms < 0 || cooldown_ms > AUTH_MAX_COOLDOWN_MS) {
        snprintf(err, err_n, "cooldown_ms out of range");
        return false;
    }
    if (status != 403 || !body || !body[0]) return true;
    jval_t *root = j_parse(body);
    if (!root || root->type != J_OBJ) {
        j_free(root);
        return true;
    }
    jval_t *eobj = j_obj_get(root, "error");
    jval_t *details = (eobj && eobj->type == J_OBJ) ? j_obj_get(eobj, "details") : NULL;
    bool match = (details && details->type == J_OBJ &&
                  strcmp(j_str_at(details, "error_code"), "oauth_not_allowed_for_organization") == 0);
    j_free(root);
    if (!match) return true;
    int64_t now = now_ms();
    bool ok = record_hold(id, "", NULL, now, now + cooldown_ms, false, false, false, err, err_n);
    if (ok) *disallowed_out = true;
    return ok;
}

bool auth_models(unavail_list_t *out, char *err, size_t err_n) {
    memset(out, 0, sizeof(*out));
    char *text = NULL;
    if (!state_read_text("/unavailable", &text, err, err_n)) return false;
    char *p = text;
    while (*p) {
        char *nl = strchr(p, '\n');
        if (nl) *nl = '\0';
        if (*p) {
            char *fields[4];
            if (split_tabs(p, 4, fields) == 2) unavail_list_push(out, fields[0], fields[1]);
        }
        if (!nl) break;
        p = nl + 1;
    }
    free(text);
    return true;
}

bool auth_unavailable(const char *id, const char *model, const unavail_list_t *rows) {
    for (size_t i = 0; i < rows->len; i++) {
        if (strcmp(rows->items[i].id, id) == 0 && strcmp(rows->items[i].model, model) == 0) return true;
    }
    return false;
}

bool auth_model_update(const char *id, const char *model, bool missing, char *err, size_t err_n) {
    if (!valid_id(id, err, err_n)) return false;
    if (missing && (!model || !model[0] || !valid_model(model, err, err_n))) {
        snprintf(err, err_n, "invalid model id");
        return false;
    }
    int fd = -1;
    if (!state_lock("/logins.lock", &fd, err, err_n)) return false;
    unavail_list_t cur = {0};
    bool ok = auth_models(&cur, err, err_n);
    if (ok) {
        sb_t sb;
        sb_init(&sb);
        if (missing) {
            if (!auth_unavailable(id, model, &cur)) sb_printf(&sb, "%s\t%s\n", id, model);
            for (size_t i = 0; i < cur.len; i++) sb_printf(&sb, "%s\t%s\n", cur.items[i].id, cur.items[i].model);
        } else {
            for (size_t i = 0; i < cur.len; i++) {
                if (strcmp(cur.items[i].id, id) != 0) sb_printf(&sb, "%s\t%s\n", cur.items[i].id, cur.items[i].model);
            }
        }
        ok = state_write_text("/unavailable", sb.data, sb.len, err, err_n);
        sb_free(&sb);
    }
    unavail_list_free(&cur);
    file_unlock(fd);
    return ok;
}

bool auth_model_missing(const char *id, const char *model, int status, const char *body, bool *missing_out, char *err, size_t err_n) {
    *missing_out = false;
    if (status != 404 || !model || !*model) return true;
    jval_t *root = j_parse(body ? body : "");
    jval_t *eobj = root ? j_obj_get(root, "error") : NULL;
    if (!eobj) eobj = root;
    const char *code = j_str_at(eobj, "code");
    const char *msg = j_str_at(eobj, "message");
    bool missing = (strcmp(code, "model_not_found") == 0);
    if (!missing && str_contains_ci(msg, model)) {
        if (str_contains_ci(msg, "model:") ||
            str_contains_ci(msg, "unknown model") ||
            str_contains_ci(msg, "model not found") ||
            str_contains_ci(msg, "does not exist") ||
            str_contains_ci(msg, "not available")) {
            missing = true;
        }
    }
    j_free(root);
    if (missing) {
        if (!auth_model_update(id, model, true, err, err_n)) return false;
        *missing_out = true;
    }
    return true;
}

bool auth_forget(const char *id, char *err, size_t err_n) {
    int fd = -1;
    if (!state_lock("/logins.lock", &fd, err, err_n)) return false;
    hold_list_t cur = {0};
    bool ok = auth_holds(&cur, err, err_n);
    if (ok) {
        int64_t now = now_ms();
        hold_list_t next = {0};
        for (size_t i = 0; i < cur.len; i++) {
            if (cur.items[i].until > now && (strcmp(cur.items[i].id, id) != 0 || cur.items[i].until == AUTH_UNTIL_ENABLED)) {
                hold_list_push(&next, cur.items[i]);
            }
        }
        ok = write_holds(&next, err, err_n);
        hold_list_free(&next);
    }
    if (ok && !auth_google_account(id)) ok = refused_rewrite(id, NULL, err, err_n);
    hold_list_free(&cur);
    file_unlock(fd);
    if (!ok) return false;
    return auth_model_update(id, "", false, err, err_n);
}

static bool google_signed_in(char *err, size_t err_n) {
    cred_list_t creds = {0};
    if (!auth_credentials(&creds, err, err_n)) return false;
    bool ok = true;
    for (size_t i = 0; ok && i < creds.len; i++) {
        const cred_t *c = &creds.items[i];
        if ((!c->refused && !c->signed_out) || !auth_google_login(c)) continue;
        snprintf(err, err_n, "%.100s: %s, so Google stays stopped; sign it in again (auth-router login %.40s %.60s) or remove it (auth-router remove %.60s)", c->id,
                 c->refused ? "Google refused this login (invalid_grant)" : "this login needs sign-in (signed out)", c->provider, c->name, c->name);
        ok = false;
    }
    cred_list_free(&creds);
    return ok;
}

bool auth_enable_google(str_list_t *ended, char *err, size_t err_n) {
    if (!google_signed_in(err, err_n)) return false;
    int fd = -1;
    if (!state_lock("/logins.lock", &fd, err, err_n)) return false;
    hold_list_t cur = {0};
    bool ok = auth_holds(&cur, err, err_n);
    if (ok) {
        int64_t now = now_ms();
        hold_list_t next = {0};
        for (size_t i = 0; i < cur.len; i++) {
            if (cur.items[i].until == AUTH_UNTIL_ENABLED) {
                if (!str_list_has(ended, cur.items[i].id)) str_list_push(ended, cur.items[i].id);
            } else if (cur.items[i].until > now) {
                hold_list_push(&next, cur.items[i]);
            }
        }
        if (ended->len) ok = write_holds(&next, err, err_n);
        hold_list_free(&next);
    }
    hold_list_free(&cur);
    file_unlock(fd);
    return ok;
}

int64_t auth_reading(const char *id, const char *model) {
    char hex[65];
    sha256_hex(id, hex);
    hex[32] = '\0';
    char rel[128];
    snprintf(rel, sizeof(rel), "/probes/%s.ok.json", hex);
    char path[1024];
    state_path(rel, path, sizeof(path));
    char *text = NULL;
    if (!file_read(path, &text, NULL, NULL)) return 0;
    jval_t *j = j_parse(text);
    free(text);
    if (!j) return 0;
    jval_t *wins = j_obj_get(j, "windows");
    int64_t best = 0;
    if (wins && wins->type == J_ARR) {
        for (size_t i = 0; i < wins->arr_len; i++) {
            jval_t *w = wins->arr[i];
            const char *scope = j_str_at(w, "scope");
            bool match = (!*scope) || (model && *model && str_contains_ci(model, scope));
            int64_t used = 0, reset = 0;
            j_int_at(w, "used", &used);
            j_int_at(w, "reset", &reset);
            if (match && used >= 100 && reset > best) best = reset;
        }
    }
    j_free(j);
    return best;
}

hold_t auth_hold_for(const char *id, const char *model, const hold_list_t *holds) {
    hold_t acc;
    acc.id = (char *)id;
    acc.model = "";
    acc.until = auth_reading(id, model);
    acc.reset = true;
    acc.disabled = false;
    acc.stop = false;
    for (size_t i = 0; i < holds->len; i++) {
        if (strcmp(holds->items[i].id, id) == 0 &&
            (holds->items[i].model[0] == '\0' || strcmp(holds->items[i].model, model) == 0)) {
            if (holds->items[i].until > acc.until) {
                acc = holds->items[i];
            }
        }
    }
    return acc;
}

void auth_span(int64_t ms, char *out, size_t n) {
    int64_t mins = (ms + 59999) / 60000;
    if (mins >= 120) snprintf(out, n, "%lldh%lldm", (long long)(mins / 60), (long long)(mins % 60));
    else snprintf(out, n, "%lldm", (long long)mins);
}

void auth_rest(const hold_t *h, int64_t now, char *out, size_t n) {
    if (h->until <= now) {
        snprintf(out, n, "ready");
        return;
    }
    if (h->until == AUTH_UNTIL_ENABLED) {
        snprintf(out, n, "%s", AUTH_ENABLE_NOTE);
        return;
    }
    char span[64];
    auth_span(h->until - now, span, sizeof(span));
    snprintf(out, n, "%s%s", h->stop ? "stopped: call refused (402/403), ends in " : h->reset ? "limited, resets in " : "cooling ", span);
}

void auth_health(const char *id, const hold_list_t *holds, int64_t now, char *out, size_t n) {
    sb_t sb;
    sb_init(&sb);
    int cnt = 0;
    hold_t base = auth_hold_for(id, "", holds);
    if (base.until > now) {
        char r[128];
        auth_rest(&base, now, r, sizeof(r));
        sb_puts(&sb, r);
        cnt++;
    }
    for (size_t i = 0; i < holds->len; i++) {
        if (strcmp(holds->items[i].id, id) == 0 && holds->items[i].model[0] != '\0' && holds->items[i].until > now) {
            if (cnt > 0) sb_puts(&sb, "; ");
            char r[128];
            auth_rest(&holds->items[i], now, r, sizeof(r));
            sb_printf(&sb, "%s %s", holds->items[i].model, r);
            cnt++;
        }
    }
    if (cnt == 0) snprintf(out, n, "ready");
    else snprintf(out, n, "%s", sb.data);
    sb_free(&sb);
}

void auth_expiry(const login_t *l, int64_t now, char *out, size_t n) {
    if (!l->access[0]) {
        snprintf(out, n, "-");
    } else if (l->expires <= now) {
        snprintf(out, n, "expired");
    } else {
        char span[64];
        auth_span(l->expires - now, span, sizeof(span));
        snprintf(out, n, "expires in %s", span);
    }
}

void auth_line(const login_t *l, const hold_list_t *holds, int64_t now, sb_t *out) {
    char id[256], health[256], exp[128];
    auth_id_for_login(l->name, id, sizeof(id));
    if (!l->access[0]) snprintf(health, sizeof(health), "pending");
    else auth_health(id, holds, now, health, sizeof(health));
    auth_expiry(l, now, exp, sizeof(exp));
    sb_printf(out, "%s\t%s\t%s", l->name, health, exp);
}

bool auth_rank(const str_list_t *names, const login_list_t *logins, login_list_t *out, char *err, size_t err_n) {
    memset(out, 0, sizeof(*out));
    jval_t *ak = NULL;
    if (!ak_read(&ak, err, err_n)) return false;
    login_list_t fin = {0};
    for (size_t i = 0; i < logins->len; i++) {
        if (logins->items[i].access[0]) login_list_push(&fin, &logins->items[i]);
    }
    bool *used = calloc(fin.len ? fin.len : 1, sizeof(bool));
    for (size_t i = 0; i < names->len; i++) {
        if (j_obj_get(ak, names->items[i])) continue;
        for (size_t j = 0; j < fin.len; j++) {
            if (!used[j] && strcmp(fin.items[j].name, names->items[i]) == 0) {
                used[j] = true;
                login_list_push(out, &fin.items[j]);
                break;
            }
        }
    }
    for (size_t j = 0; j < fin.len; j++) {
        if (!used[j]) login_list_push(out, &fin.items[j]);
    }
    free(used);
    login_list_free(&fin);
    j_free(ak);
    return true;
}

bool auth_credential_pick(const str_list_t *names, const cred_list_t *pool, cred_list_t *out, char *err, size_t err_n) {
    (void)err;
    (void)err_n;
    memset(out, 0, sizeof(*out));
    bool *used = calloc(pool->len ? pool->len : 1, sizeof(bool));
    for (size_t i = 0; i < names->len; i++) {
        for (size_t j = 0; j < pool->len; j++) {
            if (!used[j] && strcmp(pool->items[j].name, names->items[i]) == 0) {
                used[j] = true;
                cred_list_push(out, pool->items[j].name, pool->items[j].provider, pool->items[j].id, pool->items[j].kind, pool->items[j].ready, pool->items[j].refused, pool->items[j].signed_out);
                break;
            }
        }
    }
    for (size_t j = 0; j < pool->len; j++) {
        if (!used[j]) {
            cred_list_push(out, pool->items[j].name, pool->items[j].provider, pool->items[j].id, pool->items[j].kind, pool->items[j].ready, pool->items[j].refused, pool->items[j].signed_out);
        }
    }
    free(used);
    return true;
}

static bool acp_never_signed(const char *name);

static bool auth_credentials_load(bool signed_logins_only, cred_list_t *out, char *err, size_t err_n) {
    memset(out, 0, sizeof(*out));
    login_list_t logins = {0};
    jval_t *ak = NULL;
    str_list_t names = {0};
    cred_list_t pool = {0};
    bool ok = auth_load(&logins, err, err_n);
    if (ok) ok = ak_read(&ak, err, err_n);
    if (ok) ok = auth_names(&names, err, err_n);
    if (ok) {
        for (size_t i = 0; i < logins.len; i++) {
            if (signed_logins_only && !logins.items[i].access[0]) continue;
            char id[256];
            auth_id_for_login(logins.items[i].name, id, sizeof(id));
            bool refused = false;
            ok = ok && auth_refused(id, logins.items[i].refresh, &refused, err, err_n);
            cred_list_push(&pool, logins.items[i].name, "anthropic", id, "login", true, refused, false);
        }
        for (size_t i = 0; i < ak->obj_len; i++) {
            const char *name = ak->obj[i].key;
            const jval_t *entry = ak->obj[i].val;
            const char *kind = j_str_at(entry, "type");
            if (strcmp(kind, "api_key") == 0 || strcmp(kind, "oauth") == 0 || strcmp(kind, "acp") == 0) {
                const char *prov = ak_provider(name, entry);
                char id[256];
                auth_credential_id(prov, name, id, sizeof(id));
                bool refused = false;
                if (strcmp(kind, "oauth") == 0) ok = ok && auth_refused(id, j_str_at(entry, "refresh"), &refused, err, err_n);
                bool ready = strcmp(kind, "acp") != 0 || acp_signed(name);
                cred_list_push(&pool, name, prov, id, kind, ready, refused, !ready && !acp_never_signed(name));
            }
        }
        ok = ok && auth_credential_pick(&names, &pool, out, err, err_n);
    }
    cred_list_free(&pool);
    str_list_free(&names);
    j_free(ak);
    login_list_free(&logins);
    return ok;
}

bool auth_credentials(cred_list_t *out, char *err, size_t err_n) {
    return auth_credentials_load(false, out, err, err_n);
}

bool auth_routable_credentials(cred_list_t *out, char *err, size_t err_n) {
    return auth_credentials_load(true, out, err, err_n);
}

bool acp_name_ok(const char *name) {
    if (!name || !*name || name[0] == '.') return false;
    for (const unsigned char *p = (const unsigned char *)name; *p; p++) {
        if (*p == ':' || *p == '/' || isspace(*p)) return false;
    }
    return true;
}

static const char *acp_env(const char *k) {
    const char *v = getenv(k);
    return v && v[0] ? v : NULL;
}

void acp_dir(const char *name, char *out, size_t n) {
    const char *v;
    if ((v = acp_env("AUTH_ROUTER_ACP_DIR"))) snprintf(out, n, "%s/%s", v, name);
    else if ((v = acp_env("XDG_DATA_HOME"))) snprintf(out, n, "%s/omp/antigravity-acp/%s", v, name);
    else if ((v = acp_env("HOME"))) snprintf(out, n, "%s/.local/share/omp/antigravity-acp/%s", v, name);
    else {
        char dir[1024];
        state_dir(dir, sizeof(dir));
        snprintf(out, n, "%s/antigravity/%s", dir, name);
    }
}

bool acp_is(const char *name, const jval_t *entry) {
    return strcmp(j_str_at(entry, "type"), "acp") == 0 &&
           strcmp(ak_provider(name, entry), ACP_PROVIDER) == 0;
}

static void acp_marker_path(const char *name, char *path, size_t n) {
    char dir[1024];
    acp_dir(name, dir, sizeof(dir));
    snprintf(path, n, "%s/crest-login.json", dir);
}

static jval_t *acp_marker(const char *name) {
    char path[1100];
    acp_marker_path(name, path, sizeof(path));
    char *text = NULL;
    if (!file_read(path, &text, NULL, NULL)) return NULL;
    jval_t *j = j_parse(text);
    free(text);
    if (j && j->type != J_OBJ) {
        j_free(j);
        return NULL;
    }
    return j;
}

bool acp_email(const char *name, char *out, size_t n) {
    out[0] = '\0';
    jval_t *j = acp_marker(name);
    if (!j) return false;
    snprintf(out, n, "%s", j_str_at(j, "email"));
    j_free(j);
    return out[0] != '\0';
}

void acp_token_path(const char *name, char *out, size_t n) {
    char dir[1024];
    acp_dir(name, dir, sizeof(dir));
    snprintf(out, n, "%s/antigravity-cli/antigravity-oauth-token", dir);
}

bool acp_signed(const char *name) {
    jval_t *j = acp_marker(name);
    if (!j) return false;
    jval_t *sg = j_obj_get(j, "signed");
    bool marked = (sg && sg->type == J_BOOL && sg->b) || j_str_at(j, "email")[0];
    j_free(j);
    if (!marked) return false;
    char tok[1100];
    acp_token_path(name, tok, sizeof(tok));
    struct stat st;
    return stat(tok, &st) == 0 && S_ISREG(st.st_mode) && st.st_size > 0;
}

static bool acp_never_signed(const char *name) {
    jval_t *j = acp_marker(name);
    if (!j) return false;
    bool unrecorded = !j_obj_get(j, "signed") && !j_obj_get(j, "email");
    j_free(j);
    char tok[1100];
    acp_token_path(name, tok, sizeof(tok));
    struct stat st;
    return unrecorded && stat(tok, &st) != 0 && errno == ENOENT;
}

void acp_note(const char *name, char *out, size_t n) {
    char email[256];
    if (!acp_signed(name)) snprintf(out, n, "not signed in");
    else if (acp_email(name, email, sizeof(email))) snprintf(out, n, "signed in as %s", email);
    else snprintf(out, n, "signed in");
}

bool acp_free(const char *name, char *err, size_t err_n) {
    if (!acp_name_ok(name)) {
        snprintf(err, err_n, "an Antigravity account name may not be empty, start with '.', or hold ':', '/' or spaces");
        return false;
    }
    jval_t *entry = NULL;
    if (!ak_get(name, &entry, err, err_n)) return false;
    if (entry) {
        if (!acp_is(name, entry)) {
            snprintf(err, err_n, "%s belongs to %s", name, ak_provider(name, entry));
            j_free(entry);
            return false;
        }
        j_free(entry);
    }
    return true;
}

bool acp_add(const char *name, char *err, size_t err_n) {
    if (!acp_free(name, err, err_n)) return false;
    char dir[1024];
    acp_dir(name, dir, sizeof(dir));
    if (!ensure_dir(dir, 0700)) {
        snprintf(err, err_n, "%s: %s", dir, strerror(errno));
        return false;
    }
    char marker[1100];
    acp_marker_path(name, marker, sizeof(marker));
    char *existing = NULL;
    if (!file_read(marker, &existing, NULL, NULL)) {
        const char *init = "{\"version\":2}\n";
        if (!file_write_0600(marker, init, strlen(init))) {
            snprintf(err, err_n, "%s: %s", marker, strerror(errno));
            return false;
        }
    } else {
        free(existing);
    }
    jval_t *e = j_obj();
    j_obj_set(e, "provider", j_str(ACP_PROVIDER));
    j_obj_set(e, "type", j_str("acp"));
    return ak_put(name, e, err, err_n);
}

bool acp_activate(const char *name, char *err, size_t err_n) {
    str_list_t order = {0};
    if (!auth_names(&order, err, err_n)) return false;
    str_list_t next = {0};
    str_list_push(&next, name);
    for (size_t i = 0; i < order.len; i++) {
        if (strcmp(order.items[i], name) != 0) str_list_push(&next, order.items[i]);
    }
    bool ok = auth_write_names(&next, err, err_n);
    str_list_free(&order);
    str_list_free(&next);
    return ok;
}

static bool acp_email_ok(const char *email) {
    if (!strchr(email, '@')) return false;
    for (const unsigned char *p = (const unsigned char *)email; *p; p++) {
        if (*p == '"' || *p == '\\' || isspace(*p)) return false;
    }
    return true;
}

bool acp_confirm(const char *name, const char *email, char *err, size_t err_n) {
    if (!acp_free(name, err, err_n)) return false;
    bool real = acp_email_ok(email);
    if (!real && strcmp(email, name) != 0) {
        snprintf(err, err_n, "'%s' is not a Google account; %s is not active", email, name);
        return false;
    }
    if (!acp_add(name, err, err_n)) return false;
    jval_t *m = j_obj();
    j_obj_set(m, "version", j_int(2));
    j_obj_set(m, "provider", j_str("antigravity-cli"));
    j_obj_set(m, "signed", j_bool(true));
    if (real) j_obj_set(m, "email", j_str(email));
    sb_t sb;
    sb_init(&sb);
    j_emit(m, &sb);
    sb_putc(&sb, '\n');
    j_free(m);
    char marker[1100];
    acp_marker_path(name, marker, sizeof(marker));
    bool ok = file_write_0600(marker, sb.data, sb.len);
    sb_free(&sb);
    if (!ok) {
        snprintf(err, err_n, "%s: %s", marker, strerror(errno));
        return false;
    }
    return acp_activate(name, err, err_n);
}
