#define _GNU_SOURCE

#include "daemon.h"
#include "oauth.h"
#include "policy.h"
#include "quota.h"
#include "store.h"
#include "util.h"
#include <errno.h>
#include <fcntl.h>
#include <poll.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/file.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/types.h>
#include <sys/un.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

#define MAX_CLIENTS 64
#define MAX_JOBS 32
#define MAX_WAITERS 64
#define MAX_INBUF_BYTES (256 * 1024)
#define MAX_OUTBUF_BYTES (1024 * 1024)
#define MAX_JOB_RESULT_BYTES (1024 * 1024)
#define CLIENT_IDLE_TIMEOUT_MS (30 * 1000)

static volatile sig_atomic_t g_stop = 0;

static void on_signal(int sig) {
    (void)sig;
    g_stop = 1;
}

void daemon_default_socket(char *out, size_t n) {
    const char *env = getenv("AUTH_ROUTER_SOCKET");
    if (env && *env) {
        snprintf(out, n, "%s", env);
        return;
    }
    const char *xdg = getenv("XDG_RUNTIME_DIR");
    if (xdg && *xdg) {
        snprintf(out, n, "%s/auth-router.sock", xdg);
        return;
    }
    snprintf(out, n, "/tmp/auth-router-%ld/auth-router.sock", (long)getuid());
}

static jval_t *make_err(const char *msg) {
    jval_t *r = j_obj();
    j_obj_set(r, "v", j_int(AUTH_ROUTER_WIRE_VERSION));
    j_obj_set(r, "ok", j_bool(false));
    j_obj_set(r, "error", j_str(msg ? msg : "error"));
    return r;
}

static jval_t *make_ok(void) {
    jval_t *r = j_obj();
    j_obj_set(r, "v", j_int(AUTH_ROUTER_WIRE_VERSION));
    j_obj_set(r, "ok", j_bool(true));
    return r;
}

static bool op_allowed_restricted(const char *op) {
    return strcmp(op, "ping") == 0 ||
           strcmp(op, "status") == 0 ||
           strcmp(op, "list") == 0 ||
           strcmp(op, "token") == 0 ||
           strcmp(op, "route") == 0 ||
           strcmp(op, "cool") == 0;
}

static const char *request_reject(const jval_t *req, bool restricted, const char **op_out) {
    jval_t *ver = j_obj_get(req, "v");
    if (!ver || ver->type != J_INT || ver->i != AUTH_ROUTER_WIRE_VERSION) return "unsupported wire version";
    const char *op = j_str_at(req, "op");
    if (!op[0]) return "missing op";
    if (restricted && !op_allowed_restricted(op)) return "restricted socket: operation not permitted";
    *op_out = op;
    return NULL;
}

static bool cred_needs_refresh(const cred_t *c, int64_t now, int64_t lead_ms, char *err, size_t err_n) {
    if (strcmp(c->kind, "login") == 0) {
        login_list_t logins;
        if (!auth_load(&logins, err, err_n)) return false;
        const login_t *found = login_find(&logins, c->name);
        bool need = found && found->refresh[0] &&
                    (!found->access[0] || (found->expires > 0 && found->expires - now <= lead_ms));
        login_list_free(&logins);
        return need;
    }
    if (strcmp(c->kind, "oauth") == 0) {
        oa_tok_t tok;
        bool found = false;
        if (!oa_load(c->name, &tok, &found, err, err_n) || !found) return false;
        bool need = tok.refresh && tok.refresh[0] &&
                    (!tok.access || !tok.access[0] ||
                     (tok.expires > 0 && tok.expires - now <= lead_ms));
        oa_tok_free(&tok);
        return need;
    }
    return false;
}

static bool is_core_route_key(const char *k) {
    static const char *const keys[] = {
        "v", "ok", "access", "expires", "provider", "login", "login_id",
        "kind", "credential_id", "model", "http_status", "retry_ms",
        "retry_s", "primary_retry_ms", "is_fallback", "route_rank",
        "ready_cnt", "error", "retry", "status", "refresh", "refresh_token"
    };
    for (size_t i = 0; i < sizeof(keys) / sizeof(keys[0]); i++) {
        if (strcmp(k, keys[i]) == 0) return true;
    }
    return false;
}

static void copy_oauth_extra(const jval_t *extra, jval_t *out) {
    if (!extra || extra->type != J_OBJ) return;
    for (size_t i = 0; i < extra->obj_len; i++) {
        const char *k = extra->obj[i].key;
        if (!k || !k[0] || is_core_route_key(k)) continue;
        j_obj_set(out, k, j_clone(extra->obj[i].val));
    }
}

static bool fill_cred_secret(const cred_t *c, jval_t *out, bool refresh_sync, char *err, size_t err_n) {
    j_obj_set(out, "kind", j_str(c->kind));
    j_obj_set(out, "credential_id", j_str(c->id));

    if (strcmp(c->kind, "login") == 0) {
        login_list_t logins;
        if (!auth_load(&logins, err, err_n)) return false;
        const login_t *found = login_find(&logins, c->name);
        if (!found) {
            login_list_free(&logins);
            snprintf(err, err_n, "login %s not found", c->name);
            return false;
        }
        if (refresh_sync) {
            login_t fresh;
            if (!auth_fresh(found, &fresh, err, err_n)) {
                login_list_free(&logins);
                return false;
            }
            j_obj_set(out, "access", j_str(fresh.access));
            j_obj_set(out, "expires", j_int(fresh.expires));
            login_free(&fresh);
        } else {
            j_obj_set(out, "access", j_str(found->access));
            j_obj_set(out, "expires", j_int(found->expires));
        }
        login_list_free(&logins);
        return true;
    }

    if (strcmp(c->kind, "oauth") == 0) {
        oa_tok_t tok;
        bool found = false;
        if (!oa_load(c->name, &tok, &found, err, err_n) || !found) {
            if (!found) snprintf(err, err_n, "oauth credential %s not found", c->name);
            return false;
        }
        int64_t now = now_ms();
        int64_t margin = oa_margin_ms(c->provider);
        if (refresh_sync && (!tok.access || !tok.access[0] || (tok.expires != 0 && tok.expires - margin <= now))) {
            oa_tok_t fresh;
            if (!oa_freshen_at(c->name, &tok, now + margin, &fresh, err, err_n)) {
                oa_tok_free(&tok);
                return false;
            }
            j_obj_set(out, "access", j_str(fresh.access));
            j_obj_set(out, "expires", j_int(fresh.expires));
            copy_oauth_extra(fresh.extra, out);
            oa_tok_free(&fresh);
        } else {
            j_obj_set(out, "access", j_str(tok.access));
            j_obj_set(out, "expires", j_int(tok.expires));
            copy_oauth_extra(tok.extra, out);
        }
        oa_tok_free(&tok);
        return true;
    }

    if (strcmp(c->kind, "api_key") == 0) {
        jval_t *entry = NULL;
        if (!ak_get(c->name, &entry, err, err_n)) return false;
        if (!entry) {
            snprintf(err, err_n, "api key %s not found", c->name);
            return false;
        }
        const char *k = j_str_at(entry, "key");
        j_obj_set(out, "api_key", j_str(k));
        j_obj_set(out, "key", j_str(k));
        j_free(entry);
        return true;
    }

    if (strcmp(c->kind, "acp") == 0) {
        char dir[1024];
        acp_dir(c->name, dir, sizeof(dir));
        j_obj_set(out, "id", j_str(c->id));
        j_obj_set(out, "kind", j_str(c->kind));
        j_obj_set(out, "acp_dir", j_str(dir));
        char em[256];
        if (acp_email(c->name, em, sizeof(em))) {
            j_obj_set(out, "email", j_str(em));
        }
        return true;
    }

    snprintf(err, err_n, "unknown credential kind %s", c->kind);
    return false;
}

static bool set_aside_and_movable(const char *kind, const char *name) {
    char err[256];
    cred_list_t all = {0};
    if (!auth_routable_credentials(&all, err, sizeof(err))) return false;
    bool movable = false;
    for (size_t i = 0; i < all.len; i++) {
        const cred_t *c = &all.items[i];
        if (strcmp(c->kind, kind) == 0 && strcmp(c->name, name) == 0) {
            movable = c->refused && !auth_google_account(c->provider);
        }
    }
    cred_list_free(&all);
    return movable;
}

static bool sign_in_health(const char *id, const char *refresh, char *health, size_t n) {
    bool refused = false;
    char err[256];
    if (!auth_refused(id, refresh, &refused, err, sizeof(err))) snprintf(health, n, "%.127s", err);
    else if (refused) snprintf(health, n, "%s", auth_google_account(id) ? "needs sign-in (all Google accounts are stopped)" : "needs sign-in");
    return refused;
}

static void append_part(char *out, size_t n, const char *part) {
    size_t len = strlen(out);
    snprintf(out + len, n - len, "%s%s", len ? "; " : "", part);
}

static bool google_health(const cred_list_t *pool, const hold_list_t *holds, const unavail_list_t *unavail,
                          const char *id, int64_t now, char *health, size_t n) {
    const cred_t *c = auth_cred_by_id(pool, id);
    if (!c || !auth_google_login(c)) return false;
    if (strcmp(c->kind, "acp") == 0 && !c->ready) {
        snprintf(health, n, "needs sign-in%s", c->signed_out ? " (all Google accounts are stopped)" : "");
        return true;
    }
    google_stop_t stop = {0};
    auth_google_stop(pool, holds, unavail, NULL, now, &stop);
    if (stop.why == GOOGLE_RUNS) return false;
    if (c->refused) return true;
    bool own = strcmp(stop.id, id) == 0;
    if (stop.why == GOOGLE_DISABLED) {
        if (auth_disabled_hold(holds, id, now, NULL)) snprintf(health, n, "stopped: %s", AUTH_ENABLE_NOTE);
        else snprintf(health, n, "stopped: %s is %s", stop.id, AUTH_ENABLE_NOTE);
    } else if (stop.why == GOOGLE_REFUSED || stop.why == GOOGLE_SIGNED_OUT) {
        snprintf(health, n, "stopped: %s needs sign-in", stop.id);
    } else if (stop.why == GOOGLE_HELD) {
        char span[64];
        auth_span(stop.until - now, span, sizeof(span));
        snprintf(health, n, "stopped: %s%scall refused (402/403), ends in %s", own ? "" : stop.id, own ? "" : " ", span);
    } else {
        if (strcmp(health, "ready") == 0) health[0] = '\0';
        for (size_t i = 0; i < unavail->len; i++) {
            const unavail_t *u = &unavail->items[i];
            const cred_t *by = auth_cred_by_id(pool, u->id);
            if (!auth_google_account(u->id) || (by && !auth_google_login(by))) continue;
            char part[256];
            snprintf(part, sizeof(part), "%s stopped: model_not_found on %s", u->model, u->id);
            append_part(health, n, part);
        }
    }
    return true;
}

static jval_t *build_status_or_list(bool include_holds, char *err, size_t err_n) {
    login_list_t logins = {0};
    hold_list_t holds = {0};
    unavail_list_t unavail = {0};
    str_list_t order = {0};
    cred_list_t pool = {0};
    jval_t *keys = NULL;
    jval_t *res = NULL;

    if (!auth_load(&logins, err, err_n)) return NULL;
    if (!auth_holds(&holds, err, err_n)) goto done;
    if (!auth_models(&unavail, err, err_n)) goto done;
    if (!auth_names(&order, err, err_n)) goto done;
    if (!ak_read(&keys, err, err_n)) goto done;
    if (!auth_credentials(&pool, err, err_n)) goto done;

    int64_t now = now_ms();
    res = make_ok();
    j_obj_set(res, "now_ms", j_int(now));

    jval_t *arr = j_arr();
    jval_t *larr = j_arr();
    login_list_t ranked;
    if (auth_rank(&order, &logins, &ranked, err, err_n)) {
        for (size_t i = 0; i < ranked.len; i++) {
            const login_t *l = &ranked.items[i];
            char id[256];
            auth_id_for_login(l->name, id, sizeof(id));
            char health[128];
            auth_health(id, &holds, now, health, sizeof(health));
            bool refused = sign_in_health(id, l->refresh, health, sizeof(health));
            jval_t *item = j_obj();
            j_obj_set(item, "name", j_str(l->name));
            j_obj_set(item, "provider", j_str("anthropic"));
            j_obj_set(item, "kind", j_str("login"));
            j_obj_set(item, "id", j_str(id));
            j_obj_set(item, "expires", j_int(l->expires));
            j_obj_set(item, "health", j_str(health));
            j_arr_push(arr, item);

            const char *st = "expired";
            if (l->access[0] && l->expires > now) st = "ok";
            else if (l->refresh[0]) st = "expired-refreshable";
            if (refused) st = "needs-sign-in";
            jval_t *li = j_obj();
            j_obj_set(li, "name", j_str(l->name));
            j_obj_set(li, "provider", j_str("anthropic"));
            j_obj_set(li, "kind", j_str("login"));
            j_obj_set(li, "state", j_str(st));
            j_obj_set(li, "note", j_str(l->access[0] ? health : "pending"));
            j_arr_push(larr, li);
        }
        login_list_free(&ranked);
    }

    if (keys && keys->type == J_OBJ) {
        for (size_t i = 0; i < keys->obj_len; i++) {
            const char *name = keys->obj[i].key;
            const jval_t *entry = keys->obj[i].val;
            if (!entry || entry->type != J_OBJ) continue;
            const char *prov = ak_provider(name, entry);
            const char *type = j_str_at(entry, "type");
            if (!*type) type = "api_key";
            char id[256];
            auth_credential_id(prov, name, id, sizeof(id));
            char health[512];
            auth_health(id, &holds, now, health, sizeof(health));
            bool refused = strcmp(type, "oauth") == 0 && sign_in_health(id, j_str_at(entry, "refresh"), health, sizeof(health));
            bool stopped = google_health(&pool, &holds, &unavail, id, now, health, sizeof(health));

            jval_t *item = j_obj();
            j_obj_set(item, "name", j_str(name));
            j_obj_set(item, "provider", j_str(prov));
            j_obj_set(item, "kind", j_str(type));
            j_obj_set(item, "id", j_str(id));
            j_obj_set(item, "health", j_str(health));
            if (stopped) j_obj_set(item, "stopped", j_str(health));
            if (strcmp(type, "api_key") == 0) {
                char masked[64];
                ak_mask(j_str_at(entry, "key"), masked, sizeof(masked));
                j_obj_set(item, "masked", j_str(masked));

                jval_t *li = j_obj();
                j_obj_set(li, "name", j_str(name));
                j_obj_set(li, "provider", j_str(prov));
                j_obj_set(li, "kind", j_str("key"));
                j_obj_set(li, "state", j_str("ok"));
                j_obj_set(li, "note", j_str(masked));
                j_arr_push(larr, li);
            } else if (strcmp(type, "oauth") == 0) {
                int64_t exp = 0;
                j_int_at(entry, "expires", &exp);
                j_obj_set(item, "expires", j_int(exp));

                const char *acc = j_str_at(entry, "access");
                const char *ref = j_str_at(entry, "refresh");
                const char *st = "expired";
                if (acc[0] && (exp == 0 || exp > now)) st = "ok";
                else if (ref[0]) st = "expired-refreshable";
                if (stopped) st = "stopped";
                if (refused) st = "needs-sign-in";
                jval_t *li = j_obj();
                j_obj_set(li, "name", j_str(name));
                j_obj_set(li, "provider", j_str(prov));
                j_obj_set(li, "kind", j_str("oauth"));
                j_obj_set(li, "state", j_str(st));
                j_obj_set(li, "note", j_str(health));
                j_arr_push(larr, li);
            } else if (strcmp(type, "acp") == 0) {
                char note[256];
                acp_note(name, note, sizeof(note));
                j_obj_set(item, "note", j_str(note));
            }
            j_arr_push(arr, item);
        }
    }

    j_obj_set(res, "credentials", arr);
    j_obj_set(res, "logins", larr);
    j_obj_set(res, "count", j_int((int64_t)arr->arr_len));

    if (include_holds) {
        jval_t *harr = j_arr();
        for (size_t i = 0; i < holds.len; i++) {
            if (holds.items[i].until <= now) continue;
            jval_t *ho = j_obj();
            j_obj_set(ho, "id", j_str(holds.items[i].id));
            j_obj_set(ho, "model", j_str(holds.items[i].model));
            j_obj_set(ho, "until", j_int(holds.items[i].until));
            j_obj_set(ho, "remaining_ms", j_int(holds.items[i].until - now));
            j_obj_set(ho, "reason", j_str(holds.items[i].disabled ? "disabled" : holds.items[i].stop ? "stop" : "limit"));
            j_arr_push(harr, ho);
        }
        disabled_note_t note = {0};
        if (auth_google_note(&holds, &note)) {
            j_obj_set(res, "disabled_id", j_str(note.id));
            j_obj_set(res, "disabled_by", j_str(note.by));
            j_obj_set(res, "disabled_at", j_int(note.at));
        }
        j_obj_set(res, "holds", harr);

        jval_t *uarr = j_arr();
        for (size_t i = 0; i < unavail.len; i++) {
            jval_t *uo = j_obj();
            j_obj_set(uo, "id", j_str(unavail.items[i].id));
            j_obj_set(uo, "model", j_str(unavail.items[i].model));
            j_arr_push(uarr, uo);
        }
        j_obj_set(res, "unavailable", uarr);
    }

done:
    cred_list_free(&pool);
    j_free(keys);
    str_list_free(&order);
    unavail_list_free(&unavail);
    hold_list_free(&holds);
    login_list_free(&logins);
    return res;
}

static bool parse_routes_from_req(const jval_t *req, route_cand_t **out_routes, size_t *out_cnt, char *err, size_t err_n) {
    *out_routes = NULL;
    *out_cnt = 0;
    const char *op = j_str_at(req, "op");
    if (strcmp(op, "token") == 0) {
        const char *prov = j_str_at(req, "provider");
        const char *mod = j_str_at(req, "model");
        if (!prov[0]) {
            snprintf(err, err_n, "token requires provider");
            return false;
        }
        if (strlen(prov) >= sizeof(((route_cand_t *)0)->provider) ||
            strlen(mod) >= sizeof(((route_cand_t *)0)->model)) {
            snprintf(err, err_n, "route provider/model too long");
            return false;
        }
        route_cand_t *rc = calloc(1, sizeof(*rc));
        rc->rank = 0;
        snprintf(rc->provider, sizeof(rc->provider), "%s", prov);
        snprintf(rc->model, sizeof(rc->model), "%s", mod);
        *out_routes = rc;
        *out_cnt = 1;
        return true;
    }

    jval_t *rarr = j_obj_get(req, "routes");
    if (!rarr || rarr->type != J_ARR || rarr->arr_len == 0) {
        snprintf(err, err_n, "route requires non-empty routes array");
        return false;
    }
    route_cand_t *rcs = calloc(rarr->arr_len, sizeof(*rcs));
    for (size_t i = 0; i < rarr->arr_len; i++) {
        const jval_t *it = rarr->arr[i];
        if (!it || it->type != J_OBJ) {
            free(rcs);
            snprintf(err, err_n, "invalid route entry");
            return false;
        }
        const char *prov = j_str_at(it, "provider");
        const char *mod = j_str_at(it, "model");
        if (!prov[0]) {
            free(rcs);
            snprintf(err, err_n, "route entry missing provider");
            return false;
        }
        if (strlen(prov) >= sizeof(rcs[i].provider) ||
            strlen(mod) >= sizeof(rcs[i].model)) {
            free(rcs);
            snprintf(err, err_n, "route provider/model too long");
            return false;
        }
        int64_t rnk = (int64_t)i;
        j_int_at(it, "rank", &rnk);
        rcs[i].rank = rnk;
        snprintf(rcs[i].provider, sizeof(rcs[i].provider), "%s", prov);
        snprintf(rcs[i].model, sizeof(rcs[i].model), "%s", mod);
    }
    *out_routes = rcs;
    *out_cnt = rarr->arr_len;
    return true;
}

static bool only_known(const jval_t *req, const route_cand_t *routes, const cred_list_t *pool, char *err, size_t err_n) {
    const jval_t *only = j_obj_get(req, "only");
    if (!only || only->type == J_NULL || (only->type == J_STR && !only->s[0])) return true;
    if (only->type != J_STR) {
        snprintf(err, err_n, "only must be a string");
        return false;
    }
    bool any = false;
    bool token = strcmp(j_str_at(req, "op"), "token") == 0;
    for (const char *p = only->s; *p;) {
        size_t len = strcspn(p, ",");
        if (len) {
            char id[256];
            snprintf(id, sizeof(id), "%.*s", (int)len, p);
            const cred_t *c = len < sizeof(id) ? auth_cred_by_id(pool, id) : NULL;
            if (!c || (token && strcmp(c->provider, routes[0].provider) != 0)) {
                snprintf(err, err_n, "--only: no %.100s login '%.200s'; use <provider>:<name>", token ? routes[0].provider : "such", id);
                return false;
            }
            any = true;
        }
        p += len + (p[len] == ',');
    }
    if (!any) snprintf(err, err_n, "--only names no login; use <provider>:<name>");
    return any;
}

static bool eval_route_plan(const jval_t *req,
                            bool restricted,
                            policy_res_t *pres_out,
                            cred_t *selected_cred_out,
                            bool *has_cred_out,
                            char *err,
                            size_t err_n) {
    *has_cred_out = false;
    memset(selected_cred_out, 0, sizeof(*selected_cred_out));
    memset(pres_out, 0, sizeof(*pres_out));
    pres_out->route_rank = -1;
    pres_out->http_status = 404;

    route_cand_t *routes = NULL;
    size_t route_cnt = 0;
    if (!parse_routes_from_req(req, &routes, &route_cnt, err, err_n)) return false;

    bool ok = false;
    cred_list_t ordered_creds = {0};
    hold_list_t holds = {0};
    unavail_list_t unavail = {0};

    if (!auth_routable_credentials(&ordered_creds, err, err_n) ||
        !auth_holds(&holds, err, err_n) ||
        !auth_models(&unavail, err, err_n)) {
        goto done;
    }

    if (!only_known(req, routes, &ordered_creds, err, err_n)) goto done;

    int64_t now = now_ms();
    int64_t req_now = 0;
    if (!restricted && j_int_at(req, "now_ms", &req_now) && req_now > 0) now = req_now;

    route_req_t rr;
    memset(&rr, 0, sizeof(rr));
    rr.now_ms = now;
    rr.routes = routes;
    rr.route_cnt = route_cnt;
    rr.exclude_provider = j_str_at(req, "exclude_provider");
    rr.prefer_id = j_str_at(req, "prefer");
    rr.top_id = j_str_at(req, "top");
    rr.rotate_from_id = j_str_at(req, "rotate_from");
    rr.only_id = j_str_at(req, "only");
    rr.pool = &ordered_creds;
    rr.holds = &holds;
    rr.unavail = &unavail;

    if (strchr(rr.only_id, ',')) {
        char order[1024];
        if (strcmp(j_str_at(req, "op"), "token") != 0) {
            snprintf(err, err_n, "an ordered only list is for token, not route");
            ok = false;
        } else if (strlen(rr.only_id) >= sizeof(order)) {
            snprintf(err, err_n, "only list too long");
            ok = false;
        } else {
            snprintf(order, sizeof(order), "%s", rr.only_id);
            ok = true;
            bool any_held = false;
            policy_res_t held;
            memset(&held, 0, sizeof(held));
            int rank = 0;
            char *save = NULL;
            for (char *id = strtok_r(order, ",", &save); id && ok; id = strtok_r(NULL, ",", &save), rank++) {
                rr.only_id = id;
                ok = policy_route(&rr, pres_out, err, err_n);
                if (!ok || pres_out->has_selected) {
                    if (ok && rank > 0) pres_out->is_fallback = true;
                    any_held = false;
                    break;
                }
                if (pres_out->disabled) {
                    any_held = false;
                    break;
                }
                int64_t until = 0;
                if (auth_disabled_hold(&holds, id, now, &until)) {
                    pres_out->disabled = true;
                    pres_out->http_status = 429;
                    pres_out->retry_ms = until - now;
                    pres_out->retry_s = (pres_out->retry_ms + 999) / 1000;
                    pres_out->acp_unsigned = false;
                    snprintf(pres_out->held_id, sizeof(pres_out->held_id), "%s", id);
                    any_held = false;
                    break;
                }
                if (pres_out->http_status != 429) {
                    bool moves_on = false;
                    for (size_t i = 0; i < ordered_creds.len; i++) {
                        const cred_t *c = &ordered_creds.items[i];
                        if (strcmp(c->id, id) == 0 && c->refused && !auth_google_account(c->provider)) moves_on = true;
                    }
                    if (moves_on) continue;
                    any_held = false;
                    break;
                }
                if (!any_held || pres_out->retry_ms < held.retry_ms) held = *pres_out;
                any_held = true;
            }
            if (ok && any_held) *pres_out = held;
        }
    } else {
        ok = policy_route(&rr, pres_out, err, err_n);
    }
    if (ok && pres_out->has_selected) {
        for (size_t i = 0; i < ordered_creds.len; i++) {
            if (strcmp(ordered_creds.items[i].name, pres_out->selected_id) == 0 &&
                strcmp(ordered_creds.items[i].provider, pres_out->provider) == 0) {
                selected_cred_out->name = strdup(ordered_creds.items[i].name);
                selected_cred_out->provider = strdup(ordered_creds.items[i].provider);
                selected_cred_out->id = strdup(ordered_creds.items[i].id);
                selected_cred_out->kind = strdup(ordered_creds.items[i].kind);
                selected_cred_out->ready = ordered_creds.items[i].ready;
                *has_cred_out = true;
                break;
            }
        }
    }

done:
    unavail_list_free(&unavail);
    hold_list_free(&holds);
    cred_list_free(&ordered_creds);
    free(routes);
    return ok;
}

static void cred_single_free(cred_t *c) {
    free(c->name);
    free(c->provider);
    free(c->id);
    free(c->kind);
    memset(c, 0, sizeof(*c));
}

static void route_base(jval_t *res, const policy_res_t *pres) {
    j_obj_set(res, "http_status", j_int(pres->http_status));
    j_obj_set(res, "retry_ms", j_int(pres->retry_ms));
    j_obj_set(res, "retry_s", j_int(pres->retry_s));
    j_obj_set(res, "primary_retry_ms", j_int(pres->primary_retry_ms));
    j_obj_set(res, "is_fallback", j_bool(pres->is_fallback));
    j_obj_set(res, "route_rank", j_int(pres->route_rank));
    j_obj_set(res, "ready_cnt", j_int(pres->ready_cnt));
}

static void route_selected(jval_t *res, const policy_res_t *pres) {
    j_obj_set(res, "provider", j_str(pres->provider));
    j_obj_set(res, "model", j_str(pres->model));
    j_obj_set(res, "login_id", j_str(pres->selected_id));
    j_obj_set(res, "login", j_str(pres->selected_id));
}

static jval_t *build_route_response(const policy_res_t *pres, const cred_t *cred, bool has_cred, bool refresh_sync, char *err, size_t err_n) {
    if (!pres->has_selected && pres->acp_unsigned) {
        jval_t *res = make_err("no signed-in " ACP_PROVIDER " account; run: auth-router login " ACP_PROVIDER " <name>");
        j_obj_set(res, "reason", j_str("not_signed_in"));
        j_obj_set(res, "provider", j_str(ACP_PROVIDER));
        j_obj_set(res, "http_status", j_int(pres->http_status));
        j_obj_set(res, "retry_ms", j_int(0));
        j_obj_set(res, "retry", j_int(0));
        return res;
    }
    if (!pres->has_selected && (pres->stop == GOOGLE_REFUSED || pres->stop == GOOGLE_SIGNED_OUT)) {
        char msg[512];
        snprintf(msg, sizeof(msg), "%s: %s; no other Google account is used until it is signed in again or removed", pres->held_id,
                 pres->stop == GOOGLE_REFUSED ? "Google refused this login (invalid_grant), which can mean a ban" : "needs sign-in (signed out)");
        jval_t *res = make_err(msg);
        j_obj_set(res, "reason", j_str("sign_in"));
        j_obj_set(res, "held_id", j_str(pres->held_id));
        j_obj_set(res, "http_status", j_int(pres->http_status));
        j_obj_set(res, "retry_ms", j_int(0));
        j_obj_set(res, "retry", j_int(0));
        return res;
    }
    jval_t *res = make_ok();
    route_base(res, pres);
    if (pres->has_selected && has_cred) {
        route_selected(res, pres);
        if (!fill_cred_secret(cred, res, refresh_sync, err, err_n)) {
            j_free(res);
            return NULL;
        }
    } else {
        j_obj_set(res, "provider", j_str(""));
        j_obj_set(res, "model", j_str(""));
        j_obj_set(res, "login_id", j_str(""));
        j_obj_set(res, "error", j_str("no login can serve the call"));
        j_obj_set(res, "retry", j_int(pres->retry_s));
        j_obj_set(res, "status", j_int(pres->http_status));
        if (pres->disabled) {
            j_obj_set(res, "reason", j_str("disabled"));
            disabled_note_t note = {0};
            hold_list_t held = {0};
            bool noted = auth_google_account(pres->held_id) &&
                         auth_holds(&held, err, err_n) && auth_google_note(&held, &note);
            hold_list_free(&held);
            j_obj_set(res, "held_id", j_str(noted ? note.id : pres->held_id));
            if (noted) {
                j_obj_set(res, "held_by", j_str(note.by));
                j_obj_set(res, "held_at", j_int(note.at));
            }
        } else if (pres->stop == GOOGLE_HELD || pres->stop == GOOGLE_NO_MODEL) {
            bool held = pres->stop == GOOGLE_HELD;
            char msg[256];
            snprintf(msg, sizeof(msg), "%s: Google %s; no other Google account is used", pres->held_id,
                     held ? "refused the call (402/403)" : "answered model_not_found");
            j_obj_set(res, "error", j_str(msg));
            j_obj_set(res, "reason", j_str(held ? "refused_call" : "model_not_found"));
            j_obj_set(res, "held_id", j_str(pres->held_id));
        }
    }
    return res;
}

static void free_headers(kv_t *hdrs, size_t hcnt) {
    for (size_t j = 0; j < hcnt; j++) {
        free(hdrs[j].k);
        free(hdrs[j].v);
    }
}

typedef struct {
    const char *op;
    const jval_t *req;
} order_set_ctx_t;

typedef struct {
    const char *prov;
    char rotated[256];
} order_rotate_ctx_t;

static bool order_remove_cb(const str_list_t *cur, str_list_t *next, void *ctx, char *err, size_t err_n) {
    const char *name = (const char *)ctx;
    (void)err;
    (void)err_n;
    for (size_t i = 0; i < cur->len; i++) {
        if (strcmp(cur->items[i], name) != 0) str_list_push(next, cur->items[i]);
    }
    return true;
}

static bool order_set_cb(const str_list_t *cur, str_list_t *next, void *ctx, char *err, size_t err_n) {
    order_set_ctx_t *c = (order_set_ctx_t *)ctx;
    cred_list_t all = {0};
    if (!auth_credentials(&all, err, err_n)) return false;
    str_list_t known = {0};
    for (size_t i = 0; i < all.len; i++) {
        str_list_push(&known, all.items[i].name);
    }
    cred_list_free(&all);
    bool ok = false;

    if (strcmp(c->op, "top") == 0) {
        const char *n = j_str_at(c->req, "name");
        if (!n[0] || strchr(n, '\n') || strchr(n, '\r') || !str_list_has(&known, n)) {
            snprintf(err, err_n, "top requires a known credential name");
            goto done;
        }
        str_list_push(next, n);
    } else {
        jval_t *names_arr = j_obj_get(c->req, "names");
        if (!names_arr || names_arr->type != J_ARR || names_arr->arr_len == 0) {
            snprintf(err, err_n, "order requires names array");
            goto done;
        }
        for (size_t i = 0; i < names_arr->arr_len; i++) {
            const jval_t *item = names_arr->arr[i];
            if (!item || item->type != J_STR || !item->s[0] ||
                strchr(item->s, '\n') || strchr(item->s, '\r')) {
                snprintf(err, err_n, "order contains invalid credential name");
                goto done;
            }
            if (!str_list_has(&known, item->s)) {
                snprintf(err, err_n, "unknown credential name: %s", item->s);
                goto done;
            }
            if (str_list_has(next, item->s)) {
                snprintf(err, err_n, "duplicate credential name: %s", item->s);
                goto done;
            }
            str_list_push(next, item->s);
        }
    }
    for (size_t i = 0; i < cur->len; i++) {
        if (str_list_has(&known, cur->items[i]) && !str_list_has(next, cur->items[i])) {
            str_list_push(next, cur->items[i]);
        }
    }
    ok = true;
done:
    str_list_free(&known);
    return ok;
}

static bool order_rotate_cb(const str_list_t *cur, str_list_t *next, void *ctx, char *err, size_t err_n) {
    order_rotate_ctx_t *c = (order_rotate_ctx_t *)ctx;
    cred_list_t all = {0};
    cred_list_t picked = {0};
    if (!auth_credentials(&all, err, err_n)) return false;
    if (!auth_credential_pick(cur, &all, &picked, err, err_n)) {
        cred_list_free(&all);
        return false;
    }
    const char *first_match = NULL;
    for (size_t i = 0; i < picked.len; i++) {
        if (c->prov[0] && strcmp(picked.items[i].provider, c->prov) != 0) {
            str_list_push(next, picked.items[i].name);
        } else if (!first_match) {
            first_match = picked.items[i].name;
        } else {
            str_list_push(next, picked.items[i].name);
        }
    }
    if (first_match) {
        str_list_push(next, first_match);
        snprintf(c->rotated, sizeof(c->rotated), "%s", first_match);
    }
    cred_list_free(&picked);
    cred_list_free(&all);
    return true;
}

static jval_t *exec_non_route_op(const jval_t *req, int64_t started_ms, bool bg_refresh) {
    const char *op = j_str_at(req, "op");
    char err[512];
    err[0] = '\0';

    if (strcmp(op, "ping") == 0) {
        jval_t *r = make_ok();
        j_obj_set(r, "pid", j_int((int64_t)getpid()));
        j_obj_set(r, "uptime_ms", j_int(started_ms > 0 ? (now_ms() - started_ms) : 0));
        j_obj_set(r, "bg_refresh", j_bool(bg_refresh));
        return r;
    }

    if (strcmp(op, "status") == 0) {
        jval_t *r = build_status_or_list(true, err, sizeof(err));
        return r ? r : make_err(err);
    }

    if (strcmp(op, "list") == 0) {
        jval_t *r = build_status_or_list(false, err, sizeof(err));
        return r ? r : make_err(err);
    }

    if (strcmp(op, "cool") == 0) {
        const char *id = j_str_at(req, "id");
        const char *model = j_str_at(req, "model");
        const char *body = j_str_at(req, "body");
        if (!id[0] || strchr(id, '\t') || strchr(id, '\r') || strchr(id, '\n')) {
            return make_err("invalid credential id");
        }
        char resolved_id[256];
        snprintf(resolved_id, sizeof(resolved_id), "%s", id);
        cred_list_t creds = {0};
        if (auth_credentials(&creds, err, sizeof(err))) {
            bool exact = false;
            for (size_t i = 0; i < creds.len; i++) {
                if (strcmp(creds.items[i].id, id) == 0) {
                    exact = true;
                    break;
                }
            }
            if (!exact) {
                for (size_t i = 0; i < creds.len; i++) {
                    if (strcmp(creds.items[i].name, id) == 0) {
                        snprintf(resolved_id, sizeof(resolved_id), "%s", creds.items[i].id);
                        break;
                    }
                }
            }
            cred_list_free(&creds);
        }
        err[0] = '\0';

        int64_t status = 429;
        j_int_at(req, "status", &status);
        int64_t cooldown_ms = AUTH_COOLDOWN_MS;
        bool has_custom_cooldown = false;
        const char *dur = j_str_at(req, "duration");
        if (dur[0]) {
            if (!parse_duration_ms(dur, &cooldown_ms)) {
                return make_err("invalid cooldown duration");
            }
            has_custom_cooldown = true;
        } else if (j_int_at(req, "cooldown_ms", &cooldown_ms)) {
            has_custom_cooldown = true;
        }

        const char *reason = j_str_at(req, "reason");
        if (reason[0]) {
            if (strcmp(reason, "disabled") != 0) return make_err("cool reason must be disabled");
            if (!has_custom_cooldown) return make_err("a disabled hold needs a duration");
            if (!auth_disable(resolved_id, model, j_str_at(req, "by"), cooldown_ms, err, sizeof(err))) return make_err(err);
            jval_t *r = make_ok();
            j_obj_set(r, "id", j_str(resolved_id));
            j_obj_set(r, "model", j_str(model));
            j_obj_set(r, "disabled", j_bool(true));
            j_obj_set(r, "retry", j_bool(false));
            j_obj_set(r, "cooldown_ms", j_int(cooldown_ms));
            return r;
        }

        kv_t hdrs[128];
        size_t hcnt = 0;
        jval_t *harr = j_obj_get(req, "headers");
        if (harr) {
            if (harr->type != J_ARR) return make_err("headers must be a JSON array");
            if (harr->arr_len > 128) return make_err("too many headers");
            for (size_t i = 0; i < harr->arr_len; i++) {
                jval_t *it = harr->arr[i];
                if (!it || it->type != J_STR) {
                    free_headers(hdrs, hcnt);
                    return make_err("header entry must be a string");
                }
                size_t slen = strlen(it->s);
                if (slen > 2048) {
                    free_headers(hdrs, hcnt);
                    return make_err("header entry too long");
                }
                const char *eq = strchr(it->s, '=');
                if (!eq || eq == it->s) continue;
                size_t klen = (size_t)(eq - it->s);
                char *kbuf = (char *)malloc(klen + 1);
                char *vbuf = (char *)malloc(strlen(eq + 1) + 1);
                if (!kbuf || !vbuf) {
                    free(kbuf);
                    free(vbuf);
                    free_headers(hdrs, hcnt);
                    return make_err("out of memory");
                }
                for (size_t k = 0; k < klen; k++) {
                    unsigned char ch = (unsigned char)it->s[k];
                    kbuf[k] = (ch >= 'A' && ch <= 'Z') ? (char)(ch - 'A' + 'a') : (char)ch;
                }
                kbuf[klen] = '\0';
                strcpy(vbuf, eq + 1);
                hdrs[hcnt].k = kbuf;
                hdrs[hcnt].v = vbuf;
                hcnt++;
            }
        }

        bool limited = false;
        bool ok = auth_limit(resolved_id, model, (int)status, hdrs, hcnt, cooldown_ms, &limited, err, sizeof(err));
        free_headers(hdrs, hcnt);
        if (!ok) return make_err(err);

        bool missing = false;
        bool disallowed = false;
        if (body[0]) {
            if (!auth_model_missing(resolved_id, model, (int)status, body, &missing, err, sizeof(err))) {
                return make_err(err);
            }
            int64_t auth_cd = has_custom_cooldown ? cooldown_ms : AUTH_OAUTH_DISALLOWED_COOLDOWN_MS;
            if (!auth_oauth_disallowed(resolved_id, (int)status, body, auth_cd, &disallowed, err, sizeof(err))) {
                return make_err(err);
            }
            if (disallowed) cooldown_ms = auth_cd;
        }

        jval_t *r = make_ok();
        j_obj_set(r, "id", j_str(resolved_id));
        j_obj_set(r, "model", j_str(model));
        j_obj_set(r, "limited", j_bool(limited));
        j_obj_set(r, "retry", j_bool(limited || missing || disallowed));
        j_obj_set(r, "cooldown_ms", j_int(cooldown_ms));
        return r;
    }

    if (strcmp(op, "enable") == 0) {
        if (strcmp(j_str_at(req, "provider"), "google") != 0) return make_err("enable takes: google");
        str_list_t ended = {0};
        if (!auth_enable_google(&ended, err, sizeof(err))) {
            str_list_free(&ended);
            return make_err(err);
        }
        jval_t *r = make_ok();
        jval_t *arr = j_arr();
        for (size_t i = 0; i < ended.len; i++) j_arr_push(arr, j_str(ended.items[i]));
        j_obj_set(r, "enabled", arr);
        str_list_free(&ended);
        return r;
    }

    if (strcmp(op, "add") == 0) {
        const char *prov = j_str_at(req, "provider");
        const char *name = j_str_at(req, "name");
        const char *key = j_str_at(req, "key");
        if (!prov[0]) return make_err("add requires provider");
        if (!name[0]) name = prov;
        if (!key[0]) return make_err("add requires key");
        if (!ak_set_named(prov, name, key, err, sizeof(err))) return make_err(err);
        char cid[256];
        auth_credential_id(prov, name, cid, sizeof(cid));
        auth_forget(cid, err, sizeof(err));
        jval_t *r = make_ok();
        j_obj_set(r, "name", j_str(name));
        j_obj_set(r, "provider", j_str(prov));
        j_obj_set(r, "id", j_str(cid));
        return r;
    }

    if (strcmp(op, "remove") == 0) {
        const char *name = j_str_at(req, "name");
        if (!name[0]) return make_err("remove requires name");
        bool is_l = false;
        if (!auth_is_login(name, &is_l, err, sizeof(err))) return make_err(err);
        if (is_l) {
            if (!auth_remove_login(name, err, sizeof(err))) return make_err(err);
            char cid[256];
            auth_id_for_login(name, cid, sizeof(cid));
            auth_forget(cid, err, sizeof(err));
        } else {
            jval_t *e = NULL;
            if (!ak_get(name, &e, err, sizeof(err))) return make_err(err);
            if (!e) return make_err("credential not found");
            char cid[256];
            auth_credential_id(ak_provider(name, e), name, cid, sizeof(cid));
            bool is_acp = acp_is(name, e);
            j_free(e);
            if (is_acp) acp_free(name, err, sizeof(err));
            if (!ak_remove(name, err, sizeof(err))) return make_err(err);
            auth_forget(cid, err, sizeof(err));
        }
        auth_order_update(order_remove_cb, (void *)name, err, sizeof(err));
        jval_t *r = make_ok();
        j_obj_set(r, "removed", j_str(name));
        return r;
    }

    if (strcmp(op, "order") == 0 || strcmp(op, "top") == 0) {
        order_set_ctx_t ctx = { .op = op, .req = req };
        if (!auth_order_update(order_set_cb, &ctx, err, sizeof(err))) return make_err(err);
        return make_ok();
    }

    if (strcmp(op, "rotate") == 0) {
        order_rotate_ctx_t ctx;
        memset(&ctx, 0, sizeof(ctx));
        ctx.prov = j_str_at(req, "provider");
        if (!auth_order_update(order_rotate_cb, &ctx, err, sizeof(err))) return make_err(err);
        jval_t *r = make_ok();
        if (ctx.rotated[0]) j_obj_set(r, "rotated", j_str(ctx.rotated));
        return r;
    }

    if (strcmp(op, "forget") == 0) {
        const char *id = j_str_at(req, "id");
        if (!id[0]) return make_err("forget requires id");
        if (!auth_forget(id, err, sizeof(err))) return make_err(err);
        return make_ok();
    }

    if (strcmp(op, "unavail") == 0) {
        const char *id = j_str_at(req, "id");
        const char *model = j_str_at(req, "model");
        if (!id[0] || !model[0]) return make_err("unavail requires id and model");
        if (!auth_model_update(id, model, true, err, sizeof(err))) {
            return make_err(err);
        }
        jval_t *r = make_ok();
        j_obj_set(r, "marked", j_bool(true));
        return r;
    }

    if (strcmp(op, "export") == 0) {
        login_list_t logins = {0};
        jval_t *keys = NULL;
        if (!auth_load(&logins, err, sizeof(err))) return make_err(err);
        if (!ak_read(&keys, err, sizeof(err))) {
            login_list_free(&logins);
            return make_err(err);
        }
        jval_t *r = make_ok();
        jval_t *larr = j_arr();
        for (size_t i = 0; i < logins.len; i++) {
            jval_t *lo = j_obj();
            j_obj_set(lo, "name", j_str(logins.items[i].name));
            j_obj_set(lo, "access", j_str(logins.items[i].access));
            j_obj_set(lo, "refresh", j_str(logins.items[i].refresh));
            j_obj_set(lo, "expires", j_int(logins.items[i].expires));
            j_arr_push(larr, lo);
        }
        j_obj_set(r, "logins", larr);
        j_obj_set(r, "keys", keys ? keys : j_obj());
        login_list_free(&logins);
        return r;
    }

    return make_err("unknown op");
}

static bool plan_locked(const jval_t *req, bool restricted, policy_res_t *pres, cred_t *cred, bool *has_cred, char *err, size_t err_n) {
    char lock_path[1088];
    state_path("/router.lock", lock_path, sizeof(lock_path));
    int lfd = -1;
    if (!file_lock(lock_path, &lfd, err, err_n)) return false;
    bool ok = eval_route_plan(req, restricted, pres, cred, has_cred, err, err_n);
    file_unlock(lfd);
    return ok;
}

static jval_t *route_direct(const jval_t *req, bool restricted) {
    char err[512];
    err[0] = '\0';
    for (int tries = 0; tries < 64; tries++) {
        policy_res_t pres;
        cred_t cred;
        bool has_cred = false;
        if (!plan_locked(req, restricted, &pres, &cred, &has_cred, err, sizeof(err))) return make_err(err);
        jval_t *res = build_route_response(&pres, &cred, has_cred, true, err, sizeof(err));
        if (!has_cred) return res ? res : make_err(err);
        if (!res) {
            bool moves_on = set_aside_and_movable(cred.kind, cred.name);
            cred_single_free(&cred);
            if (moves_on) continue;
            return make_err(err);
        }
        policy_res_t again;
        cred_t cred_again;
        bool has_again = false;
        bool ok = plan_locked(req, restricted, &again, &cred_again, &has_again, err, sizeof(err));
        bool stands = ok && has_again && strcmp(cred_again.id, cred.id) == 0;
        cred_single_free(&cred);
        cred_single_free(&cred_again);
        if (stands) return res;
        j_free(res);
        if (!ok) return make_err(err);
    }
    return make_err("routing changed while renewing; ask again");
}

jval_t *router_exec_direct(const jval_t *req, bool restricted) {
    if (!req || req->type != J_OBJ) return make_err("request must be a JSON object");
    const char *op = NULL;
    const char *rej = request_reject(req, restricted, &op);
    if (rej) return make_err(rej);
    if (strcmp(op, "quota") == 0) {
        jval_t *q = quota_collect();
        quota_cache_absorb(q);
        return q;
    }
    if (strcmp(op, "token") == 0 || strcmp(op, "route") == 0) return route_direct(req, restricted);

    char lock_path[1088];
    char err[512];
    err[0] = '\0';
    state_path("/router.lock", lock_path, sizeof(lock_path));
    int lfd = -1;
    if (!file_lock(lock_path, &lfd, err, sizeof(err))) {
        return make_err(err);
    }

    jval_t *res = exec_non_route_op(req, 0, false);
    file_unlock(lfd);
    return res;
}

typedef struct {
    int fd;
    uint64_t conn_id;
    bool restricted;
    bool eof_read;
    int64_t last_activity_ms;
    sb_t inbuf;
    sb_t outbuf;
    size_t out_off;
    bool waiting_refresh;
} client_t;

typedef struct {
    int client_idx;
    uint64_t conn_id;
    jval_t *req;
} refresh_waiter_t;

typedef struct {
    bool active;
    char kind[32];
    char name[128];
    pid_t pid;
    int pipe_fd;
    sb_t result_buf;
    refresh_waiter_t waiters[MAX_WAITERS];
    size_t waiter_cnt;
} refresh_job_t;

static refresh_waiter_t *add_waiter(refresh_job_t *jobs, int jidx, int cidx, uint64_t conn_id) {
    if (jidx < 0 || jobs[jidx].waiter_cnt >= MAX_WAITERS) return NULL;
    refresh_waiter_t *w = &jobs[jidx].waiters[jobs[jidx].waiter_cnt++];
    memset(w, 0, sizeof(*w));
    w->client_idx = cidx;
    w->conn_id = conn_id;
    return w;
}

static void client_close(client_t *c) {
    if (c->fd >= 0) close(c->fd);
    c->fd = -1;
    c->conn_id = 0;
    c->restricted = false;
    c->eof_read = false;
    c->last_activity_ms = 0;
    c->waiting_refresh = false;
    c->out_off = 0;
    sb_free(&c->inbuf);
    sb_free(&c->outbuf);
}

static void client_queue_json(client_t *c, const jval_t *v) {
    if (c->fd < 0) return;
    char *s = j_show(v);
    if (s) {
        size_t slen = strlen(s);
        if (c->outbuf.len + slen + 1 > MAX_OUTBUF_BYTES) {
            free(s);
            client_close(c);
            return;
        }
        sb_putn(&c->outbuf, s, slen);
        sb_putc(&c->outbuf, '\n');
        free(s);
    }
}

static void client_queue_err(client_t *c, const char *msg) {
    jval_t *er = make_err(msg);
    client_queue_json(c, er);
    j_free(er);
}

static int find_job(refresh_job_t *jobs, const char *kind, const char *name) {
    for (int i = 0; i < MAX_JOBS; i++) {
        if (jobs[i].active && strcmp(jobs[i].kind, kind) == 0 && strcmp(jobs[i].name, name) == 0) {
            return i;
        }
    }
    return -1;
}

static void write_json_fd(int fd, const jval_t *v) {
    char *s = j_show(v);
    if (!s) return;
    write_all(fd, s, strlen(s));
    free(s);
}

static int start_refresh_job(refresh_job_t *jobs, const char *kind, const char *name, int64_t lead_ms, char *err, size_t err_n) {
    int slot = -1;
    for (int i = 0; i < MAX_JOBS; i++) {
        if (!jobs[i].active) {
            slot = i;
            break;
        }
    }
    if (slot < 0) {
        snprintf(err, err_n, "too many concurrent refreshes");
        return -1;
    }

    int pfd[2];
    if (pipe(pfd) != 0) {
        snprintf(err, err_n, "pipe: %s", strerror(errno));
        return -1;
    }
    set_cloexec(pfd[0]);
    set_cloexec(pfd[1]);

    pid_t pid = fork();
    if (pid < 0) {
        close(pfd[0]);
        close(pfd[1]);
        snprintf(err, err_n, "fork: %s", strerror(errno));
        return -1;
    }

    if (pid == 0) {
        signal(SIGINT, SIG_DFL);
        signal(SIGTERM, SIG_DFL);
        close_fds_except(pfd[1]);
        if (strcmp(kind, "quota") == 0) {
            jval_t *q = quota_collect();
            write_json_fd(pfd[1], q);
            j_free(q);
            close(pfd[1]);
            _exit(0);
        }
        jval_t *out = j_obj();
        char werr[512];
        werr[0] = '\0';
        bool ok = false;

        if (strcmp(kind, "login") == 0) {
            login_list_t logins = {0};
            if (auth_load(&logins, werr, sizeof(werr))) {
                const login_t *found = login_find(&logins, name);
                if (found) {
                    login_t fresh;
                    if (auth_fresh(found, &fresh, werr, sizeof(werr))) {
                        login_free(&fresh);
                        ok = true;
                    }
                }
                login_list_free(&logins);
            }
        } else if (strcmp(kind, "oauth") == 0) {
            oa_tok_t tok;
            bool found = false;
            if (oa_load(name, &tok, &found, werr, sizeof(werr)) && found) {
                oa_tok_t fresh;
                int64_t margin = lead_ms > 60000 ? lead_ms : 60000;
                if (oa_freshen_at(name, &tok, now_ms() + margin, &fresh, werr, sizeof(werr))) {
                    oa_tok_free(&fresh);
                    ok = true;
                }
                oa_tok_free(&tok);
            }
        }
        if (ok) j_obj_set(out, "ok", j_bool(true));

        if (!ok) {
            j_obj_set(out, "ok", j_bool(false));
            j_obj_set(out, "error", j_str(werr[0] ? werr : "refresh failed"));
        }

        write_json_fd(pfd[1], out);
        j_free(out);
        close(pfd[1]);
        _exit(0);
    }

    close(pfd[1]);
    int fl = fcntl(pfd[0], F_GETFL, 0);
    if (fl >= 0) fcntl(pfd[0], F_SETFL, fl | O_NONBLOCK);

    refresh_job_t *j = &jobs[slot];
    memset(j, 0, sizeof(*j));
    j->active = true;
    snprintf(j->kind, sizeof(j->kind), "%s", kind);
    snprintf(j->name, sizeof(j->name), "%s", name);
    j->pid = pid;
    j->pipe_fd = pfd[0];
    sb_init(&j->result_buf);
    return slot;
}

static void drain_client_inbuf(client_t *clients,
                               int cidx,
                               refresh_job_t *jobs,
                               int64_t started_ms,
                               bool bg_refresh);

static void serve_route(client_t *c,
                        int cidx,
                        refresh_job_t *jobs,
                        jval_t *req,
                        const char *renewed_kind,
                        const char *renewed_name) {
    policy_res_t pres;
    cred_t cred;
    bool has_cred = false;
    char err[512];
    err[0] = '\0';
    if (!eval_route_plan(req, c->restricted, &pres, &cred, &has_cred, err, sizeof(err))) {
        client_queue_err(c, err);
        j_free(req);
        return;
    }
    bool renewed = has_cred && strcmp(cred.kind, renewed_kind) == 0 && strcmp(cred.name, renewed_name) == 0;
    int64_t lead_ms = (has_cred && strcmp(cred.kind, "oauth") == 0) ? oa_margin_ms(cred.provider) : 60000;
    if (has_cred && !renewed &&
        (strcmp(cred.kind, "login") == 0 || strcmp(cred.kind, "oauth") == 0) &&
        cred_needs_refresh(&cred, now_ms(), lead_ms, err, sizeof(err))) {
        int jidx = find_job(jobs, cred.kind, cred.name);
        if (jidx < 0) {
            jidx = start_refresh_job(jobs, cred.kind, cred.name, lead_ms, err, sizeof(err));
        }
        cred_single_free(&cred);
        refresh_waiter_t *w = add_waiter(jobs, jidx, cidx, c->conn_id);
        if (w) {
            w->req = req;
            c->waiting_refresh = true;
            return;
        }
        client_queue_err(c, err[0] ? err : "failed to start refresh");
        j_free(req);
        return;
    }

    jval_t *res = build_route_response(&pres, &cred, has_cred, false, err, sizeof(err));
    cred_single_free(&cred);
    if (!res) res = make_err(err);
    client_queue_json(c, res);
    j_free(res);
    j_free(req);
}

static void finish_refresh_job(refresh_job_t *job,
                               refresh_job_t *jobs,
                               client_t *clients,
                               int64_t started_ms,
                               bool bg_refresh) {
    close(job->pipe_fd);
    job->pipe_fd = -1;
    int st = 0;
    waitpid(job->pid, &st, 0);

    jval_t *parsed = j_parse(job->result_buf.data ? job->result_buf.data : "");
    bool ok = parsed && parsed->type == J_OBJ && j_obj_get(parsed, "ok") && j_obj_get(parsed, "ok")->b;
    const char *rerr = (!ok && parsed) ? j_str_at(parsed, "error") : "refresh worker failed";
    bool is_quota = strcmp(job->kind, "quota") == 0;
    bool quota_ok = is_quota && parsed && parsed->type == J_OBJ;
    if (quota_ok) quota_cache_absorb(parsed);

    char kind[sizeof(job->kind)];
    char name[sizeof(job->name)];
    memcpy(kind, job->kind, sizeof(kind));
    memcpy(name, job->name, sizeof(name));
    refresh_waiter_t waiters[MAX_WAITERS];
    size_t waiter_cnt = job->waiter_cnt;
    memcpy(waiters, job->waiters, waiter_cnt * sizeof(waiters[0]));
    sb_free(&job->result_buf);
    job->active = false;
    job->waiter_cnt = 0;
    bool moves_on = !ok && !is_quota && set_aside_and_movable(kind, name);

    int drain_idx[MAX_WAITERS];
    uint64_t drain_conn[MAX_WAITERS];
    size_t drain_cnt = 0;
    int64_t done_now = now_ms();

    for (size_t i = 0; i < waiter_cnt; i++) {
        refresh_waiter_t *w = &waiters[i];
        if (w->client_idx >= 0 && w->client_idx < MAX_CLIENTS &&
            clients[w->client_idx].fd >= 0 &&
            clients[w->client_idx].conn_id == w->conn_id) {
            client_t *c = &clients[w->client_idx];
            c->waiting_refresh = false;
            c->last_activity_ms = done_now;
            if (is_quota) {
                if (quota_ok) {
                    client_queue_json(c, parsed);
                } else {
                    client_queue_err(c, "quota worker failed");
                }
            } else if (ok || moves_on) {
                serve_route(c, w->client_idx, jobs, w->req, ok ? kind : "", ok ? name : "");
                w->req = NULL;
            } else {
                client_queue_err(c, rerr);
            }
            if (c->fd >= 0 && drain_cnt < MAX_WAITERS) {
                drain_idx[drain_cnt] = w->client_idx;
                drain_conn[drain_cnt] = w->conn_id;
                drain_cnt++;
            }
        }
        j_free(w->req);
    }

    j_free(parsed);

    for (size_t i = 0; i < drain_cnt; i++) {
        int cidx = drain_idx[i];
        if (clients[cidx].fd >= 0 &&
            clients[cidx].conn_id == drain_conn[i] &&
            !clients[cidx].waiting_refresh) {
            drain_client_inbuf(clients, cidx, jobs, started_ms, bg_refresh);
        }
    }
}

static void trigger_bg_refreshes(refresh_job_t *jobs, int64_t lead_ms) {
    int64_t now = now_ms();
    char err[256];
    login_list_t logins = {0};
    if (auth_load(&logins, err, sizeof(err))) {
        for (size_t i = 0; i < logins.len; i++) {
            const login_t *l = &logins.items[i];
            if (!l->refresh[0]) continue;
            char id[256];
            auth_id_for_login(l->name, id, sizeof(id));
            bool refused = false;
            if (!auth_refused(id, l->refresh, &refused, err, sizeof(err)) || refused) continue;
            if (l->expires > 0 && l->expires - now <= lead_ms) {
                if (find_job(jobs, "login", l->name) < 0) {
                    start_refresh_job(jobs, "login", l->name, lead_ms, err, sizeof(err));
                }
            }
        }
        login_list_free(&logins);
    }
    jval_t *keys = NULL;
    if (ak_read(&keys, err, sizeof(err)) && keys && keys->type == J_OBJ) {
        for (size_t i = 0; i < keys->obj_len; i++) {
            const char *name = keys->obj[i].key;
            const jval_t *e = keys->obj[i].val;
            if (!e || e->type != J_OBJ) continue;
            if (strcmp(j_str_at(e, "type"), "oauth") != 0) continue;
            if (!j_str_at(e, "refresh")[0]) continue;
            char id[256];
            auth_credential_id(ak_provider(name, e), name, id, sizeof(id));
            bool refused = false;
            if (!auth_refused(id, j_str_at(e, "refresh"), &refused, err, sizeof(err)) || refused) continue;
            int64_t exp = 0;
            j_int_at(e, "expires", &exp);
            if (exp > 0 && exp - now <= lead_ms) {
                if (find_job(jobs, "oauth", name) < 0) {
                    start_refresh_job(jobs, "oauth", name, lead_ms, err, sizeof(err));
                }
            }
        }
        j_free(keys);
    }
}

static bool is_default_socket_path(const char *path) {
    char def[512];
    snprintf(def, sizeof(def), "/tmp/auth-router-%ld/auth-router.sock", (long)getuid());
    return strcmp(path, def) == 0;
}

static bool secure_socket_dir(const char *dir, char *err, size_t err_n) {
    struct stat st;
    if (lstat(dir, &st) != 0) {
        if (errno != ENOENT) {
            snprintf(err, err_n, "%s: %s", dir, strerror(errno));
            return false;
        }
        mode_t old = umask(0077);
        int r = mkdir(dir, 0700);
        umask(old);
        if (r != 0 && errno != EEXIST) {
            snprintf(err, err_n, "mkdir %s: %s", dir, strerror(errno));
            return false;
        }
        if (lstat(dir, &st) != 0) {
            snprintf(err, err_n, "%s: %s", dir, strerror(errno));
            return false;
        }
    }
    if (!S_ISDIR(st.st_mode) || st.st_uid != getuid() || (st.st_mode & 0777) != 0700) {
        snprintf(err, err_n, "unsafe socket directory: %s", dir);
        return false;
    }
    return true;
}

static int open_unix_listener(const char *path, mode_t sock_mode, char *err, size_t err_n) {
    struct sockaddr_un addr;
    memset(&addr, 0, sizeof(addr));
    addr.sun_family = AF_UNIX;
    if (strlen(path) >= sizeof(addr.sun_path)) {
        snprintf(err, err_n, "socket path too long: %s", path);
        return -1;
    }
    snprintf(addr.sun_path, sizeof(addr.sun_path), "%s", path);

    mode_t m = sock_mode ? sock_mode : 0600;
    mode_t dir_mode = (m & 0077) ? 0755 : 0700;

    char dir[1024];
    snprintf(dir, sizeof(dir), "%s", path);
    char *slash = strrchr(dir, '/');
    if (slash && slash != dir) {
        *slash = '\0';
        if (is_default_socket_path(path)) {
            if (!secure_socket_dir(dir, err, err_n)) return -1;
        } else {
            ensure_dir(dir, dir_mode);
        }
    }

    struct stat st;
    if (lstat(path, &st) == 0) {
        int probe = socket(AF_UNIX, SOCK_STREAM, 0);
        if (probe >= 0) {
            set_cloexec(probe);
            if (connect(probe, (struct sockaddr *)&addr, sizeof(addr)) == 0) {
                close(probe);
                snprintf(err, err_n, "daemon already running on %s", path);
                return -1;
            }
            close(probe);
        }
        unlink(path);
    }

    int fd = socket(AF_UNIX, SOCK_STREAM, 0);
    if (fd < 0) {
        snprintf(err, err_n, "socket: %s", strerror(errno));
        return -1;
    }
    set_cloexec(fd);
    int fl = fcntl(fd, F_GETFL, 0);
    if (fl >= 0) fcntl(fd, F_SETFL, fl | O_NONBLOCK);

    mode_t old_mask = umask(0077);
    int brc = bind(fd, (struct sockaddr *)&addr, sizeof(addr));
    umask(old_mask);
    if (brc != 0) {
        snprintf(err, err_n, "bind %s: %s", path, strerror(errno));
        close(fd);
        return -1;
    }
    chmod(path, m);
    if (listen(fd, 32) != 0) {
        snprintf(err, err_n, "listen %s: %s", path, strerror(errno));
        close(fd);
        unlink(path);
        return -1;
    }
    return fd;
}

static void handle_client_line(client_t *clients,
                               int cidx,
                               const char *line,
                               refresh_job_t *jobs,
                               int64_t started_ms,
                               bool bg_refresh) {
    client_t *c = &clients[cidx];
    jval_t *req = j_parse(line);
    const char *op = NULL;
    const char *rej = NULL;
    if (!req || req->type != J_OBJ) {
        j_free(req);
        client_queue_err(c, "invalid JSON request");
        return;
    }
    rej = request_reject(req, c->restricted, &op);
    if (rej) {
        j_free(req);
        client_queue_err(c, rej);
        return;
    }

    if (strcmp(op, "quota") == 0) {
        char err[256];
        err[0] = '\0';
        int jidx = find_job(jobs, "quota", "");
        if (jidx < 0) jidx = start_refresh_job(jobs, "quota", "", 0, err, sizeof(err));
        if (add_waiter(jobs, jidx, cidx, c->conn_id)) {
            c->waiting_refresh = true;
            j_free(req);
            return;
        }
        client_queue_err(c, err[0] ? err : "too many quota waiters");
        j_free(req);
        return;
    }

    if (strcmp(op, "token") == 0 || strcmp(op, "route") == 0) {
        serve_route(c, cidx, jobs, req, "", "");
        return;
    }

    jval_t *res = exec_non_route_op(req, started_ms, bg_refresh);
    client_queue_json(c, res);
    j_free(res);
    j_free(req);
}

static void drain_client_inbuf(client_t *clients,
                               int cidx,
                               refresh_job_t *jobs,
                               int64_t started_ms,
                               bool bg_refresh) {
    client_t *c = &clients[cidx];
    char *nl = NULL;
    while (c->fd >= 0 && !c->waiting_refresh && c->inbuf.data &&
           (nl = memchr(c->inbuf.data, '\n', c->inbuf.len)) != NULL) {
        size_t llen = (size_t)(nl - c->inbuf.data);
        char *line = malloc(llen + 1);
        if (!line) {
            client_close(c);
            return;
        }
        memcpy(line, c->inbuf.data, llen);
        line[llen] = '\0';
        size_t rem = c->inbuf.len - (llen + 1);
        if (rem > 0) memmove(c->inbuf.data, nl + 1, rem);
        c->inbuf.len = rem;
        c->inbuf.data[rem] = '\0';
        handle_client_line(clients, cidx, line, jobs, started_ms, bg_refresh);
        free(line);
    }
}

int daemon_run(const daemon_cfg_t *cfg, char *err, size_t err_n) {
    if (cfg->state_dir_path && cfg->state_dir_path[0]) {
        state_dir_set_override(cfg->state_dir_path);
    }

    char sdir[1024];
    state_dir(sdir, sizeof(sdir));
    if (!ensure_dir(sdir, 0700)) {
        snprintf(err, err_n, "failed to create state dir %s", sdir);
        return 1;
    }

    char lock_path[1088];
    state_path("/daemon.lock", lock_path, sizeof(lock_path));
    int lock_fd = open(lock_path, O_RDWR | O_CREAT | O_CLOEXEC, 0600);
    if (lock_fd < 0) {
        snprintf(err, err_n, "open %s: %s", lock_path, strerror(errno));
        return 1;
    }
    if (flock(lock_fd, LOCK_EX | LOCK_NB) != 0) {
        snprintf(err, err_n, "another daemon already holds %s", lock_path);
        close(lock_fd);
        return 1;
    }

    char sock_path[512];
    if (cfg->socket_path && cfg->socket_path[0]) {
        snprintf(sock_path, sizeof(sock_path), "%s", cfg->socket_path);
    } else {
        daemon_default_socket(sock_path, sizeof(sock_path));
    }

    int primary_fd = open_unix_listener(sock_path, 0600, err, err_n);
    if (primary_fd < 0) {
        flock(lock_fd, LOCK_UN);
        close(lock_fd);
        return 1;
    }

    int restricted_fd = -1;
    char rsock_path[512];
    rsock_path[0] = '\0';
    const char *rpath = (cfg->restricted_socket_path && cfg->restricted_socket_path[0])
                            ? cfg->restricted_socket_path
                            : getenv("AUTH_ROUTER_RESTRICTED_SOCKET");
    if (rpath && *rpath) {
        snprintf(rsock_path, sizeof(rsock_path), "%s", rpath);
        mode_t rmode = cfg->restricted_mode ? cfg->restricted_mode : 0600;
        restricted_fd = open_unix_listener(rsock_path, rmode, err, err_n);
        if (restricted_fd < 0) {
            close(primary_fd);
            unlink(sock_path);
            flock(lock_fd, LOCK_UN);
            close(lock_fd);
            return 1;
        }
    }

    g_stop = 0;
    struct sigaction sa;
    memset(&sa, 0, sizeof(sa));
    sa.sa_handler = on_signal;
    sigaction(SIGINT, &sa, NULL);
    sigaction(SIGTERM, &sa, NULL);
    signal(SIGPIPE, SIG_IGN);

    client_t clients[MAX_CLIENTS];
    for (int i = 0; i < MAX_CLIENTS; i++) {
        memset(&clients[i], 0, sizeof(clients[i]));
        clients[i].fd = -1;
    }

    refresh_job_t jobs[MAX_JOBS];
    memset(jobs, 0, sizeof(jobs));
    for (int i = 0; i < MAX_JOBS; i++) jobs[i].pipe_fd = -1;

    int64_t started_ms = now_ms();
    int64_t bg_check_ms = 5000;
    int64_t bg_lead_ms = 120000;
    const char *env_chk = getenv("AUTH_ROUTER_BG_CHECK_MS");
    if (env_chk && *env_chk) str_to_i64(env_chk, &bg_check_ms);
    const char *env_lead = getenv("AUTH_ROUTER_BG_LEAD_MS");
    if (env_lead && *env_lead) str_to_i64(env_lead, &bg_lead_ms);
    int64_t idle_timeout_ms = CLIENT_IDLE_TIMEOUT_MS;
    const char *env_idle = getenv("AUTH_ROUTER_CLIENT_IDLE_MS");
    if (env_idle && *env_idle) str_to_i64(env_idle, &idle_timeout_ms);
    int64_t last_bg = started_ms;
    uint64_t next_conn_id = 1;

    while (!g_stop) {
        int64_t loop_now = now_ms();
        struct pollfd pfds[2 + MAX_CLIENTS + MAX_JOBS];
        int pmap_kind[2 + MAX_CLIENTS + MAX_JOBS];
        int pmap_idx[2 + MAX_CLIENTS + MAX_JOBS];
        nfds_t nfds = 0;

        pfds[nfds].fd = primary_fd;
        pfds[nfds].events = POLLIN;
        pfds[nfds].revents = 0;
        pmap_kind[nfds] = 0;
        pmap_idx[nfds] = 0;
        nfds++;

        if (restricted_fd >= 0) {
            pfds[nfds].fd = restricted_fd;
            pfds[nfds].events = POLLIN;
            pfds[nfds].revents = 0;
            pmap_kind[nfds] = 1;
            pmap_idx[nfds] = 0;
            nfds++;
        }

        for (int i = 0; i < MAX_CLIENTS; i++) {
            if (clients[i].fd < 0) continue;
            if (clients[i].eof_read && !clients[i].waiting_refresh && clients[i].out_off >= clients[i].outbuf.len) {
                client_close(&clients[i]);
                continue;
            }
            if (idle_timeout_ms > 0 && !clients[i].waiting_refresh &&
                loop_now - clients[i].last_activity_ms > idle_timeout_ms) {
                client_close(&clients[i]);
                continue;
            }
            pfds[nfds].fd = clients[i].fd;
            pfds[nfds].events = 0;
            if (!clients[i].eof_read) pfds[nfds].events |= POLLIN;
            if (clients[i].out_off < clients[i].outbuf.len) pfds[nfds].events |= POLLOUT;
            pfds[nfds].revents = 0;
            pmap_kind[nfds] = 2;
            pmap_idx[nfds] = i;
            nfds++;
        }

        for (int i = 0; i < MAX_JOBS; i++) {
            if (!jobs[i].active || jobs[i].pipe_fd < 0) continue;
            pfds[nfds].fd = jobs[i].pipe_fd;
            pfds[nfds].events = POLLIN;
            pfds[nfds].revents = 0;
            pmap_kind[nfds] = 3;
            pmap_idx[nfds] = i;
            nfds++;
        }

        int pr = poll(pfds, nfds, 250);
        if (pr < 0) {
            if (errno == EINTR) continue;
            break;
        }

        for (nfds_t k = 0; k < nfds; k++) {
            if (!pfds[k].revents) continue;
            int kind = pmap_kind[k];
            int idx = pmap_idx[k];

            if (kind == 0 || kind == 1) {
                int lfd = (kind == 0) ? primary_fd : restricted_fd;
                for (;;) {
                    int cfd = accept(lfd, NULL, NULL);
                    if (cfd < 0) break;
                    set_cloexec(cfd);
                    int fl = fcntl(cfd, F_GETFL, 0);
                    if (fl >= 0) fcntl(cfd, F_SETFL, fl | O_NONBLOCK);
                    int slot = -1;
                    for (int i = 0; i < MAX_CLIENTS; i++) {
                        if (clients[i].fd < 0) {
                            slot = i;
                            break;
                        }
                    }
                    if (slot < 0) {
                        close(cfd);
                        continue;
                    }
                    clients[slot].fd = cfd;
                    clients[slot].conn_id = next_conn_id++;
                    clients[slot].restricted = (kind == 1);
                    clients[slot].eof_read = false;
                    clients[slot].last_activity_ms = now_ms();
                    clients[slot].waiting_refresh = false;
                    clients[slot].out_off = 0;
                    sb_init(&clients[slot].inbuf);
                    sb_init(&clients[slot].outbuf);
                }
            } else if (kind == 2) {
                client_t *c = &clients[idx];
                if (c->fd < 0) continue;
                if (pfds[k].revents & (POLLERR | POLLNVAL)) {
                    client_close(c);
                    continue;
                }
                if ((pfds[k].revents & POLLHUP) && !(pfds[k].revents & POLLIN)) {
                    client_close(c);
                    continue;
                }
                if (pfds[k].revents & POLLIN) {
                    char buf[4096];
                    ssize_t r = read(c->fd, buf, sizeof(buf));
                    if (r > 0) {
                        c->last_activity_ms = now_ms();
                        if (c->inbuf.len + (size_t)r > MAX_INBUF_BYTES) {
                            client_close(c);
                            continue;
                        }
                        sb_putn(&c->inbuf, buf, (size_t)r);
                        drain_client_inbuf(clients, idx, jobs, started_ms, !cfg->no_bg_refresh);
                    } else if (r == 0) {
                        c->eof_read = true;
                        if (!c->waiting_refresh && c->out_off >= c->outbuf.len) {
                            client_close(c);
                            continue;
                        }
                    } else if (errno != EAGAIN && errno != EWOULDBLOCK && errno != EINTR) {
                        client_close(c);
                        continue;
                    }
                }
                if (c->fd >= 0 && (pfds[k].revents & POLLOUT) && c->out_off < c->outbuf.len) {
                    ssize_t w = write(c->fd, c->outbuf.data + c->out_off, c->outbuf.len - c->out_off);
                    if (w > 0) {
                        c->last_activity_ms = now_ms();
                        c->out_off += (size_t)w;
                        if (c->out_off >= c->outbuf.len) {
                            c->outbuf.len = 0;
                            c->out_off = 0;
                            if (c->outbuf.data) c->outbuf.data[0] = '\0';
                            if (c->eof_read && !c->waiting_refresh) {
                                client_close(c);
                            }
                        }
                    } else if (w < 0 && errno != EAGAIN && errno != EWOULDBLOCK && errno != EINTR) {
                        client_close(c);
                    }
                }
            } else if (kind == 3) {
                refresh_job_t *j = &jobs[idx];
                if (!j->active || j->pipe_fd < 0) continue;
                char buf[4096];
                bool done = false;
                for (;;) {
                    ssize_t r = read(j->pipe_fd, buf, sizeof(buf));
                    if (r > 0) {
                        if (j->result_buf.len + (size_t)r > MAX_JOB_RESULT_BYTES) {
                            sb_free(&j->result_buf);
                            done = true;
                            break;
                        }
                        sb_putn(&j->result_buf, buf, (size_t)r);
                        continue;
                    }
                    if (r == 0) {
                        done = true;
                        break;
                    }
                    if (errno == EINTR) continue;
                    if (errno == EAGAIN || errno == EWOULDBLOCK) break;
                    done = true;
                    break;
                }
                if (done || (pfds[k].revents & (POLLHUP | POLLERR))) {
                    finish_refresh_job(j, jobs, clients, started_ms, !cfg->no_bg_refresh);
                }
            }
        }

        if (!cfg->no_bg_refresh) {
            int64_t now = now_ms();
            if (now - last_bg >= bg_check_ms) {
                last_bg = now;
                trigger_bg_refreshes(jobs, bg_lead_ms);
            }
        }
    }

    for (int i = 0; i < MAX_CLIENTS; i++) {
        if (clients[i].fd >= 0) client_close(&clients[i]);
    }
    for (int i = 0; i < MAX_JOBS; i++) {
        if (jobs[i].active) {
            if (jobs[i].pipe_fd >= 0) {
                close(jobs[i].pipe_fd);
                jobs[i].pipe_fd = -1;
            }
            if (jobs[i].pid > 0) kill(jobs[i].pid, SIGTERM);
        }
    }
    int64_t reap_deadline = now_ms() + 1000;
    for (;;) {
        bool any_alive = false;
        for (int i = 0; i < MAX_JOBS; i++) {
            if (jobs[i].active && jobs[i].pid > 0) {
                int st = 0;
                pid_t wp = waitpid(jobs[i].pid, &st, WNOHANG);
                if (wp == jobs[i].pid || (wp < 0 && errno == ECHILD)) {
                    jobs[i].pid = -1;
                } else {
                    any_alive = true;
                }
            }
        }
        if (!any_alive || now_ms() >= reap_deadline) break;
        struct timespec ts;
        ts.tv_sec = 0;
        ts.tv_nsec = 20000000;
        nanosleep(&ts, NULL);
    }
    for (int i = 0; i < MAX_JOBS; i++) {
        if (jobs[i].active) {
            if (jobs[i].pid > 0) {
                kill(jobs[i].pid, SIGKILL);
                int st = 0;
                waitpid(jobs[i].pid, &st, 0);
                jobs[i].pid = -1;
            }
            for (size_t w = 0; w < jobs[i].waiter_cnt; w++) {
                j_free(jobs[i].waiters[w].req);
            }
            sb_free(&jobs[i].result_buf);
            jobs[i].active = false;
        }
    }

    close(primary_fd);
    unlink(sock_path);
    if (restricted_fd >= 0) {
        close(restricted_fd);
        unlink(rsock_path);
    }
    flock(lock_fd, LOCK_UN);
    close(lock_fd);
    return 0;
}

daemon_rpc_status_t daemon_rpc(const char *sock_path,
                               const jval_t *req,
                               int64_t timeout_ms,
                               jval_t **resp_out,
                               char *err,
                               size_t err_n) {
    *resp_out = NULL;
    char path_buf[512];
    if (!sock_path || !sock_path[0]) {
        daemon_default_socket(path_buf, sizeof(path_buf));
        sock_path = path_buf;
    }

    struct sockaddr_un addr;
    memset(&addr, 0, sizeof(addr));
    addr.sun_family = AF_UNIX;
    if (strlen(sock_path) >= sizeof(addr.sun_path)) {
        snprintf(err, err_n, "socket path too long");
        return DAEMON_RPC_ERR;
    }
    snprintf(addr.sun_path, sizeof(addr.sun_path), "%s", sock_path);

    int fd = socket(AF_UNIX, SOCK_STREAM, 0);
    if (fd < 0) {
        snprintf(err, err_n, "socket: %s", strerror(errno));
        return DAEMON_RPC_ERR;
    }
    set_cloexec(fd);
    if (connect(fd, (struct sockaddr *)&addr, sizeof(addr)) != 0) {
        int e = errno;
        close(fd);
        if (e == ENOENT || e == ECONNREFUSED) {
            snprintf(err, err_n, "daemon unavailable at %s", sock_path);
            return DAEMON_RPC_UNAVAILABLE;
        }
        snprintf(err, err_n, "connect %s: %s", sock_path, strerror(e));
        return DAEMON_RPC_ERR;
    }

    struct ucred peer;
    socklen_t peer_len = sizeof(peer);
    if (getsockopt(fd, SOL_SOCKET, SO_PEERCRED, &peer, &peer_len) != 0 || peer_len != sizeof(peer) || peer.uid != getuid()) {
        snprintf(err, err_n, "untrusted daemon socket: %s", sock_path);
        close(fd);
        return DAEMON_RPC_ERR;
    }

    char *wire = j_show(req);
    sb_t out;
    sb_init(&out);
    sb_puts(&out, wire);
    sb_putc(&out, '\n');
    free(wire);

    size_t off = 0;
    while (off < out.len) {
        ssize_t w = send(fd, out.data + off, out.len - off, MSG_NOSIGNAL);
        if (w > 0) {
            off += (size_t)w;
            continue;
        }
        if (w < 0 && errno == EINTR) continue;
        snprintf(err, err_n, "daemon write failed: %s", strerror(errno));
        sb_free(&out);
        close(fd);
        return DAEMON_RPC_ERR;
    }
    sb_free(&out);

    int64_t deadline = now_ms() + (timeout_ms > 0 ? timeout_ms : 15000);
    sb_t in;
    sb_init(&in);
    for (;;) {
        int64_t rem = deadline - now_ms();
        if (rem <= 0) {
            snprintf(err, err_n, "daemon response timeout");
            sb_free(&in);
            close(fd);
            return DAEMON_RPC_ERR;
        }
        struct pollfd pfd;
        pfd.fd = fd;
        pfd.events = POLLIN;
        pfd.revents = 0;
        int pr = poll(&pfd, 1, (int)(rem > 1000 ? 1000 : rem));
        if (pr < 0) {
            if (errno == EINTR) continue;
            snprintf(err, err_n, "poll: %s", strerror(errno));
            sb_free(&in);
            close(fd);
            return DAEMON_RPC_ERR;
        }
        if (pr == 0) continue;
        char buf[4096];
        ssize_t r = read(fd, buf, sizeof(buf));
        if (r > 0) {
            if (in.len + (size_t)r > MAX_OUTBUF_BYTES) {
                snprintf(err, err_n, "daemon response exceeds maximum size");
                sb_free(&in);
                close(fd);
                return DAEMON_RPC_ERR;
            }
            sb_putn(&in, buf, (size_t)r);
            if (memchr(in.data, '\n', in.len) != NULL) break;
        } else if (r == 0) {
            break;
        } else if (errno != EINTR) {
            snprintf(err, err_n, "daemon read failed: %s", strerror(errno));
            sb_free(&in);
            close(fd);
            return DAEMON_RPC_ERR;
        }
    }
    close(fd);

    char *nl = in.data ? memchr(in.data, '\n', in.len) : NULL;
    if (nl) *nl = '\0';
    jval_t *parsed = j_parse(in.data ? in.data : "");
    sb_free(&in);
    if (!parsed || parsed->type != J_OBJ) {
        j_free(parsed);
        snprintf(err, err_n, "invalid daemon JSON response");
        return DAEMON_RPC_ERR;
    }
    *resp_out = parsed;
    return DAEMON_RPC_OK;
}
