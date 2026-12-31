#define _POSIX_C_SOURCE 200809L

#include "policy.h"
#include <stdio.h>
#include <string.h>

static int bucket_rank(const route_req_t *req, const char *name) {
    int pref = (req->prefer_id && req->prefer_id[0] && strcmp(name, req->prefer_id) == 0) ? 0 : 1;
    int top = (req->top_id && req->top_id[0] && strcmp(name, req->top_id) == 0) ? 0 : 1;
    int rot = (req->rotate_from_id && req->rotate_from_id[0] && strcmp(name, req->rotate_from_id) == 0) ? 1 : 0;
    return (pref << 2) | (top << 1) | rot;
}

static int64_t effective_hold_until(const hold_list_t *holds, const char *id, const char *model, int64_t now) {
    if (!holds) return 0;
    int64_t max_u = 0;
    const char *m = model ? model : "";
    for (size_t i = 0; i < holds->len; i++) {
        const hold_t *h = &holds->items[i];
        if (!h->id || strcmp(h->id, id) != 0) continue;
        if (h->model && h->model[0] != '\0' && strcmp(h->model, m) != 0) continue;
        if (h->until > now && h->until > max_u) max_u = h->until;
    }
    return max_u;
}

static bool is_model_unavail(const unavail_list_t *unavail, const char *id, const char *model) {
    return unavail && model && model[0] && auth_unavailable(id, model, unavail);
}

bool policy_route(const route_req_t *req, policy_res_t *out, char *err, size_t err_n) {
    (void)err;
    (void)err_n;
    memset(out, 0, sizeof(*out));
    out->route_rank = -1;
    out->http_status = 404;

    if (!req || !req->routes || req->route_cnt == 0) {
        return true;
    }

    const char *excl = (req->exclude_provider && req->exclude_provider[0]) ? req->exclude_provider : NULL;
    bool has_primary = false;
    int64_t primary_rank = 0;
    for (size_t i = 0; i < req->route_cnt; i++) {
        const route_cand_t *rc = &req->routes[i];
        if (excl && strcmp(rc->provider, excl) == 0) continue;
        if (!has_primary || rc->rank < primary_rank) {
            primary_rank = rc->rank;
            has_primary = true;
        }
    }
    if (!has_primary) {
        return true;
    }

    bool has_best = false;
    int64_t best_rank = 0;
    int best_bucket = 0;
    size_t best_pos = 0;
    const route_cand_t *best_route = NULL;
    const cred_t *best_cred = NULL;

    bool has_wait = false;
    int64_t min_wait_ms = 0;
    bool has_primary_wait = false;
    int64_t primary_min_wait_ms = 0;
    int64_t ready_cnt = 0;
    bool acp_route = false;
    bool acp_signed_seen = false;

    size_t pool_len = req->pool ? req->pool->len : 0;
    const char *disabled_google = NULL;
    bool blocked = false;
    const char *refused_google = NULL;
    bool stopped = false;
    for (size_t j = 0; j < pool_len; j++) {
        const cred_t *c = &req->pool->items[j];
        if (c->refused && c->provider && c->id && auth_google_account(c->provider)) {
            refused_google = c->id;
            break;
        }
    }
    for (size_t i = 0; req->holds && i < req->holds->len; i++) {
        if (req->holds->items[i].until == AUTH_UNTIL_ENABLED) {
            disabled_google = req->holds->items[i].id;
            break;
        }
    }

    for (size_t i = 0; i < req->route_cnt; i++) {
        const route_cand_t *rc = &req->routes[i];
        if (excl && strcmp(rc->provider, excl) == 0) continue;
        if (strcmp(rc->provider, ACP_PROVIDER) == 0) {
            acp_route = true;
            if (disabled_google) {
                blocked = true;
                continue;
            }
        }
        if (refused_google && auth_google_account(rc->provider)) {
            stopped = true;
            continue;
        }

        for (size_t j = 0; j < pool_len; j++) {
            const cred_t *c = &req->pool->items[j];
            if (!c->name || !c->provider || !c->id || !c->kind) continue;
            if (strcmp(c->provider, rc->provider) != 0) continue;
            if (!c->ready || c->refused) continue;
            if (req->only_id && req->only_id[0]) {
                size_t pl = strlen(c->provider);
                if (strncmp(req->only_id, c->provider, pl) == 0 && (req->only_id[pl] == ':' || req->only_id[pl] == '\0') && strcmp(c->id, req->only_id) != 0) continue;
            }
            if (strcmp(c->kind, "acp") == 0) acp_signed_seen = true;

            bool unavail = is_model_unavail(req->unavail, c->id, rc->model);
            int64_t hold_until = effective_hold_until(req->holds, c->id, rc->model, req->now_ms);
            bool held = (hold_until > req->now_ms);

            if (held && !unavail) {
                int64_t wait_ms = hold_until - req->now_ms;
                if (!has_wait || wait_ms < min_wait_ms) {
                    min_wait_ms = wait_ms;
                    has_wait = true;
                }
                if (rc->rank == primary_rank && (!has_primary_wait || wait_ms < primary_min_wait_ms)) {
                    primary_min_wait_ms = wait_ms;
                    has_primary_wait = true;
                }
            }

            if (!unavail && !held) {
                ready_cnt++;
                int b = bucket_rank(req, c->name);
                bool better = false;
                if (!has_best) {
                    better = true;
                } else if (rc->rank != best_rank) {
                    better = rc->rank < best_rank;
                } else if (b != best_bucket) {
                    better = b < best_bucket;
                } else if (j < best_pos) {
                    better = true;
                }
                if (better) {
                    has_best = true;
                    best_rank = rc->rank;
                    best_bucket = b;
                    best_pos = j;
                    best_route = rc;
                    best_cred = c;
                }
            }
        }
    }

    if (has_best) {
        out->has_selected = true;
        snprintf(out->selected_id, sizeof(out->selected_id), "%s", best_cred->name);
        snprintf(out->provider, sizeof(out->provider), "%s", best_route->provider);
        snprintf(out->model, sizeof(out->model), "%s", best_route->model);
        out->route_rank = best_route->rank;
        out->is_fallback = (best_route->rank > primary_rank);
        out->primary_retry_ms = (out->is_fallback && has_primary_wait) ? primary_min_wait_ms : 0;
        out->http_status = 200;
        out->retry_ms = 0;
        out->retry_s = 0;
        out->ready_cnt = ready_cnt;
    } else {
        out->has_selected = false;
        out->route_rank = -1;
        out->is_fallback = false;
        out->primary_retry_ms = has_primary_wait ? primary_min_wait_ms : 0;
        out->http_status = (has_wait && min_wait_ms > 0) ? 429 : 404;
        out->retry_ms = has_wait ? min_wait_ms : 0;
        out->retry_s = (has_wait && min_wait_ms > 0) ? ((min_wait_ms + 999) / 1000) : 0;
        out->ready_cnt = 0;
        out->acp_unsigned = !has_wait && acp_route && !acp_signed_seen;
        if (blocked && !has_wait) {
            out->disabled = true;
            out->http_status = 429;
            out->retry_ms = AUTH_MAX_COOLDOWN_MS;
            out->retry_s = AUTH_MAX_COOLDOWN_MS / 1000;
            out->acp_unsigned = false;
            snprintf(out->held_id, sizeof(out->held_id), "%s", disabled_google);
        } else if (stopped && !has_wait) {
            out->acp_unsigned = false;
            snprintf(out->refused_id, sizeof(out->refused_id), "%s", refused_google);
        }
    }

    return true;
}
