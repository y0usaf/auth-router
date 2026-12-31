#define _POSIX_C_SOURCE 200809L
#include "policy.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static cred_t creds[64];
static hold_t holds[64];
static unavail_t miss[64];
static route_cand_t routes[16];
static size_t ncred, nhold, nmiss, nroute;

static int split(char *p, char **f, int max) {
    int n = 0;
    f[n++] = p;
    while (*p && n < max) {
        if (*p == '\t') {
            *p = '\0';
            f[n++] = p + 1;
        }
        p++;
    }
    return n;
}

int main(void) {
    char line[2048];
    char *f[10];
    while (fgets(line, sizeof(line), stdin)) {
        line[strcspn(line, "\n")] = '\0';
        int n = split(line, f, 10);
        if (strcmp(f[0], "reset") == 0) {
            ncred = nhold = nmiss = nroute = 0;
        } else if (strcmp(f[0], "cred") == 0 && n == 7) {
            const char *kind = strcmp(f[4], "apiKey") == 0 ? "api_key" : f[4];
            bool signed_out = strcmp(f[5], "x") == 0 && auth_google_account(f[2]) && strcmp(kind, "api_key") != 0;
            creds[ncred++] = (cred_t){strdup(f[1]), strdup(f[2]), strdup(f[3]), strdup(kind), strcmp(f[5], "1") == 0, false, signed_out};
        } else if (strcmp(f[0], "refused") == 0 && n == 2) {
            for (size_t i = 0; i < ncred; i++) {
                if (strcmp(creds[i].id, f[1]) == 0) creds[i].refused = true;
            }
        } else if (strcmp(f[0], "hold") == 0 && n == 5) {
            holds[nhold++] = (hold_t){strdup(f[1]), strdup(f[2]), strtoll(f[3], NULL, 10), strcmp(f[4], "reset") == 0, strcmp(f[4], "disabled") == 0, strcmp(f[4], "stop") == 0};
        } else if (strcmp(f[0], "miss") == 0 && n == 3) {
            miss[nmiss++] = (unavail_t){strdup(f[1]), strdup(f[2])};
        } else if (strcmp(f[0], "route") == 0 && n == 4) {
            route_cand_t *r = &routes[nroute++];
            r->rank = strtoll(f[1], NULL, 10);
            snprintf(r->provider, sizeof(r->provider), "%s", f[2]);
            snprintf(r->model, sizeof(r->model), "%s", f[3]);
        } else if (strcmp(f[0], "choose") == 0 && n == 8) {
            cred_list_t pool = {creds, ncred, 64};
            hold_list_t hl = {holds, nhold, 64};
            unavail_list_t ul = {miss, nmiss, 64};
            route_req_t req = {0};
            req.now_ms = strtoll(f[1], NULL, 10);
            req.routes = routes;
            req.route_cnt = nroute;
            req.exclude_provider = f[2];
            req.prefer_id = f[3];
            req.top_id = f[4];
            req.rotate_from_id = f[5];
            req.only_id = f[6];
            req.pool = &pool;
            req.holds = &hl;
            req.unavail = &ul;
            policy_res_t o;
            char err[128];
            if (!policy_route(&req, &o, err, sizeof(err))) return 2;
            printf("%d\t%d\t%s\t%s\t%s\t%lld\t%d\t%lld\t%lld\t%lld\t%lld\t%d\t%d\t%s\t%d\n",
                   o.http_status, o.has_selected, o.selected_id, o.provider, o.model, (long long)o.route_rank,
                   o.is_fallback, (long long)o.primary_retry_ms, (long long)o.retry_ms, (long long)o.retry_s,
                   (long long)o.ready_cnt, o.acp_unsigned, o.disabled, o.held_id, (int)o.stop);
            nroute = 0;
        } else {
            return 3;
        }
    }
    return 0;
}
