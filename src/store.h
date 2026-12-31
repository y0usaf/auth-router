#ifndef STORE_H
#define STORE_H

#include "json.h"
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#define ACP_PROVIDER "antigravity-acp"
#define AUTH_MAX_COOLDOWN_MS (24LL * 3600LL * 1000LL)
#define AUTH_OAUTH_DISALLOWED_COOLDOWN_MS (3600LL * 1000LL)
#define AUTH_UNTIL_ENABLED 253402300799000LL
#define AUTH_ENABLE_NOTE "disabled, until: auth-router enable google"

typedef struct {
    char *name;
    char *access;
    char *refresh;
    int64_t expires;
    char *verifier;
} login_t;

typedef struct {
    login_t *items;
    size_t len;
    size_t cap;
} login_list_t;

typedef struct {
    char *id;
    char *model;
    int64_t until;
    bool reset;
    bool disabled;
    bool stop;
} hold_t;

typedef struct {
    hold_t *items;
    size_t len;
    size_t cap;
} hold_list_t;

typedef struct {
    char *id;
    char *model;
} unavail_t;

typedef struct {
    unavail_t *items;
    size_t len;
    size_t cap;
} unavail_list_t;

typedef struct {
    char *name;
    char *provider;
    char *id;
    char *kind;
    bool ready;
    bool refused;
    bool signed_out;
} cred_t;

typedef struct {
    cred_t *items;
    size_t len;
    size_t cap;
} cred_list_t;

typedef struct {
    char **items;
    size_t len;
    size_t cap;
} str_list_t;

typedef enum {
    GOOGLE_RUNS = 0,
    GOOGLE_DISABLED,
    GOOGLE_REFUSED,
    GOOGLE_SIGNED_OUT,
    GOOGLE_HELD,
    GOOGLE_NO_MODEL
} google_why_t;

typedef struct {
    google_why_t why;
    char id[128];
    int64_t until;
} google_stop_t;

typedef struct {
    char *k;
    char *v;
} kv_t;

void login_free(login_t *l);
void login_list_free(login_list_t *l);
const login_t *login_find(const login_list_t *l, const char *name);
void hold_list_free(hold_list_t *h);
void unavail_list_free(unavail_list_t *u);
void cred_list_free(cred_list_t *c);
void str_list_free(str_list_t *s);
void str_list_push(str_list_t *s, const char *v);
bool str_list_has(const str_list_t *s, const char *v);

bool auth_valid_name(const char *name, char *err, size_t err_n);
bool ak_valid(const char *id);
void ak_mask(const char *key, char *out, size_t out_n);
void auth_credential_id(const char *provider, const char *name, char *out, size_t out_n);
void auth_id_for_login(const char *name, char *out, size_t out_n);

bool auth_load(login_list_t *out, char *err, size_t err_n);
bool auth_save(const login_list_t *list, char *err, size_t err_n);
bool auth_store_login(const login_t *l, char *err, size_t err_n);
bool auth_remove_login(const char *name, char *err, size_t err_n);
bool auth_is_login(const char *name, bool *out, char *err, size_t err_n);

bool auth_names(str_list_t *out, char *err, size_t err_n);
typedef bool (*auth_order_fn)(const str_list_t *cur, str_list_t *next, void *ctx, char *err, size_t err_n);
bool auth_write_names(const str_list_t *names, char *err, size_t err_n);
bool auth_order_update(auth_order_fn fn, void *ctx, char *err, size_t err_n);

bool ak_read(jval_t **out, char *err, size_t err_n);
bool ak_write(const jval_t *obj, char *err, size_t err_n);
const char *ak_provider(const char *name, const jval_t *entry);
bool ak_get(const char *name, jval_t **out, char *err, size_t err_n);
bool ak_put(const char *name, jval_t *entry, char *err, size_t err_n);
bool ak_remove(const char *name, char *err, size_t err_n);
bool ak_set_named(const char *provider, const char *name, const char *key, char *err, size_t err_n);

bool auth_holds(hold_list_t *out, char *err, size_t err_n);
bool auth_google_account(const char *id);
bool auth_google_login(const cred_t *c);
const cred_t *auth_cred_by_id(const cred_list_t *pool, const char *id);
void auth_google_stop(const cred_list_t *pool, const hold_list_t *holds, const unavail_list_t *unavail, const char *model, int64_t now, google_stop_t *out);
bool auth_refused(const char *id, const char *refresh, bool *out, char *err, size_t err_n);
bool auth_refuse(const char *id, const char *refresh, char *err, size_t err_n);
bool auth_limit(const char *id, const char *model, int status, const kv_t *headers, size_t hcnt, int64_t cooldown_ms, bool *limited_out, char *err, size_t err_n);
bool auth_models(unavail_list_t *out, char *err, size_t err_n);
bool auth_unavailable(const char *id, const char *model, const unavail_list_t *rows);
bool auth_model_update(const char *id, const char *model, bool missing, char *err, size_t err_n);
bool auth_model_missing(const char *id, const char *model, int status, const char *body, bool *missing_out, char *err, size_t err_n);
typedef struct {
    char id[128];
    char by[48];
    int64_t at;
} disabled_note_t;

bool auth_disable(const char *id, const char *model, const char *by, int64_t cooldown_ms, char *err, size_t err_n);
bool auth_google_note(const hold_list_t *holds, disabled_note_t *out);
bool auth_disabled_hold(const hold_list_t *holds, const char *id, int64_t now, int64_t *until_out);
bool auth_oauth_disallowed(const char *id, int status, const char *body, int64_t cooldown_ms, bool *disallowed_out, char *err, size_t err_n);
bool auth_forget(const char *id, char *err, size_t err_n);
bool auth_enable_google(str_list_t *ended, char *err, size_t err_n);

int64_t auth_reading(const char *id, const char *model);
hold_t auth_hold_for(const char *id, const char *model, const hold_list_t *holds);
void auth_span(int64_t ms, char *out, size_t n);
void auth_rest(const hold_t *h, int64_t now, char *out, size_t n);
void auth_health(const char *id, const hold_list_t *holds, int64_t now, char *out, size_t n);
void auth_expiry(const login_t *l, int64_t now, char *out, size_t n);
void auth_line(const login_t *l, const hold_list_t *holds, int64_t now, sb_t *out);

bool auth_rank(const str_list_t *names, const login_list_t *logins, login_list_t *out, char *err, size_t err_n);
bool auth_credentials(cred_list_t *out, char *err, size_t err_n);
bool auth_routable_credentials(cred_list_t *out, char *err, size_t err_n);
bool auth_credential_pick(const str_list_t *names, const cred_list_t *pool, cred_list_t *out, char *err, size_t err_n);

bool acp_name_ok(const char *name);
void acp_dir(const char *name, char *out, size_t n);
bool acp_is(const char *name, const jval_t *entry);
bool acp_email(const char *name, char *out, size_t n);
void acp_token_path(const char *name, char *out, size_t n);
bool acp_signed(const char *name);
void acp_note(const char *name, char *out, size_t n);
bool acp_free(const char *name, char *err, size_t err_n);
bool acp_add(const char *name, char *err, size_t err_n);
bool acp_activate(const char *name, char *err, size_t err_n);
bool acp_confirm(const char *name, const char *email, char *err, size_t err_n);

#endif
