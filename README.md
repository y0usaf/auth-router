# auth-router

Standalone C11 credential pool and cross-provider model routing daemon/CLI built as a fully static musl binary with zero runtime shared libraries.

Because it is statically linked against musl, DNS and host resolution read `/etc/hosts` and `/etc/resolv.conf` directly without glibc NSS modules (such as `nss-mdns` or `systemd-resolved` NSS plugins).

## Quotas (`atop`)

`auth-router quota [--json]` reads live usage for every stored credential: Anthropic OAuth windows (5-hour, 7-day, per-model weekly, monthly extra usage), Codex windows and spend control, and Vercel AI Gateway credits. Antigravity accounts show as unsupported: the direct quota probe is disabled. The same binary installed as `atop` prints a compact table when piped (or with `--once`), and `atop --json` prints the machine form.

Both views show active cooldowns and disabled holds from `auth-router status`, including for Antigravity. These rows report the router's known hold expiry, or for a disabled Google account the command that ends it, not a quota percentage or a Google usage reading. The JSON output includes the same holds separately from quota windows.

On a terminal `atop` is a full-screen view in the spirit of btop: one rounded box per account with the provider's panel number in its title, a gradient meter, percentage, reset countdown and braille usage history for every window, and a balance bar for money and credit budgets. Windows of one account that report the same usage and the same reset instant are one shared quota pool and draw as a single row, labelled by the model in use (`gemini-4-neon`, `claude-opus-5-5`) or else by the pool's first model, with `+N` for the other members; a model whose usage or reset diverges from its pool keeps its own row. The piped table groups the same way; `--json` always lists every window. Boxes stack vertically in a single aligned column by default (press `v` to toggle balanced multi-column layout); spare height turns the one-line history into taller graphs, and tight heights share horizontal borders and trim rows to `+N more` before scrolling (`j`/`k` or arrows) moves boxes off-screen. Fetches run in a child process so keys stay live, only changed cells are redrawn, and the terminal is restored on exit, suspend, `SIGTERM` and crashes. `NO_COLOR` drops colour; `COLORTERM=truecolor` enables 24-bit colour.

Keys: `q` quit, `r` refresh now (the daemon still rate-limits), `v` toggle vertical stack / multi-column layout, `1`-`4` show or hide a provider panel, `e` expand or collapse shared quota pools, `+`/`-` refresh interval (10 s to 10 min, default 60 s), `j`/`k` or `↑`/`↓` scroll when boxes overflow, `h` help.

History is a by-product of readings the view already shows: each time it receives an account reading with a newer `fetched_ms` (from the daemon, or from its own cache-honouring probe in `--direct` mode) it appends one sample per window to `$XDG_STATE_HOME/atop/history` (default `~/.local/state/atop/history`; at most 240 samples per series, series unseen for 30 days are dropped). It never triggers a provider request. `--now-ms MS` freezes the clock for reproducible output.

The daemon probes accounts in parallel (20 s ceiling per round; a slow or failing account gets its own error row), refreshes tokens through the same locked refresh path as `token`, and caches each account's reading: Anthropic for 5 minutes, others for 2 minutes, longer after errors or a `Retry-After`. The restricted socket cannot run `quota`.

## Antigravity ACP accounts

Each `antigravity-acp` account is its own native `agy acp --gemini-dir <dir>` instance. `<dir>` is `$AUTH_ROUTER_ACP_DIR/<name>`, else `$XDG_DATA_HOME/omp/antigravity-acp/<name>`, else `$HOME/.local/share/omp/antigravity-acp/<name>`, else `<state dir>/antigravity/<name>`.

`auth-router login antigravity-acp <name>` runs `${AGY_BIN:-agy} acp --gemini-dir <dir> --login` with `SSH_TTY=agy-acp-file-auth` (so agy keeps its OAuth token in `<dir>/antigravity-cli/antigravity-oauth-token` instead of the shared keyring) and without `GOOGLE_APPLICATION_CREDENTIALS`, `GOOGLE_CLOUD_PROJECT`, `GOOGLE_CLOUD_QUOTA_PROJECT`, `GEMINI_API_KEY` or `GOOGLE_API_KEY`. auth-router never reads, copies or stores that token; it records only the account's email in `<dir>/crest-login.json`. An account is routable once both files exist, and `token antigravity-acp <model>` answers with its `acp_dir`, rotating and cooling like any other credential. An account that is not routable is skipped as never signed in only while its `crest-login.json` is readable and records no sign-in and there is no token file, which is what an unfinished first `login` leaves. Otherwise it counts as signed out and stops Google, as below.

`--only <provider>:<name>` (`only` on the wire) limits that provider's candidates on `token` and `route` to one credential, so an account that is cooling down is never swapped for another account of the same provider; credentials of other providers in a `route` chain stay as they are. An `--only` entry that names no stored credential (or, on `token`, a credential of another provider) is an error.

On `token`, `--only` may name an ordered list, `antigravity-acp:agy2,antigravity-acp:agy1`: the first credential that can serve wins, and the walk moves to the next one only while the earlier one is held by an ordinary usage-limit cooldown. A credential held as disabled (`cool <id> [model] <duration> --reason disabled`, `"reason": "disabled"` on the wire, for an account the provider has shut off) stops the walk: the reply is held with `"reason": "disabled"` and `held_id`, so callers go to another provider instead of another account. A credential that is not signed in also stops the walk.

## One Google rule

Only a usage limit (429) may move a call from one Google login to another, across `antigravity-acp`, `google-antigravity` and `google-gemini-cli`. Anything else stops all three: the call goes to a non-Google candidate of a `route` chain or gets an error. API keys are not stopped.

| Trigger on one Google login | Google stays stopped until |
| --- | --- |
| refused login (`invalid_grant`) | it is signed in again or removed; `enable google` refuses meanwhile |
| signed-out Antigravity ACP account, including one whose files cannot show that it was never signed in | it is signed in again or removed; `enable google` refuses meanwhile |
| disabled hold, which has no end time whatever duration was sent | `auth-router enable google`; no bot runs it without y0usaf's explicit yes, and the restricted socket refuses it |
| 402 | the hold ends |
| 404 `model_not_found` (for requests naming that model only) | the login is signed in again, removed or forgotten |

`status` and `atop` show each Google login as `stopped` or `needs sign-in` meanwhile.

## Build and check

```sh
nix build --no-link
nix flake check
python3 tests/oracle.py ./auth-router
```
