# auth-router decision, in Lean

The decision in `src/policy.c`, plus the parts of `src/daemon.c` and `src/store.c` that change what it sees, as one pure state machine: `step state now event` gives the next state and the replies. Around it, `Daemon/` keeps the C daemon's files, renews tokens, signs in, reads quotas, draws `atop` and serves the C daemon's sockets and commands. Nothing installs it.

- `AuthRouter/Decide.lean`: which login may serve a request.
- `AuthRouter/Machine.lean`: holds, sign-ins, order, token renewal.
- `AuthRouter/Proofs.lean`: what is proved about both.
- `Daemon/Store.lean`: the same state files and locks as the C code, so the C binary can take over again. One file is new, `refused`: the logins set aside, each with a hash of the refused refresh token, so any new sign-in ends it.
- `Daemon/Renew.lean`: token renewal. `curl` writes the reply straight to a `renew-*.json` file and keeps the renewal lock while it runs, so a reply survives the death of this program.
- `Daemon/Core.lean`: each request reads the files, takes one `step` and writes back what changed.
- `Daemon/Handle.lean`: the wire requests and replies.
- `Daemon/Serve.lean`: the daemon. It polls `curl` through a pidfd and retries a held renewal lock on a timer, so no request waits behind another. The listener is `Files/Listen.lean` from `bot-tools`.
- `Daemon/Cli.lean`: the commands of `src/main.c`. `auth-router-lean '{"op":"token","provider":"anthropic"}'` still answers one wire request and exits.
- `Daemon/Client.lean`: one request, to the daemon or `--direct`.
- `Daemon/Http.lean`: one HTTPS request through `curl`; the URL, headers and body go on its standard input, not its arguments.
- `Daemon/Login.lean`: sign-in as in `src/oauth.c` and `src/main.c`: the Anthropic and Stencil PKCE flows with a loopback callback or a pasted address, device codes and Cursor polling kept in `flows.json`, and `agy acp --login` with `acp-confirm`.
- `Daemon/Quota.lean`: the usage probes of `src/quota.c`. Each account is read by its own process of this program, so a slow provider does not stall the others; the daemon collects in a further process and keeps answering.
- `Daemon/Atop.lean`: the table and full screen of `src/atop.c`, run by `quota` or by invoking the binary through a link named `atop`.

Not Lean: `curl` (HTTPS), found on `PATH`. Building needs `martel` and `bot-tools` checked out beside this repo, as Noishe does; `martel` compiles `.lake/build/bin/auth-router-lean` to a static binary.

Against the C code it differs on purpose:

- A login whose renewal answers `invalid_grant` is set aside until it is signed in again or removed, and the request moves to the next ready login. Google logins (`antigravity-acp`, `google-antigravity`, `google-gemini-cli`) are the exception: all are held as disabled until `enable google`, and `enable google` is refused, naming the login, while a refused one is still there. `forget` does not clear a refusal.
- Only a usage limit (429) moves from one Google login to another. A refused login, a 402, an organisation refusal (403) or a disabled hold on one of them shuts all three providers. While a refused login is stored, requests answer `sign_in` with `held_id` as the C code does, `--only` another account included. A `model_not_found` takes that model away from all Google logins. A login is not passed over because `rotate_from` named it or its provider was excluded. `--only`, `--prefer`, `--top` and the stored order still choose a login. Other providers, API keys included, are as before.
- A signed-out Google login (it was signed in and its token is gone, it has a token that no sign-in is recorded for, or nothing on disk says whether it ever was) stops all of Google until it is signed in again or removed. Requests answer `sign_in` with `held_id`, `--only` another account is refused too, and `enable google` is refused, naming the login. A login that has never signed in (no token file, and its `crest-login.json` records no sign-in) is not a candidate and is skipped; named with `--only`, it answers `not_signed_in`.
- A login and model can carry both a usage-limit hold and a disabled hold, so a 429 reported while it is disabled is kept and the longer one wins.
- A request that waited for a renewal is decided again, so a hold placed meanwhile applies.
- Stopping the daemon leaves a running `curl` alone. It keeps the renewal lock until it ends, and whoever renews that login next uses its reply. Replies left on disk are otherwise recorded when the daemon starts.
- `status` says `needs sign-in` for a refused login and `stopped` for the other Google logins while Google is off. `list` has the states `needs-sign-in` and `stopped`. `status` does not read the quota readings the C daemon caches.
- `--only` takes ids of stored logins of an asked provider (`deepseek:d2`, or `deepseek` for the login of that name). Anything else, in a list too, is an error.

```sh
lake build
sh parity/build.sh OUT
python3 parity/decide.py OUT 200000 1
python3 parity/cli.py OUT 250 1
python3 parity/refresh.py OUT
python3 parity/oracle.py OUT
python3 parity/store.py OUT .lake/build/bin/auth-router-lean 40 1
python3 parity/renew.py OUT .lake/build/bin/auth-router-lean
mkdir OUT/bin && cp .lake/build/bin/auth-router-lean OUT/bin/auth-router
ln -s auth-router OUT/bin/atop && ln -s auth-router OUT/bin/crest-auth
python3 ../tests/e2e.py OUT/bin/auth-router --lean
```

`tests/e2e.py --lean` runs the built binary against fake providers, with the cases of the C code's routing fixes; the ones it does not pass yet are listed in `LEAN_GAPS` and printed as `NOT YET ON LEAN`. Without `--lean` it expects the behaviour of the C code in `src/`, which skips a signed-out Google login. `store.py` and `renew.py` run the built binary on fake logins: `store.py` against the C daemon on copies of the same state, `renew.py` against a stand-in token server, with `kill -9` during renewal.
