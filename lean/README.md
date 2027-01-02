# auth-router decision, in Lean

The decision in `src/policy.c`, plus the parts of `src/daemon.c` and `src/store.c` that change what it sees, as one pure state machine: `step state now event` gives the next state and the replies. Around it, `Daemon/` keeps the C daemon's files, renews tokens, signs in, reads quotas, draws `atop` and serves the C daemon's sockets and commands. Nothing installs it.

These three are in the repo jinki:

- `blocks/Signin/Decide.lean`: which login may serve a request.
- `blocks/Signin/Machine.lean`: holds, sign-ins, order, token renewal.
- `blocks/Signin/Proofs.lean`: what is proved about both.
- `Daemon/Store.lean`: the same state files and locks as the C code, so the C binary can take over again. One file is new, `refused`: the logins set aside, each with a hash of the refused refresh token, so any new sign-in ends it.
- `Daemon/Renew.lean`: token renewal. `curl` writes the reply straight to a `renew-*.json` file and keeps the renewal lock while it runs, so a reply survives the death of this program. The sign-in it started from is kept beside it in `renew-*.json.from`. `afterReply` stores the reply only over exactly that sign-in. If another is stored by then, its access token and end stay; only when it still has the old refresh token does it take the one from the reply, since the provider may have ended the old one.
- `Daemon/Core.lean`: each request reads the files, takes one `step` and writes back what changed.
- `Daemon/Handle.lean`: the wire requests and replies.
- `Daemon/Serve.lean`: the daemon. It polls `curl` through a pidfd and retries a held renewal lock on a timer, so no request waits behind another. The listener is `Files/Listen.lean` from `bot-tools`.
- `Daemon/Cli.lean`: the commands of `src/main.c`. `auth-router-lean '{"op":"token","provider":"anthropic"}'` still answers one wire request and exits.
- `Daemon/Client.lean`: one request, to the daemon or `--direct`.
- `Daemon/Http.lean`: one HTTPS request through `curl`; the URL, headers and body go on its standard input, not its arguments.
- `Daemon/Login.lean`: sign-in as in `src/oauth.c` and `src/main.c`: the Anthropic and Stencil PKCE flows with a loopback callback or a pasted address, device codes and Cursor polling kept in `flows.json`, and `agy acp --login` with `acp-confirm`.
- `Daemon/Quota.lean`: the usage probes of `src/quota.c`. Each account is read by its own process of this program, so a slow provider does not stall the others; the daemon collects in a further process and keeps answering.
- `Daemon/Atop.lean`: the table and full screen of `src/atop.c`, run by `quota` or by invoking the binary through a link named `atop`.

Not Lean: `curl` (HTTPS), found on `PATH`. Building needs `martel` and `bot-tools` checked out beside this repo, as Noishe does; `martel` compiles `.lake/build/bin/auth-router-lean` to a static x86-64 binary. The flake builds it as `packages.x86_64-linux.auth-router-lean` from the pinned `martel` and `bot-tools` inputs, proofs included, and the checks `e2e-lean` and `oracle-lean` run it. The `bot-tools` input is its `feat/unused-defs` branch.

`lake build` also runs `repo-check` of `bot-tools`, and no program is made unless it passes: a definition that no program uses is refused, and `repo-check.allow` names every module that may do IO and every function that Lean does not show to end.

Routing answers as the C code with its routing fixes (`fix/c-routing-faults`):

- Google logins are the `acp` and `oauth` accounts of `antigravity-acp`, `google-antigravity` and `google-gemini-cli`. API keys of those providers are outside the rules below.
- All of Google stops while, in this order of precedence: a Google login is switched off (a disabled hold, until `enable google`); a refused one is stored; a signed-out one is stored; a 402 or organisation refusal (403) holds one; or one has answered `model_not_found` for an asked model.
- A refused Google login leaves no hold. The requests waiting on that renewal get an error. Signing it in again or removing it ends that stop and no other. `enable google` is refused while it is stored.
- A refused login of another provider is set aside until it is signed in again, removed or forgotten, and requests move on.

It differs on purpose:

- Only a usage limit moves from one Google login to another; `rotate_from` and `exclude_provider` don't. `--only`, `--prefer`, `--top` and the stored order still choose a login.
- A usage limit reported for a login that holds a disabled hold is kept beside it, and the longer one wins. The C code drops it.
- No Google token is renewed while Google is stopped. The C daemon renews in the background.
- Stopping the daemon leaves a running `curl` alone. It keeps the renewal lock until it ends, and whoever renews that login next uses its reply. Replies left on disk are otherwise recorded when the daemon starts.
- A late token reply, or a late refusal, does not undo a newer sign-in. The C code stores every reply over whatever is there.
- `status` does not read the quota readings the C daemon caches.

```sh
lake build
sh parity/build.sh OUT MBEDTLS C_SRC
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

`C_SRC` is the `src` folder of the C code with the routing fixes; `parity/` compares against it. `tests/e2e.py --lean` runs the built binary against fake providers and adds the cases of the routing fixes. Without `--lean` it expects the behaviour of the C code in this repo's `src/`, which skips a signed-out Google login. `store.py` and `renew.py` run the built binary on fake logins: `store.py` against the C daemon on copies of the same state, `renew.py` against a stand-in token server, with `kill -9` during renewal.
