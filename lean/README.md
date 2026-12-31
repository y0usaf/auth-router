# auth-router decision, in Lean

The decision in `src/policy.c`, plus the parts of `src/daemon.c` and `src/store.c` that change what it sees, as one pure state machine: `step state now event` gives the next state and the replies. Around it, `Daemon/` keeps the C daemon's files and renews tokens. It is not a daemon yet: there is no socket or sign-in, and nothing installs it.

- `AuthRouter/Decide.lean`: which login may serve a request.
- `AuthRouter/Machine.lean`: holds, sign-ins, order, token renewal.
- `AuthRouter/Proofs.lean`: what is proved about both.
- `Daemon/Store.lean`: the same state files and locks as the C code, so the C binary can take over again. One file is new, `refused`: the logins set aside, each with a hash of the refused refresh token, so any new sign-in ends it.
- `Daemon/Renew.lean`: token renewal. `curl` writes the reply straight to a `renew-*.json` file and keeps the renewal lock while it runs, so a reply survives the death of this program.
- `Daemon/Core.lean`: each request reads the files, takes one `step` and writes back what changed.
- `Router.lean`: `auth-router-lean '{"op":"token","provider":"anthropic"}'` answers one wire request and exits.

Not Lean: `curl` (HTTPS), found on `PATH`. Building needs `martel` and `bot-tools` checked out beside this repo, as Noishe does; `martel` compiles `.lake/build/bin/auth-router-lean` to a static binary.

Against the C code it differs on purpose:

- A login whose renewal answers `invalid_grant` is set aside until the next sign-in and the request moves to the next ready login. Google logins are the exception: `antigravity-acp`, `google-antigravity` and `google-gemini-cli` are all held as disabled until `enable google`, so a refused Google login never leads to another one. An organisation refusal (403) of a Google login does the same.
- A disabled hold on any of those three providers shuts all of them.
- A login and model can carry both a usage-limit hold and a disabled hold, so a 429 reported while it is disabled is kept and the longer one wins.
- A request that waited for a renewal is decided again, so a hold placed meanwhile applies.
- `--only` with a bare id such as `deepseek` limits that provider to that login.

```sh
lake build
sh parity/build.sh OUT
python3 parity/decide.py OUT 200000 1
python3 parity/cli.py OUT 250 1
python3 parity/refresh.py OUT
python3 parity/oracle.py OUT
python3 parity/store.py OUT .lake/build/bin/auth-router-lean 40 1
python3 parity/renew.py OUT .lake/build/bin/auth-router-lean
```

The last two run the built binary on fake logins: `store.py` against the C daemon on copies of the same state, `renew.py` against a stand-in token server, with `kill -9` during renewal.
