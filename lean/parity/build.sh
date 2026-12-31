set -eu
here=$(cd "$(dirname "$0")" && pwd)
out=${1:?usage: build.sh OUTDIR [MBEDTLS_DIR] [C_SRC]}
mbed=${2:-$(dirname "$(dirname "$(ls -d /luin/pkgs/*-mbedtls-3*/include/mbedtls | head -1)")")}
src=${3:-$here/../../src}
if ! grep -q auth_google_stop "$src/store.h"; then
  echo "build.sh: $src has no routing fixes; give the src folder of fix/c-routing-faults as C_SRC" >&2
  exit 1
fi
mkdir -p "$out/obj"
objs=
for c in "$src"/*.c; do
  o=$out/obj/$(basename "${c%.c}").o
  cc -std=c11 -O1 -w -I"$src" -I"$mbed/include" -c "$c" -o "$o"
  case $o in */main.o) ;; *) objs="$objs $o" ;; esac
done
libs="$mbed/lib/libmbedtls.a $mbed/lib/libmbedx509.a $mbed/lib/libmbedcrypto.a $mbed/lib/libeverest.a $mbed/lib/libp256m.a -lm"
cc $objs "$out/obj/main.o" -o "$out/auth-router-c" $libs
cc -std=c11 -O1 -Wall -Wextra -Werror -I"$src" "$here/harness.c" $objs -o "$out/policy-c" $libs
(cd "$here/.." && lake build >/dev/null)
cp "$here/../.lake/build/bin/parity" "$out/policy-lean"
