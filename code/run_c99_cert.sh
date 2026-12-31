#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
SRC="$SCRIPT_DIR/certify_theta_minimax.c"
OUT_DIR="${OUT_DIR:-$SCRIPT_DIR/../results}"
mkdir -p "$OUT_DIR"

BIN_O0="$OUT_DIR/.cert_O0"
BIN_O2="$OUT_DIR/.cert_O2"
BIN_SAN="$OUT_DIR/.cert_san"
OUT_O0="$OUT_DIR/.c99_o0.txt"
OUT_O2="$OUT_DIR/.c99_o2.txt"
OUT_SAN="$OUT_DIR/.c99_san.txt"
trap 'rm -f "$BIN_O0" "$BIN_O2" "$BIN_SAN" "$OUT_O0" "$OUT_O2" "$OUT_SAN"' EXIT

CC="${CC:-gcc}"
FLAGS_COMMON="-std=c99 -Wall -Wextra -Werror -ffp-contract=off -mno-fma -fno-builtin"

$CC $FLAGS_COMMON -O0 "$SRC" -o "$BIN_O0"
$CC $FLAGS_COMMON -O2 "$SRC" -o "$BIN_O2"

VLIMIT=$(ulimit -v || echo "unlimited")
if [ "$VLIMIT" = "unlimited" ]; then
  SAN_FLAGS="-fsanitize=undefined,address"
  SAN_LABEL="UBSan+ASan"
else
  SAN_FLAGS="-fsanitize=undefined"
  SAN_LABEL="UBSan"
fi
$CC $FLAGS_COMMON -O1 -g $SAN_FLAGS "$SRC" -o "$BIN_SAN"

FMA_O0=$(objdump -d "$BIN_O0" | grep -Eic '\bv?fn?m(add|sub)' || true)
FMA_O2=$(objdump -d "$BIN_O2" | grep -Eic '\bv?fn?m(add|sub)' || true)
if [ "$FMA_O0" -ne 0 ] || [ "$FMA_O2" -ne 0 ]; then
  echo "FAIL: nonzero FMA instructions (O0=$FMA_O0, O2=$FMA_O2)" >&2
  exit 1
fi

"$BIN_O0" > "$OUT_O0"
"$BIN_O2" > "$OUT_O2"
"$BIN_SAN" > "$OUT_SAN"
"$BIN_O2" --selftest > /dev/null
"$BIN_SAN" --selftest > /dev/null

SHA_O0=$(sha256sum "$OUT_O0" | awk '{print $1}')
SHA_O2=$(sha256sum "$OUT_O2" | awk '{print $1}')
SHA_SAN=$(sha256sum "$OUT_SAN" | awk '{print $1}')

if [ "$SHA_O0" != "$SHA_O2" ] || [ "$SHA_O0" != "$SHA_SAN" ]; then
  echo "FAIL: output digest mismatch O0=$SHA_O0 O2=$SHA_O2 SAN=$SHA_SAN" >&2
  exit 1
fi

echo "flags: $FLAGS_COMMON"
echo "FMA=0 (O0=$FMA_O0, O2=$FMA_O2)"
echo "-O0 == -O2 (SHA256=$SHA_O0)"
echo "-O0 == -O2 == sanitized (SHA256=$SHA_SAN)"
echo "sanitizer-mode: $SAN_LABEL"
cat "$OUT_O2"
