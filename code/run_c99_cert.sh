#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
flags=(-std=c99 -Wall -Wextra -Werror -pedantic -ffp-contract=off -mno-fma -fno-builtin)
base="$PWD/results/cert_$$"
trap 'for name in O0 O2 san; do if [[ -f "$base.$name" ]]; then unlink "$base.$name"; fi; done' EXIT
for name in O0 O2 san; do
    options=("-$name")
    if [[ $name == san ]]; then
        options=(-O1 -fsanitize=undefined -fno-sanitize-recover=all -fno-omit-frame-pointer)
    fi
    bin="$base.$name"
    "${CC:-cc}" "${flags[@]}" "${options[@]}" code/certify_euler_column.c -o "$bin"
    objdump -d "$bin" | awk 'tolower($0) ~ /v?fn?m(add|sub)/ {bad=1} END {exit bad}'
    digest=$("$bin" --selftest | sha256sum | cut -d' ' -f1)
    if [[ $name == O0 ]]; then reference=$digest; fi
    [[ $reference == "$digest" ]] || exit 1
done
"$base.O2" --selftest
printf 'FMA=0, -O0 == -O2 == UBSan, SHA-256=%s\n' "$reference"
