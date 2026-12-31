#!/bin/sh
# Copies the programs of the conformance suite and the standard library into the
# corpus of each fuzz target.
set -eu
cd "$(dirname "$0")"
for target in lex_parse check lower codegen; do
    mkdir -p "corpus/$target"
    find ../../tests/conformance ../../stdlib -name '*.paco' -size -32k | while read -r file; do
        name=$(printf '%s' "${file#../../}" | tr '/' '-')
        cp "$file" "corpus/$target/$name"
    done
done
