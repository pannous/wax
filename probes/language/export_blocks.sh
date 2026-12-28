#!/usr/bin/env bash
# the draft program with blocks of types runs, and its forms are exported
source "$(dirname "$0")/../../test/wax/compile.sh"
wax=$(tools_built) || exit 1
here="$tree/probes/language"
"$wax" "$here/blocks.wax"
(cd "$(dirname "$wax")/wax-seed" && "$wax" --heap-mb 4096 wax.wasm "$tree/wax/prove/forms_exported.wax" "$here/forms_exported.wasm") || exit 1
{ echo 'import forms'; "$wax" --heap-mb 4096 "$here/forms_exported.wasm" "$tree/wax/" "$here/blocks.wax"; } > "$here/blocks_forms.lean"
wc "$here/blocks_forms.lean"
for w in inductive_declared case_checked binder_entered positive recursors_made unnested; do echo "$w $(/usr/bin/grep -aoE "^⟨\"[0-9]+#[0-9]+ $w [^\"]*" "$here/blocks_forms.lean")"; done
