#!/usr/bin/env bash
# the changed tree's checker, its exported forms written as the clone's terms_forms.lean, in a job slot
here=$(cd "$(dirname "$0")" && pwd)
wax=$(readlink -f "$(command -v wax)")
if [ "$1" != held ]; then exec bash "$here/../../../scripts/job-slot.sh" bash "$here/export.sh" held; fi
[ -f "$here/forms_exported.wasm" ] || (cd "$(dirname "$wax")/wax-seed" && "$wax" --heap-mb 4096 wax.wasm "$here/tree/wax/prove/forms_exported.wax" "$here/forms_exported.wasm") || exit 1
{ echo 'import forms'; "$wax" --heap-mb 4096 "$here/forms_exported.wasm" "$here/tree/wax/" "$here/tree/wax/proofs/language/checker.wax"; } > "$here/terms_forms.new" || exit 1
wc -l "$here/terms_forms.new" "$here/knot/terms_forms.lean"
diff <(cut -c1-60 "$here/terms_forms.new") <(cut -c1-60 "$here/knot/terms_forms.lean") | head -20
cmp "$here/terms_forms.new" "$here/knot/terms_forms.lean"
