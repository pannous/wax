#!/usr/bin/env bash
# a program's module read with the drafts beside the forms the draft exporter printed: read.sh <program> <module file>
here=$(cd "$(dirname "$0")" && pwd); cd "$here/wasm"; p=$1
{ echo 'import forms'; sed '$!b' "$here/shared/$p.forms" | sed 's/, false⟩$/, .endless⟩/'; } >"${p}x_forms.lean"
printf 'import decoded\nimport %sx_forms\nnamespace Language.Wasm\nopen Language.Forms\ncompiled_functions module "%s"\ntheorem compile_all : compiles exported module.places module.entries = true := by decide +kernel\nrests_on compile_all\nend Language.Wasm\n' "$p" "$2" >"${p}x.lean"
bash "$here/m.sh" "${p}x_forms" "${p}x" >"$here/$p.read" 2>&1
grep -v "^  " "$here/$p.read" | cut -c1-300 | head -20; grep -c "^  not " "$here/$p.read"
