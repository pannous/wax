#!/usr/bin/env bash
# the draft exporter compiled (--build) and run on a program: export.sh [--build] <program.wax> > <forms.lean>
root=/Volumes/Worktrees/language-proof; cases=$root/probes/language/cases
bin=/Volumes/Worktrees/Build/wax-store/wax1-f0a9baf171ecf097/bin
if [ "$1" = --build ]; then shift; cp "$cases/forms_exported.wax" "$cases/tree/wax/proofs/language/"
(cd $bin/wax-seed && ../wax --heap-mb 4096 wax.wasm "$cases/tree/wax/proofs/language/forms_exported.wax" "$cases/forms_exported.wasm") >&2 || exit 1; fi
$bin/wax --heap-mb 4096 "$cases/forms_exported.wasm" "$root/wax/" "$1"
