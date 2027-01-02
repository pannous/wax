#!/usr/bin/env bash
# probes/products/carried.sh [again]: Lean reads the kernel's modules up to carried.lean against this tree's own forms,
# without the rest of test_language_proof; `again` takes only carried.lean anew, in the folder made before
proof=products
PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.34.1/bin:$PATH"  # the launcher hangs while cfprefsd does not answer
tree=$(cd "$(dirname "$0")/../.." && pwd -P)
if [ "${1-}" = again ]; then
	cd "$tree/data/wax-tests/products/modules" && cp "$tree/wax/proofs/language/kernel/carried.lean" . && time LEAN_PATH=. lean -R . -o carried.olean carried.lean; exit
fi
source "$tree/test/wax/lean_modules.sh"
LEAN_JOBS=2
echo "folder $folder"
cp "$language/kernel/carried.lean" "$modules/"
forms_module terms terms_forms
shared_modules; modules_built
rm -f "$data/products"; ln -s "$folder" "$data/products"
grep -m5 error "$modules"/*.said || echo "all read"
cat "$modules/carried.said"
