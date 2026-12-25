# the helper of the shell tests that check what a run says (source it): check <what> <got> <expected> counts a failure
failures=0
# what the native wax says where a library is missing: on the Mac, which has them all, that is a failure like any other
LIBRARY_MISSING='decoding an? [A-Z0-9]+ needs .*install|is not built into this wax|no libwgpu_native beside wax|the libraries it links \(uniscript\)'
library_missing() { [ "$(uname)" != Darwin ] && grep -m1 -E "$LIBRARY_MISSING" <<<"$1"; }
# skipped <what> <why>: a check this machine cannot run, neither green nor red
skipped() { echo "⊘ $1: skipped, $2"; }
check() {
	local missing
	if [ "$2" = "$3" ]; then echo "✓ $1"
	elif missing=$(library_missing "$2"); then skipped "$1" "$missing"
	else echo "✗ $1: got $2, expected $3"; failures=$((failures + 1)); fi
}
