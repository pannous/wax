#!/usr/bin/env bash
# scripts/fuel.sh <compiler>:<source>…: the wasm operators a compiler runs compiling a source, wasmtime's fuel, the same
# on every run, under any load and in any folder: the compiler sees both by fixed names, as a path's letters are work, and
# without what other runs left there, as it lists its folders (no measure of the collector or of the host's work). Each
# of the two is a commit or `here`, this tree; a source may be `seed` too, the source at the last change of
# wax-seed.lock, as test_self.sh compiles.
# A compiler is taken built from the store (test/wax/test_hello.sh builds a tree's), or is the folder holding a wax1.wasm.
#   scripts/fuel.sh here:here here:seed origin/main:origin/main
cd "$(dirname "$0")/.." || exit 1
source scripts/lib/wax-beside.sh
# the folder of wasmtime's library beside a native wax
library_beside() { echo "$(dirname "$(readlink -f "$1")")/lib"; }
WASMTIME_LIBRARY=$(library_beside "$(command -v wax)")
# the headers installed beside the library of the first wax on PATH that has them: a tree's own wax, which leads PATH in
# the tests, has a copy of the library alone (test/wax/compile.sh native_wax_built)
WASMTIME_HEADERS=$(type -aP wax | while read -r wax; do headers=$(library_beside "$wax")/include; [ ! -f "$headers/wasmtime.h" ] || { echo "$headers"; break; }; done)
# what runs leave in a compiler's and a tree's folders: certificates, machine code, shaped modules
LEFTOVERS=(-name '*.certs*' -o -name '*.cwasm' -o -name '*.shaped')
folder=$PWD/data/fuel
[ $# -gt 0 ] || { awk 'NR > 1 { if (!/^#/) exit; sub(/^# ?/, ""); print }' "$0"; exit 2; }
# the tree of a commit, unpacked once, or this one
tree_of() {
	[ "$1" != here ] || { echo "$PWD"; return; }
	local commit
	if [ "$1" = seed ]; then commit=$(git log -1 --format=%H -- wax-seed.lock); else commit=$(git rev-parse --verify --quiet "$1^{commit}") || { echo "no commit $1" >&2; return 1; }; fi
	[ -d "$folder/$commit" ] || { mkdir -p "$folder/$commit.new" && git archive "$commit" | tar -x -C "$folder/$commit.new" && mv "$folder/$commit.new" "$folder/$commit"; } || return 1
	echo "$folder/$commit"
}
# clean_copy <folder> <copy> <part>…: the copy, in the counting's own folder, made anew of these parts of the folder
clean_copy() {
	local copy=$folder/$2
	rm -rf "$copy" && mkdir -p "$copy" && (cd "$1" && shift 2 && find "$@" -type f ! \( "${LEFTOVERS[@]}" \) -print0 | cpio -0pdm --quiet "$copy") && echo "$copy"
}
mkdir -p "$folder"
# the structs of another version's header may differ, and nothing else would say so; the library names its own version in
# the paths of its sources
[ -n "$WASMTIME_HEADERS" ] || { echo "fuel: no wax on PATH has wasmtime.h in the lib/include beside it" >&2; exit 1; }
header_version=$(sed -n 's/^#define WASMTIME_VERSION "\(.*\)"/\1/p' "$WASMTIME_HEADERS/wasmtime.h")
library_version=$(grep -aoE -m1 'wasmtime-c-api-impl-[0-9]+\.[0-9]+\.[0-9]+' "$WASMTIME_LIBRARY"/libwarp_wasmtime.dylib | sed -n '1s/.*-//p')
[ -n "$header_version" ] && [ "$header_version" = "$library_version" ] || { echo "fuel: $WASMTIME_HEADERS/wasmtime.h is version ${header_version:-unknown}, $WASMTIME_LIBRARY has ${library_version:-unknown}: install both of one version" >&2; exit 1; }
# built each time, in under a second: the library an earlier one was linked with goes with its build
clang -O1 -I"$WASMTIME_HEADERS" scripts/lib/fuel.c -o "$folder/fuel" -L"$WASMTIME_LIBRARY" -lwarp_wasmtime -Wl,-rpath,"$WASMTIME_LIBRARY" || exit 1
status=0
for pair in "$@"; do
	from=$(tree_of "${pair#*:}") || exit 1
	store=${pair%%:*}
	[ -f "$store/wax1.wasm" ] || { built=$(tree_of "$store") && store=$WAX_STORE/wax1-$(wax_compiler_key "$built" "$(wax_seed_found)"); } || exit 1
	[ -f "$store/wax1.wasm" ] || { echo "$pair: ${pair%%:*} has no built compiler ($store): run its test/wax/test_hello.sh" >&2; status=1; continue; }
	from=$(clean_copy "$from" source wax "$WAX_LIBRARY") && compiler=$(clean_copy "$store" compiler wax1.wasm "${WAX_BESIDE[@]}" "${WAX_SOURCES[@]}") || exit 1
	# the compiler's own warm state and library module stand beside the source it compiles
	for file in "$WAX_WARM" "$WAX_LIBRARY_MODULE"; do cp "$store/${file##*/}" "$from/$file" || exit 1; done
	counted=$(scripts/job-slot.sh --measure "$folder/fuel" "$compiler/wax1.wasm" /made="$folder" /compiler="$compiler" /source="$from" -- /compiler/wax1.wasm /source/wax/compiler.wax out.wasm 2>&1) || status=1
	echo "$pair: $(tail -3 <<<"$counted")"
done
exit $status
