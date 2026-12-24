#!/usr/bin/env bash
# scripts/compiler-build.sh: a tree's built compiler carried from one machine to another, so a run there for the same
# tree builds only what is its own system's (the native wax, the machine code *.cwasm): the cloud's landing run packs
# it, the Mac's landing places it before its smoke test
#   scripts/compiler-build.sh pack <tree> <archive>    the portable files of the tree's built compiler folder
#                                                      (test/wax/compile.sh), and its key, in one xz archive
#   scripts/compiler-build.sh place <tree> <archive>   the archive's files put whole into the folder the tree's tests
#                                                      find (wax1-<key> in the store), when its key is the tree's
set -uo pipefail
# the file in the archive naming the inputs it was built from (wax_compiler_key)
KEY_FILE=compiler.key
# the compiler steps a build makes: wax0 by the seed, wax1 by wax0 (test/wax/compile.sh)
BUILT_STEPS=1
MACHINE_CODE='*.cwasm'
USAGE_STATUS=2

usage() { sed -n '2,8s/^# \{0,1\}//p' "$0"; }
fail() { echo "compiler-build: $*" >&2; exit 1; }
[ $# -eq 3 ] && [[ $1 == pack || $1 == place ]] || { usage >&2; exit $USAGE_STATUS; }
action=$1 archive=$3
tree=$(cd "$2" 2>/dev/null && pwd -P) || { echo "compiler-build: no tree at $2" >&2; exit $USAGE_STATUS; }
source "$tree/scripts/lib/wax-beside.sh" && source "$tree/scripts/lib/platform.sh" || fail "$tree is no wax tree"
command -v wax >/dev/null || fail "no native wax on PATH: its seed names the compiler (scripts/refresh-seed.sh)"
key=$(wax_compiler_key "$tree" "$(wax_seed_found)") || fail "the key of $tree was not computed"
folder="$(wax_builds_found "$tree")/wax1-$key"
# the folder's portable parts: each compiler step, its library and warm state, the library modules the steps wrote,
# what a compiler reads beside itself and its seed folder, the tools built; not the source a build copied in
parts=("${WAX_LIBRARY_MODULE##*/}" "${WAX_WARM##*/}" "${WAX_BESIDE[@]}" "${WAX_SOURCES[@]}" wax-seed)
for ((step = 0; step <= BUILT_STEPS; step++)); do parts+=("wax$step.wasm"); done
# (macOS's tar writes no extended attributes or ._ files, which GNU tar names and skips)
packed() { COPYFILE_DISABLE=1 tar --no-xattrs --exclude "$MACHINE_CODE" -cJf "$@"; }

if [ "$action" = pack ]; then
	build_output_ready "$folder/wax$BUILT_STEPS.wasm" && build_output_ready "$folder/wax-seed/wax.wasm" || fail "$folder holds no built compiler and seed folder: run test/wax/test_hello.sh in $tree first"
	scratch=$(mktemp -d "$(wax_tree_data "$tree")/pack.XXXXXX") || exit 1
	trap 'rm -rf "$scratch"' EXIT
	echo "$key" >"$scratch/$KEY_FILE"
	parts+=($(cd "$folder" && echo $WAX_LIBRARY_LINKED))
	packed "$archive" -C "$scratch" "$KEY_FILE" -C "$folder" "${parts[@]}" || fail "$archive was not written"
	echo "compiler-build: packed wax1-$key into $archive ($(du -h "$archive" | cut -f1))"
	exit 0
fi

[ -f "$archive" ] || fail "no archive at $archive"
packed_key=$(tar -xJOf "$archive" "$KEY_FILE" 2>/dev/null)
[ "$packed_key" = "$key" ] || fail "$archive holds the compiler of key '$packed_key', not $tree's $key: its tree, its seed or the build's steps differ; nothing placed"
if build_output_ready "$folder/wax$BUILT_STEPS.wasm"; then echo "compiler-build: $folder is there already: nothing placed"; exit 0; fi
building=$folder.$$
mkdir -p "$building" && tar -xJf "$archive" -C "$building" --exclude "$KEY_FILE" || { rm -rf "$building"; fail "$archive did not unpack"; }
placed "$building" "$folder" "wax$BUILT_STEPS.wasm" || fail "the compiler was not placed"
echo "compiler-build: placed $archive into $folder"
