#!/usr/bin/env bash
# packaging/release.sh <folder>: a release's archive for the system this runs on, wax-v<version>-<target>.tar.xz, written
# into the folder; its path is printed. It holds one folder's content, which runs wherever it is unpacked:
#   wax                    the native wax (test/wax/compile.sh native_wax_built, as the tests build and check it)
#   wax-seed/              its compiler, library and tools, their machine code beside them
#   lib/                   wasmtime's library, and wgpu's for the programs that use the GPU
#   wasm2c-gc-…/ binaryen/ what `wax build` runs (wax/extensions/native/wabt.sh --bundle)
# Needs what a build of the native wax needs: a wax on the PATH with its seed and lib/ beside it, wasm2c and a C compiler.
# .github/workflows/release.yml runs it on each system
set -uo pipefail
VERSION_LINE='^WAX_VERSION := "\([^"]*\)".*'
# a program's own machine code beside the compiler (wax/extensions/native/programs.wax PROGRAM_CACHE), no part of wax
PROGRAM_CODE='program-*.cwasm'
# the modules run with a time cap too, whose machine code then asks the clock (run.wax interruption): the console's lines
CAPPED_MODULES=(wax.wasm 'types-*.wasm')
usage() { sed -n '2,10s/^# \{0,1\}//p' "$0"; }
fail() { echo "release: $*" >&2; exit 1; }
[ $# = 1 ] && [ -d "$1" ] || { usage >&2; exit 2; }
target=$(cd "$1" && pwd -P)
root=$(cd "$(dirname "$0")/.." && pwd -P)
source "$root/wax/extensions/native/wabt.sh"
source "$root/scripts/lib/stamp.sh"
system=$(wabt_system)
[ -n "$system" ] || fail "no release is made for $(uname -sm)"
case $(uname -s) in Darwin) kernel=apple-darwin ;; *) kernel=unknown-linux-gnu ;; esac
version=$(sed -n "s/$VERSION_LINE/\1/p" "$root/wax/extensions/native/commands.wax")
[ -n "$version" ] || fail "commands.wax names no WAX_VERSION"
archive=$target/wax-v$version-$(uname -m | sed 's/^arm64$/aarch64/')-$kernel.tar.xz
# the licences of the libraries lie beside them where they were built
licences=$(dirname "$(readlink -f "$(command -v wax)")")/lib

cd "$root" && source test/wax/compile.sh && wax=$(tools_built) || fail "the native wax was not built"
built=$(dirname "$wax")
packed=$target/wax-v$version
[ ! -e "$packed" ] || fail "$packed is there already"
mkdir -p "$packed/lib" && cp "$built/wax" LICENSE "$packed/" && cp -R "$built/wax-seed" "$packed/" || fail "the native wax was not copied"
# stamped before any machine code is made of it, which is named by its bytes
stamped "$packed/wax-seed/wax.wasm" "$(git -C "$root" rev-parse HEAD)" || fail "the compiler was not stamped"
find "$built/lib" "$licences" -maxdepth 1 \( -name '*.so' -o -name '*.dylib' -o -name 'LICENSE*' \) -exec cp -L {} "$packed/lib/" \;
# this machine's own machine code, the builds' locks and what wasmtime started (scripts/lib/wax-host.sh) stay here
find "$packed/wax-seed" \( -name '*.cwasm' -o -name '.tools.lock*' -o -name '*.started.wasm' \) -delete
wax/extensions/native/wabt.sh --bundle "$system" "$packed" || fail "wax build's tools were not bundled"
# Binaryen's package brings no licence
cp packaging/licences/binaryen "$packed/binaryen/LICENSE" || fail "Binaryen's licence was not copied"

# the machine code of each of wax's modules, for every processor of the system: no run of an installed wax, whose
# folder may be one it cannot write, compiles its compiler
code_made() {
	local said
	said=$("$packed/wax" --portable "$@" </dev/null 2>&1)
	[ -n "$(find "$packed/wax-seed" -name "$(basename "${!#}" .wasm)-*.cwasm")" ] || fail "no machine code was made of ${!#}: ${said:0:1000}"
}
for module in "$packed/wax-seed"/*.wasm; do code_made "$module"; done
for pattern in "${CAPPED_MODULES[@]}"; do for module in "$packed/wax-seed"/$pattern; do code_made --backtrace "$module"; done; done
# what wax verify keeps of the types module it read (wax/prove/verify_warm.wax), whatever law it is given
echo 'law 1 + 1 == 2' >"$target/law.wax" && "$packed/wax" verify "$target/law.wax" >/dev/null; rm -f "$target/law.wax"
[ -s "$packed/wax-seed/verify.warm" ] || fail "wax verify kept no state"
# each library module compiled once (scripts/lib/wax-beside.sh)
PATH="$packed:$PATH" wax_library_ready "$packed/wax-seed/wax.wasm" >&2 || fail "a library module was not made ready"
while read -r module; do code_made "$module"; done < <(find "$packed/wax-seed/$WAX_LIBRARY" -name '*.wasm')
touch "$target/made"
"$root/packaging/check.sh" "$packed/wax" || fail "the packed wax fails its check"
find "$packed/wax-seed" -name "$PROGRAM_CODE" -delete
written=$(find "$packed" -type f -newer "$target/made")
[ -z "$written" ] || fail "a first use wrote a part of wax, which the archive must hold: $written"
rm "$target/made"
(cd "$packed" && COPYFILE_DISABLE=1 tar -cf - -- *) | xz -T0 >"$archive" || fail "$archive was not written"
du -sh "$packed" "$archive" >&2
rm -rf "$packed"
echo "$archive"
