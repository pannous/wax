#!/usr/bin/env bash
# The wasm2c `wax build` writes C with: wabt with garbage collection, pinned here, its version and checksums in this one
# place. build.sh sources this file and asks wabt_folder. A release of wax carries it beside its native wax, and with it
# the tools of Binaryen that link and trim a program's module (linking.wax BINARYEN_PART):
#   wax/extensions/native/wabt.sh --bundle <system> <folder of the native wax>
# puts both there for that system (WABT_PACKAGES); packaging/release.sh calls it so for the system it packs.
WABT_REPOSITORY=https://github.com/pannous/wabt
# the release, built by its repository's workflow wasm2c-release.yml from this commit; a folder holding it has its name
WABT_RELEASE=wasm2c-gc-5
WABT_COMMIT=552c226aefb1caf4d761353e17bc89d9f3a5f4d0
# each system's package and its SHA-256
WABT_PACKAGES="
macos-universal b834f62fc308edc807ae7375852425704255f393b7a3c8ad269ed5dcda41a0a7
linux-x86_64 85db7528e2de43405c7c8c899583b0aa6f9d4e21304f21bd428b32ee0bfab7a9
linux-aarch64 b108856eb46b666742f1287fe64597c97ecf7db8d74b93d34b208790d58d73c9
"
# Binaryen's release a release of wax carries: other versions know other options (linking.wax BINARYEN_FEATURES)
BINARYEN_REPOSITORY=WebAssembly/binaryen
BINARYEN_RELEASE=version_133
BINARYEN_TOOLS=(wasm-merge wasm-metadce wasm-opt)
BINARYEN_FOLDER=binaryen
# each package and its SHA-256, by the machine of a system: a universal one needs the tools of the machine it runs on
BINARYEN_PACKAGES="
macos-arm64 arm64-macos ad66da82ac13f163e424b1643f16c6dfcccc98b5966296b43e52d3cab04f84a8
macos-x86_64 x86_64-macos 13a9b90be775c6389ce3d1f879cb8627bea56708ba8c122983941d53a8199b95
linux-x86_64 x86_64-linux 2dc9c7813f5375db93d96ead4b78222fcc3e2677bbb832297af4797782a37489
linux-aarch64 aarch64-linux 89c07ea56faf38d0fbecf36ca8ec0721756716185f265b568e133d427f299bf8
"
# where one fetched or built is kept: wax's folder in the user's cache folder, by the system (main.c wax_cache_folder)
case $(uname -s) in
	Darwin) KEPT_FOLDER=$HOME/Library/Caches/wax ;;
	*) KEPT_FOLDER=${XDG_CACHE_HOME:-$HOME/.cache}/wax ;;
esac
WABT_BUILD_JOBS=4

# the package of the system this runs on, nothing where the release has none
wabt_system() {
	case $(uname -s)-$(uname -m) in
		Darwin-*) echo macos-universal ;;
		Linux-x86_64) echo linux-x86_64 ;;
		Linux-aarch64 | Linux-arm64) echo linux-aarch64 ;;
	esac
}
# sha256_of: standard input's SHA-256, by the command the system has (macOS and Perl's shasum, else coreutils')
sha256_of() { if command -v shasum >/dev/null; then shasum -a 256; else sha256sum; fi | cut -d' ' -f1; }
# package_fetched <url> <SHA-256> <folder>: the package downloaded, its checksum checked, unpacked as the folder
package_fetched() {
	curl -fsSL --retry 3 "$1" -o "$3.tar.gz" || { echo "wax build: the download of $1 failed" >&2; return 1; }
	if [ "$(sha256_of <"$3.tar.gz")" != "$2" ]; then
		rm -f "$3.tar.gz"
		echo "wax build: refused: the ${1##*/} downloaded is not the one wax names (sha256 $2)" >&2
		return 1
	fi
	mkdir -p "$3" && tar -xzf "$3.tar.gz" -C "$3" --strip-components 1 && rm -f "$3.tar.gz"
}
# binaryen_bundled <system> <folder of the native wax>: Binaryen's tools, the library they load and its licence there
binaryen_bundled() {
	local machine=$1 package pinned unpacked=$2/$BINARYEN_FOLDER.unpacked bundled=$2/$BINARYEN_FOLDER tool
	[ "$1" != macos-universal ] || machine=macos-$(uname -m)
	read -r package pinned < <(awk -v machine="$machine" '$1 == machine { print $2, $3 }' <<<"$BINARYEN_PACKAGES") || { echo "wax build: no Binaryen package is named for $machine" >&2; return 1; }
	package_fetched "https://github.com/$BINARYEN_REPOSITORY/releases/download/$BINARYEN_RELEASE/binaryen-$BINARYEN_RELEASE-$package.tar.gz" "$pinned" "$unpacked" || return 1
	mkdir -p "$bundled/bin" "$bundled/lib"
	for tool in "${BINARYEN_TOOLS[@]}"; do mv "$unpacked/bin/$tool" "$bundled/bin/" || return 1; done
	find "$unpacked/lib" -name '*.dylib' -exec mv {} "$bundled/lib/" \;
	rm -rf "$unpacked"
	curl -fsSL --retry 3 "https://raw.githubusercontent.com/$BINARYEN_REPOSITORY/$BINARYEN_RELEASE/LICENSE" -o "$bundled/LICENSE"
}
# wabt_fetched <system> <folder>: the release's package of that system, its checksum checked, unpacked as the folder
wabt_fetched() {
	local pinned
	pinned=$(awk -v system_name="$1" '$1 == system_name { print $2 }' <<<"$WABT_PACKAGES")
	[ -n "$pinned" ] || { echo "wax build: $WABT_RELEASE has no package for $1" >&2; return 1; }
	package_fetched "$WABT_REPOSITORY/releases/download/$WABT_RELEASE/wasm2c-$1.tar.gz" "$pinned" "$2"
}
# wabt_built <folder>: the same built from the pinned commit's source, for a system the release has no package for
wabt_built() {
	local making=$1.source
	command -v cmake >/dev/null || { echo "wax build: its wasm2c must be built from source here, which needs cmake and a C++ compiler" >&2; return 1; }
	echo "wax build: NO READY-MADE wasm2c for $(uname -s) $(uname -m): building it once from $WABT_REPOSITORY, some minutes" >&2
	mkdir -p "$making" && {
		git init -q "$making" && git -C "$making" fetch -q --depth 1 "$WABT_REPOSITORY" "$WABT_COMMIT" \
			&& git -C "$making" checkout -q FETCH_HEAD && git -C "$making" submodule update -q --init --depth 1 third_party/picosha2 \
			&& cmake -S "$making" -B "$making/build" -DCMAKE_BUILD_TYPE=Release -DBUILD_TESTS=OFF -DBUILD_LIBWASM=OFF -DUSE_INTERNAL_SHA256=ON -DCMAKE_INSTALL_PREFIX="$1" \
			&& cmake --build "$making/build" --parallel "$WABT_BUILD_JOBS" && cmake --install "$making/build"
	} >"$1.log" 2>&1 || { echo "wax build: wasm2c did not build ($1.log):" >&2; tail -5 "$1.log" >&2; return 1; }
	rm -rf "$making" "$1.log"
}
# wabt_folder <folder of the native wax>: the folder of the wabt pinned: beside the native wax, else kept, else fetched
# or built now, whole or not at all
wabt_folder() {
	local system kept=$KEPT_FOLDER/$WABT_RELEASE making
	for found in "$1/$WABT_RELEASE" "$kept"; do [ ! -x "$found/bin/wasm2c" ] || { echo "$found"; return; }; done
	mkdir -p "$KEPT_FOLDER"
	making=$kept.$$
	system=$(wabt_system)
	if [ -n "$system" ]; then wabt_fetched "$system" "$making"; else wabt_built "$making"; fi || return 1
	if [ -d "$kept" ]; then rm -rf "$making"; else mv "$making" "$kept"; fi
	echo "$kept"
}
if [ "${BASH_SOURCE[0]}" = "$0" ]; then
	set -euo pipefail
	[ $# = 3 ] && [ "$1" = --bundle ] && [ -d "$3" ] || { echo "usage: $0 --bundle <system> <folder of the native wax>, a system one of:$(awk 'NF { printf " %s", $1 }' <<<"$WABT_PACKAGES")" >&2; exit 2; }
	wabt_fetched "$2" "$3/$WABT_RELEASE"
	binaryen_bundled "$2" "$3"
fi
