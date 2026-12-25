#!/usr/bin/env bash
# The wasm2c `wax build` writes C with: wabt with garbage collection, pinned here, its version and checksums in this one
# place. build.sh sources this file and asks wabt_folder. A release of wax carries it beside its native wax:
#   wax/extensions/native/wabt.sh --bundle <system> <folder of the native wax>
# puts it there for that system (WABT_PACKAGES); the release script calls it so for each system it packs.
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
# wabt_fetched <system> <folder>: the release's package of that system, its checksum checked, unpacked as the folder
wabt_fetched() {
	local package=wasm2c-$1 pinned
	pinned=$(awk -v system_name="$1" '$1 == system_name { print $2 }' <<<"$WABT_PACKAGES")
	[ -n "$pinned" ] || { echo "wax build: $WABT_RELEASE has no package for $1" >&2; return 1; }
	curl -fsSL --retry 3 "$WABT_REPOSITORY/releases/download/$WABT_RELEASE/$package.tar.gz" -o "$2.tar.gz" || { echo "wax build: the download of $package.tar.gz from $WABT_REPOSITORY failed" >&2; return 1; }
	if [ "$(shasum -a 256 "$2.tar.gz" | cut -d' ' -f1)" != "$pinned" ]; then
		rm -f "$2.tar.gz"
		echo "wax build: refused: the $package.tar.gz downloaded is not the one wax names (sha256 $pinned)" >&2
		return 1
	fi
	mkdir -p "$2" && tar -xzf "$2.tar.gz" -C "$2" --strip-components 1 && rm -f "$2.tar.gz"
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
fi
