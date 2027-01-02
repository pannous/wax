#!/usr/bin/env bash
# scripts/second-kernel.sh <seed folder>: the second kernel `wax proof` asks, in second/ of that folder: the kernel, this
# system's host and their licences, from the release RELEASE names (.github/workflows/second-kernel.yml), each file taken
# only if its SHA-256 is the one wax/extensions/native/second_kernel.wax names. What is not there is said, and `wax proof`
# then takes no law for proven. The files are kept once for every build in the user's cache folder
set -uo pipefail
ROOT=$(cd "$(dirname "$0")/.." && pwd -P)
PINS=$ROOT/wax/extensions/native/second_kernel.wax
REPOSITORY=pannous/wax
KEPT=$HOME/.cache/wax/second-kernel
LICENCES=(LICENSE LICENSE-APACHE NOTICE)
[ $# = 1 ] && [ -d "$1" ] || { sed -n '2,5s/^# \{0,1\}//p' "$0" >&2; exit 2; }
folder=$1/second
# the release holds what was made of wean at the commit named beside the hashes
release=second-kernel-$(sed -n 's/.*wean, commit \([0-9a-f]*\),.*/\1/p' "$PINS")
machine=$(uname -m | sed 's/^arm64$/aarch64/')
case $(uname -s) in Darwin) target=$machine-apple-darwin ;; Linux) target=$machine-unknown-linux-gnu ;; *) target=$machine-$(uname -s) ;; esac
hashed() { if command -v shasum >/dev/null; then shasum -a 256 "$1"; else sha256sum "$1"; fi 2>/dev/null | cut -d' ' -f1; }
said() { echo "second-kernel: $*: wax proof takes no law for proven here" >&2; }
# placed_file <name> <hash, or nothing for a licence>
placed_file() {
	local kept=$KEPT/$release/$1 part
	if [ -f "$folder/$1" ] && [ "${2:-$(hashed "$folder/$1")}" = "$(hashed "$folder/$1")" ]; then return; fi
	if [ ! -f "$kept" ]; then
		part=$kept.$$
		mkdir -p "${kept%/*}" && bash "$ROOT/scripts/cloud-toolchain.sh" --fetch "https://github.com/$REPOSITORY/releases/download/$release/$1" "$part" || { said "$1 of $release was not downloaded"; return 1; }
		if [ -n "$2" ] && [ "$(hashed "$part")" != "$2" ]; then said "$1 of $release is not the file wax names"; rm -f "$part"; return 1; fi
		chmod +x "$part" && mv -f "$part" "$kept"
	fi
	mkdir -p "$folder" && cp -p "$kept" "$folder/$1.$$" && mv -f "$folder/$1.$$" "$folder/$1"
}
mkdir -p "$folder"
host=$(sed -n "s/.*\"$target\": \"\([0-9a-f]*\)\".*/\1/p" "$PINS")
[ -n "$host" ] || { said "there is no host for $target"; exit 0; }
placed_file kernel.wasm "$(sed -n 's/^SECOND_KERNEL_HASH := "\([0-9a-f]*\)"/\1/p' "$PINS")" && placed_file "host-$target" "$host" &&
	for licence in "${LICENCES[@]}"; do placed_file "$licence" ""; done
exit 0
