#!/usr/bin/env bash
# scripts/cloud-toolchain.sh: wax's toolchain on a Linux x86_64 box (a Claude cloud run, notes/cloud-toolchain.md): the
# prebuilt archive of warp (with `wax` beside it), wasmtime, wabt, llvm-dwarfdump, lean, WasmPi, node 26 (`node26`) and Pillow (.github/workflows/
# cloud-toolchain.yml) under /opt, python3 told where Pillow is, `cc` as clang (wax's C needs -std=gnu23, which Ubuntu's
# gcc lacks), PATH set for login shells, then the seed wax-seed.lock of the checkout names, beside the native wax, where
# the tests find it (scripts/refresh-seed.sh), and the samples' assets (scripts/sample-assets.sh). Each part is installed once: a second run checks them in a second.
# usage: scripts/cloud-toolchain.sh [<checkout>]   (no checkout: the toolchain only, the seed on a later run)
#        scripts/cloud-toolchain.sh --fetch <address> <file> [<seconds before the second try>]   (one download)
# then, in a shell started before it: . /etc/profile.d/wax-toolchain.sh
set -euo pipefail
REPOSITORY=pannous/wax
# the archive this script installs, by its version: the workflow builds the one named here when the release lacks it and
# never replaces one, so a pin changed there takes the next version here
ARCHIVE=wax-cloud-toolchain-5-linux-x86_64.tar.gz
ARCHIVE_URL=https://github.com/$REPOSITORY/releases/download/cloud-toolchain/$ARCHIVE
ROOT=/opt/wax-toolchain
PROFILE=/etc/profile.d/wax-toolchain.sh
# the commands wax's runs take from the system, as <apt package>:<command>: clang required, from apt when missing;
# rsync for scripts/refresh-seed.sh and the tools' copies, binaryen for `wax build --wasm`, time for test_self's
# measures, ssh-keygen for wax verify's check of the certificates' signatures, which the archive carries, lldb
# for test_debug and Python's C library for `use python`; apt is asked only for one still missing (a box whose apt
# mirrors are out of its network gets a warning)
# test_self measures with the time command at its usual place, which a bare box lacks
TIME_COMMAND=/usr/bin/time
# Python's C library as Ubuntu names it, where the native wax finds it (lib/native/libraries.h)
PYTHON_C_LIBRARY=/usr/lib/x86_64-linux-gnu/libpython3.12.so.1.0
# uniscript's C library for `use uniscript`, built from its release where the native wax finds it
UNISCRIPT=uniscript-c-1.0.0
UNISCRIPT_URL=https://github.com/pannous/uniscript/releases/download/v1.0.0/$UNISCRIPT.tar.gz
UNISCRIPT_SHA256=516c9da07911ac5866cd7ccf37e8efc667d15e1d4450ffa3a4566e84f89f8ccf
UNISCRIPT_LIBRARY=/usr/local/lib/libuniscript.so
REQUIRED_PACKAGES=(clang:clang)
OPTIONAL_PACKAGES=(rsync:rsync binaryen:wasm-opt time:$TIME_COMMAND openssh-client:ssh-keygen lldb:lldb
	libpython3.12t64:$PYTHON_C_LIBRARY)
# the lines of apt's output that say why a package did not come, and how many of them a warning quotes
APT_ERROR_LINES='^(E|W|Err):'
APT_REASONS=3
# how often a download is tried, and the seconds before the second try, twice as many before each later one
FETCH_TRIES=4
FETCH_PAUSE=5
LOCK=wax-seed.lock
SEED_ASSETS=(wax.wasm wax-seed-beside.tar.gz)
# the folders on PATH, first first: bin/ holds cc, so clang wins over gcc
PATH_FOLDERS=("$ROOT/bin" "$ROOT/warp" "$ROOT/wasmtime" "$ROOT/wabt/bin" "$ROOT/llvm/bin" "$ROOT/binaryen/bin" "$ROOT/lean/bin")
# a command (Pillow: its folder) of each part of the archive: a box missing one (a snapshot of an older archive)
# installs the archive anew
ARCHIVE_COMMANDS=(warp/warp wasmtime/wasmtime wabt/bin/wasm2c llvm/bin/llvm-dwarfdump binaryen/bin/wasm-opt bin/rsync bin/time bin/ssh-keygen bin/node26 lean/bin/lean lean/lib/lean/Lean.olean lean/lib/lean/Lean.ir wasmpi/WasmPi/Execution/Modules.olean python/PIL)
# the archive's python library (Pillow, a wheel for Ubuntu 24.04's python3), named to python3 by a path file in its
# site folder
PYTHON_LIBRARY=$ROOT/python
PYTHON_PATH_FILE=wax-toolchain.pth

usage() { sed -n '2,9s/^# \{0,1\}//p' "$0"; }
fail() { echo "cloud-toolchain: $*" >&2; exit 1; }
# fetched_once <address> <file>: a release's asset by gh where it is signed in, which reads a private repository's too
fetched_once() {
	if [[ $1 =~ ^https://github\.com/([^/]+/[^/]+)/releases/download/([^/]+)/([^/]+)$ ]] && gh auth status >/dev/null 2>&1; then
		gh release download "${BASH_REMATCH[2]}" --repo "${BASH_REMATCH[1]}" --pattern "${BASH_REMATCH[3]}" --output "$2" --clobber
	else curl -fsSL "$1" -o "$2"; fi
}
# fetched <address> <file> [<pause>]: tried FETCH_TRIES times, each failed try said; a part of a file is never left
fetched() {
	local try pause=${3-$FETCH_PAUSE}
	for ((try = 1; try <= FETCH_TRIES; try++)); do
		if fetched_once "$1" "$2"; then return; fi
		echo "cloud-toolchain: try $try of $FETCH_TRIES to download $1 failed, $(($(cat "$2" 2>/dev/null | wc -c))) bytes received" >&2
		rm -f "$2"
		[ "$try" -eq "$FETCH_TRIES" ] || sleep "$pause"
		pause=$((pause * 2))
	done
	return 1
}

# missing <package:command>…: the packages whose command is not there (a path is checked as a file: `time` is a keyword)
missing() {
	local entry command
	for entry in "$@"; do
		command=${entry#*:}
		if [[ $command == /* ]]; then [ -e "$command" ]; else command -v "$command" >/dev/null; fi || echo "${entry%%:*}"
	done
}
# the apt packages missing, installed; a required one apt cannot give fails the run, an optional one is named, each
# with apt's own reason (a box whose network reaches no Ubuntu mirror: "Failed to fetch … 403")
packages_installed() {
	local wanted=($(missing "${REQUIRED_PACKAGES[@]}" "${OPTIONAL_PACKAGES[@]}")) said
	[ ${#wanted[@]} -eq 0 ] && return
	said=$( { apt-get update -q && DEBIAN_FRONTEND=noninteractive apt-get install -y -q "${wanted[@]}"; } 2>&1 | grep -E "$APT_ERROR_LINES" | head -"$APT_REASONS" | tr '\n' ' ') || true
	wanted=($(missing "${REQUIRED_PACKAGES[@]}"))
	[ ${#wanted[@]} -eq 0 ] || fail "apt-get could not install ${wanted[*]}: $said"
	wanted=($(missing "${OPTIONAL_PACKAGES[@]}"))
	[ ${#wanted[@]} -eq 0 ] || echo "cloud-toolchain: WARNING no ${wanted[*]}, so the tests needing it fail: apt-get could not install it: $said" >&2
}

# whether every part of the archive is installed, and PATH for it
toolchain_present() { local command; for command in "${ARCHIVE_COMMANDS[@]}"; do [ -e "$ROOT/$command" ] || return 1; done; [ -f "$PROFILE" ]; }

# the archive unpacked over the root, PATH for every login shell
toolchain_installed() {
	local archive=$ROOT.download.tar.gz
	fetched "$ARCHIVE_URL" "$archive"
	rm -rf "$ROOT" && tar -xzf "$archive" -C / || fail "the archive $ARCHIVE_URL did not unpack into $ROOT"
	rm -f "$archive"
	local IFS=:
	echo "export PATH=\"${PATH_FOLDERS[*]}:\$PATH\"" >"$PROFILE"
	# a Linux box may leave TMPDIR unset; the native wax's temporary paths start there (card linux-temporary-folder)
	echo 'export TMPDIR="${TMPDIR:-/tmp/}"' >>"$PROFILE"
}

# python3 reads the archive's Pillow; a box whose python3 is missing or another version than the wheel's gets a warning
python_library_named() {
	local site
	site=$(python3 -c 'import site; print(site.getsitepackages()[0])') && mkdir -p "$site" && echo "$PYTHON_LIBRARY" >"$site/$PYTHON_PATH_FILE" &&
		python3 -c 'import PIL.Image' || echo "cloud-toolchain: WARNING python3 reads no Pillow from $PYTHON_LIBRARY, so test_png fails" >&2
}

# uniscript's C library compiled from its release's source, plain C with its index taken in; a box without it gets a warning
uniscript_installed() {
	[ ! -e "$UNISCRIPT_LIBRARY" ] || return 0
	local source=$ROOT/$UNISCRIPT
	{ fetched "$UNISCRIPT_URL" "$source.tar.gz" && echo "$UNISCRIPT_SHA256  $source.tar.gz" | sha256sum -c --quiet - &&
		tar -xzf "$source.tar.gz" -C "$ROOT" &&
		cc -std=c11 -O2 -shared -fPIC -DUNISCRIPT_INDEX_PATH="\"$source/data/entities.idx\"" -I"$source/c" -I"$source/c/native/src" -o "$UNISCRIPT_LIBRARY" "$source"/c/native/src/*.c; } ||
		echo "cloud-toolchain: WARNING no $UNISCRIPT_LIBRARY, so test_uniscript fails" >&2
}

# the seed the checkout's lock names, its sha256 checked, in a fresh wax-seed/ beside the native wax
seed_installed() {
	local release sha256 folder=$ROOT/warp/wax-seed staged asset
	read -r release sha256 <"$1/$LOCK" || fail "no $LOCK in $1"
	echo "$sha256  $folder/wax.wasm" | sha256sum -c --quiet - >/dev/null 2>&1 && { echo "cloud-toolchain: seed $release in $folder"; return; }
	staged=$(mktemp -d "$ROOT/warp/wax-seed.XXXXXX")
	for asset in "${SEED_ASSETS[@]}"; do fetched "https://github.com/$REPOSITORY/releases/download/$release/$asset" "$staged/$asset"; done
	echo "$sha256  $staged/wax.wasm" | sha256sum -c --quiet - || fail "the seed of $release is not the one $LOCK names (sha256 $sha256)"
	# (a seed packed on macOS carries its extended attributes as headers GNU tar names and skips)
	tar -xzf "$staged/wax-seed-beside.tar.gz" -C "$staged" --warning=no-unknown-keyword && rm "$staged/wax-seed-beside.tar.gz" || fail "the seed's beside archive of $release did not unpack"
	# macOS's ._ files, which a seed packed before refresh-seed.sh set COPYFILE_DISABLE holds
	find "$staged" -name '._*' -delete
	rm -rf "$folder" && mv "$staged" "$folder"
	echo "cloud-toolchain: seed $release in $folder"
}

case ${1-} in
	-h | --help) usage; exit 0 ;;
	--fetch) [ $# -eq 3 ] || [ $# -eq 4 ] || { usage >&2; fail "--fetch takes an address, a file and at most a pause"; }; fetched "${@:2}"; exit ;;
	-*) usage >&2; fail "unknown option $1" ;;
esac
[ $# -le 1 ] || { usage >&2; fail "at most one argument: the wax checkout whose $LOCK names the seed"; }
[ "$(id -u)" -eq 0 ] || fail "run as root (sudo): it installs into $ROOT, $PROFILE and apt packages"
[ "$(uname -sm)" = "Linux x86_64" ] || fail "the archive is for Linux x86_64, not $(uname -sm)"
toolchain_present || toolchain_installed
. "$PROFILE"
[ -x "$TIME_COMMAND" ] || ln -s "$ROOT/bin/time" "$TIME_COMMAND"
packages_installed
python_library_named
ln -sf "$(command -v clang)" "$ROOT/bin/cc"
uniscript_installed
if [ $# -eq 1 ]; then
	checkout=$(cd "$1" && pwd) || fail "no checkout at $1"
	seed_installed "$checkout"
	# the builds of a tree's compiler run on wasmtime's command with the native wax's heap, until the tree's own native wax
	# is there; the archive's warp gives only the wasmtime library that one links
	(source "$checkout/scripts/lib/wax-host.sh" && wasmtime_wax_written "$ROOT/warp/wax")
	"$checkout/scripts/sample-assets.sh" fetch || echo "cloud-toolchain: WARNING no sample assets, so the samples needing them fail" >&2
fi
# under sudo, the toolchain belongs to the user it was installed for, who writes machine code beside the seed
[ -z "${SUDO_USER-}" ] || chown -R "$SUDO_USER" "$ROOT"
echo "cloud-toolchain: installed in $ROOT; login shells read $PROFILE, this one runs:"
cat "$PROFILE"
