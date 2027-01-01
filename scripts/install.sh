#!/usr/bin/env bash
# scripts/install.sh: the native wax on PATH in step with main. Every push to main starts it, through
# the pre-push hook once the main checkout is fast-forwarded. In a tree of its own at main's tip: the tree's compiler and
# its native wax, taken from the build store where the pusher's tests left them for the same inputs (test/wax/compile.sh;
# built once on a miss), built into one standalone native wax (wax/extensions/native/build.sh --standalone), so the
# wax-seed/ beside the installed wax stays the seed the tests start from; checked (wax_staged_checked: 1+1, a program
# using files, test_hello), moved over the installed wax, the one before kept: a rollback is
#   mv -f wax.previous wax
# and warmed by a hello through it. The standalone carries the certificates scripts/certify.sh --install signed into the
# installed seed beside it, so a run of it reads them as the seed it unpacks, and the wasmtime library installed beside
# it. A tip whose compiler inputs, certificates and library are the ones installed (a notes-only push) installs nothing.
# One run at a time (a lock): a second returns at once, and the running one loops while main moved past what it
# handled, installing the newest tip. A red becomes an urgent card naming the commits since the last good install.
# usage: scripts/install.sh [<commit>]   (<commit>: that one installed once, in place of main's tip; log:
# data/logs/install/install.log of the main checkout)
set -uo pipefail
INSTALLED=$(command -v wax) || { echo "install: no native wax on PATH to replace" >&2; exit 2; }
PREVIOUS=$INSTALLED.previous
# the seed folder beside it, where scripts/certify.sh --install signs the certificates the installed wax carries
INSTALLED_SEED=$(dirname "$INSTALLED")/wax-seed
# warp's wasmtime library beside it (warp's scripts/wasmtime-c-api.sh), which the installed wax carries too
WASMTIME=$(dirname "$INSTALLED")/lib/libwarp_wasmtime.a
# a folder beside the installed wax, so the move is a rename on its volume: the new wax with links to the seed folder and
# the runtime library beside the installed one, as test_hello finds them beside the wax on PATH
STAGING=$(dirname "$INSTALLED")/wax-staged
MAIN_CHECKOUT=$(git -C "$(dirname "$0")" worktree list --porcelain | sed -n "1s/^worktree //p")
STATE=$MAIN_CHECKOUT/data/install
TREE=$STATE/tree
LOGS=$MAIN_CHECKOUT/data/logs/install
LOG=$LOGS/install.log
# what the installed wax is made of: a tip changing none of these installs nothing
INPUTS=(wax lib wax-seed.lock test/wax/compile.sh scripts/lib/wax-beside.sh scripts/install.sh)
DRIVER=wax/extensions/native/driver.wax
BUILD=wax/extensions/native/build.sh
CARD_COMMITS=15
# git acts on the trees named by -C, never on a hook's repository (the pusher's GIT_DIR)
unset $(git rev-parse --local-env-vars)
export PATH=$(dirname "$INSTALLED"):/opt/homebrew/bin:$PATH
script=$(cd "$(dirname "$0")" && pwd -P)/$(basename "$0")
source "$(dirname "$script")/lib/wax-beside.sh"
STAMP=$(dirname "$script")/lib/stamp.sh
source "$STAMP"
say() { echo "install: $(date '+%F %T') $*"; }
# carried_digest <seed folder>: what the standalone carries beside the compiler, its certificates, the library and the
# stamp's form, hashed
carried_digest() { { wax_certified_digest "$1" && cat "$WASMTIME" "$STAMP"; } | shasum | cut -c1-"$WAX_KEY_DIGITS"; }

# --staged <scratch>, run in a job slot: the tree's standalone wax staged and checked; <scratch>/folder names the store
# folder it is of (the tree's native wax is built only where wasm2c is)
if [ "${1-}" = --staged ]; then
	scratch=$2
	command -v wasm2c >/dev/null || { echo "no wasm2c on PATH: no native wax is built" >&2; exit 1; }
	cd "$TREE" && source test/wax/compile.sh && wax=$(tools_built) || exit 1
	bin=$(dirname "$wax")
	folder=$(dirname "$bin")
	# the standalone carries the certificates certify.sh signed into the installed seed, by the seed folder it is built
	# of, and the library installed, so a re-sign or a new library builds it again
	wax_certified_copied "$INSTALLED_SEED" "$seed_folder" || exit 1
	standalone=$folder/standalone-$(carried_digest "$seed_folder")
	if ! build_output_ready "$standalone/wax" -x; then
		wax_linked "$(dirname "$INSTALLED")"
		# built of a copy stamped with the tree's commit: the store's own compiler stays as every tree shares it
		stamped_seed=$scratch/wax-seed
		mkdir -p "$standalone.$$" "$stamped_seed" && (cd "$seed_folder" && cp -R "${WAX_PARTS[@]}" $WAX_LIBRARY_LINKED "$stamped_seed/") &&
			stamped "$stamped_seed/wax.wasm" "$(git -C "$TREE" rev-parse HEAD)" || { echo "the compiler was not stamped" >&2; rm -rf "$standalone.$$"; exit 1; }
		wax_library_ready "$stamped_seed/wax.wasm" >&2
		"$TREE/$BUILD" --standalone --fast --wax "$wax" "$stamped_seed/wax.wasm" "$TREE/$DRIVER" "$standalone.$$/wax" "${WAX_LINKED[@]}" >"$standalone.$$/build.log" 2>&1 \
			|| { echo "the standalone wax did not build: $(tail -3 "$standalone.$$/build.log")" >&2; rm -rf "$standalone.$$"; exit 1; }
		placed "$standalone.$$" "$standalone" wax -x || exit 1
	fi
	mkdir -p "$STAGING" && ln -sfn ../wax-seed "$STAGING/wax-seed" && ln -sfn ../lib "$STAGING/lib" &&
		cp "$standalone/wax" "$STAGING/wax.$$" && mv -f "$STAGING/wax.$$" "$STAGING/wax" || exit 1
	failed=$(wax_staged_checked "$STAGING/wax" "$TREE" "$scratch") || { echo "the staged wax $failed" >&2; exit 1; }
	echo "$folder" >"$scratch/folder"
	exit 0
fi

case ${1-} in -h | --help) sed -n '2,/^set /p' "$script" | sed '$d; s/^# \{0,1\}//'; exit 0 ;; -*) echo "usage: scripts/install.sh [<commit>]" >&2; exit 2 ;; esac
mkdir -p "$STATE" "$LOGS"
[ -t 1 ] && exec > >(tee -a "$LOG") 2>&1 || exec >>"$LOG" 2>&1
lock=$STATE/lock
if ! mkdir "$lock" 2>/dev/null; then
	holder=$(cat "$lock/pid" 2>/dev/null)
	kill -0 "$holder" 2>/dev/null && { say "run $holder installs main's newest tip; this one returns"; exit 0; }
	say "the lock of run $holder, which died, taken over"
fi
echo $$ >"$lock/pid"
trap 'rm -rf "$lock"' EXIT

installed() { cat "$STATE/installed" 2>/dev/null; }
handled() { cat "$STATE/handled" 2>/dev/null; }
# red <tip> <what>: said, and an urgent card naming the commits since the last good install
red() {
	local since commits
	since=$(installed)
	commits=$(git -C "$MAIN_CHECKOUT" log --format='%h %s' -n "$CARD_COMMITS" ${since:+$since..}"$1")
	say "RED at ${1:0:10}: $2"
	todo add --urgent --no-topic "install: main ${1:0:10} was not installed: $2" \
		-b "$(printf 'scripts/install.sh, log %s. The installed wax stays %s. Commits since:\n%s' "$LOG" "${since:0:10}" "$commits")"
}
# install <tip>: the tip's wax installed, unless its inputs are those installed
install() {
	local tip=$1 since start scratch folder carried
	since=$(installed)
	carried=$(carried_digest "$INSTALLED_SEED")
	if [ -n "$since" ] && [ "$carried" = "$(cat "$STATE/carried" 2>/dev/null)" ] && git -C "$MAIN_CHECKOUT" diff --quiet "$since" "$tip" -- "${INPUTS[@]}"; then
		say "already at ${tip:0:10}: its compiler inputs, certificates and library are those of ${since:0:10}, installed"
		return
	fi
	{ [ -d "$TREE" ] || cowtree add --detach "$TREE" "$tip" >/dev/null; } && git -C "$TREE" checkout -q -f --detach "$tip" || { red "$tip" "its tree $TREE was not checked out"; return; }
	scratch=$(mktemp -d "$TREE/data/install.XXXXXX" 2>/dev/null || { mkdir -p "$TREE/data" && mktemp -d "$TREE/data/install.XXXXXX"; })
	start=$SECONDS
	say "${tip:0:10}: staging (the store's build, else one) in a job slot"
	"$(dirname "$script")/job-slot.sh" "$script" --staged "$scratch" >"$scratch/staged.log" 2>&1 ||
		{ red "$tip" "$(tail -3 "$scratch/staged.log" | tr '\n' ' ')"; rm -rf "$scratch"; return; }
	folder=$(cat "$scratch/folder")
	say "${tip:0:10}: built and checked in $((SECONDS - start)) s, of $folder"
	[ -e "$INSTALLED" ] && ln -f "$INSTALLED" "$PREVIOUS"
	mv -f "$STAGING/wax" "$INSTALLED" || { red "$tip" "the move over $INSTALLED failed"; rm -rf "$scratch"; return; }
	echo "$tip" >"$STATE/installed"
	echo "$carried" >"$STATE/carried"
	start=$SECONDS
	echo 'print "Hello"' >"$scratch/hello.wax"
	[ "$(cd "$scratch" && "$INSTALLED" hello.wax 2>&1)" = Hello ] && say "${tip:0:10}: installed $INSTALLED (rollback: mv -f $PREVIOUS $INSTALLED), warm: hello in $((SECONDS - start)) s" ||
		red "$tip" "the installed wax runs no hello"
	rm -rf "$scratch"
}

if [ -n "${1-}" ]; then
	tip=$(git -C "$MAIN_CHECKOUT" rev-parse --verify "$1^{commit}") || exit 2
	install "$tip"
	exit
fi
while :; do
	git -C "$MAIN_CHECKOUT" fetch -q --no-write-fetch-head origin main || { say "origin's main was not fetched"; exit 1; }
	tip=$(git -C "$MAIN_CHECKOUT" rev-parse refs/remotes/origin/main)
	[ "$tip" = "$(handled)" ] && { say "already at ${tip:0:10}: handled"; break; }
	install "$tip"
	echo "$tip" >"$STATE/handled"
done
