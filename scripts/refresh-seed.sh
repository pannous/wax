#!/bin/bash
# Refresh wax's seed: wax-seed/wax.wasm beside the native wax, the compiler wax's tests and census start from
# (test/wax/compile.sh), with the types module and kernel it reads beside it. Stage A is the seed compiling
# wax/compiler.wax beside the seed's own types module, so a rule form the tree's types module is the first to write is
# known; B is A compiling it beside the tree's types module, C is B compiling it again. The last stage built is the new
# seed once it compiles and runs hello: no identical bytes asked, a fixpoint is only reported. A
# compiler source word new in the tree's types module reaches the source a seed later: such a change lands after a
# refresh. The native wax is rebuilt from the tree's driver by the new seed. The new seed is
# published as the pre-release wax-seed-<date>-<sha8> on pannous/wax, built from the tree's HEAD, and wax-seed.lock
# names it, committed in the tree.
# usage: scripts/refresh-seed.sh [--check] [<tree>, default this checkout]   (--check: run the stages, replace nothing)
# The modules run on the native wax on PATH (scripts/lib/wax-host.sh). A stage takes about half a minute.
set -u -o pipefail
STAGES="A B C"
REPOSITORY=pannous/wax
LOCK=wax-seed.lock
# how much more the new compiler may cost than the seed compiling wax's source, in percent, before the new seed is
# refused as slower; each is timed this many times in turns and counted by its best, so a busy machine, which slows a
# run by up to twice as much an hour later, slows both alike
SLOWER_PERCENT=200
TIMING_ROUNDS=2
check=
[ "${1-}" = --check ] && { check=1; shift; }
tree=$(cd "${1:-$(git rev-parse --show-toplevel)}" && pwd) || exit 2
installed=$(command -v wax) || { echo "refresh-seed: no native wax on PATH: install the wax and wax-seed/ of the release wax-seed.lock names" >&2; exit 2; }
source "$(dirname "$0")/lib/wax-beside.sh"
seed=$(wax_seed_found)
[ -f "$seed" ] || { echo "refresh-seed: no seed at $seed" >&2; exit 2; }
# the scratch folder by its real path: a module's WASI follows no link, and data/ is often one (test/wax/compile.sh)
mkdir -p "$tree/data" && scratch=$(cd -P "$(mktemp -d "$tree/data/refresh-seed.XXXXXX")" && pwd -P) || exit 2
trap 'rm -rf "$scratch"' EXIT
# every stage runs in the scratch folder on its own copy of the tree, the compiler's source included, as the tests build
# it (test/wax/compile.sh folder_built), on paths relative to it: the warm state written there names the files its
# compiler reads, each by one spelling
wax_beside_copied "$tree" "$scratch" && (cd "$tree/wax" && cp -R "${WAX_SOURCE[@]}" "$scratch/") && cd "$scratch" || exit 2
# the seed runs from the scratch folder, reading the tree's library there (scripts/lib/wax-beside.sh wax_seed_linked)
seed_run=$(wax_seed_linked "$seed" "$scratch") || exit 2

echo 'print "Hello"' >"$scratch/hello.wax"
# prepared <compiler>: what the compiler built from the tree holds, written beside the tree's source first
# (scripts/lib/wax-beside.sh wax_stage_prepared)
prepared() { wax_stage_prepared "$1" "$seed_run" . >"$scratch/stage.log" 2>&1 || { echo "refresh-seed: $(basename "$1" .wasm) wrote no library or warm state: $(tail -3 "$scratch/stage.log")" >&2; exit 1; }; }
# timed <compiler> <output> <seed>: the prepared compiler compiling wax's source, as a program where it is the seed,
# else as sources (none: every compiler reads it as sources); its cost in user + system CPU seconds in
# $cost, timed warm: a first hello lets the host compile a new module's machine code before the clock starts, else a
# new compiler pays for it
timed() {
	wax_ran "$1" "$scratch/hello.wax" "$scratch/warm.wasm" >/dev/null 2>&1
	cost=$( { TIMEFORMAT="%U %S"; time wax_stage_compiled "$1" "$3" . "$2" >"$scratch/stage.log" 2>&1; } 2>&1 | awk '{ printf "%.1f", $1 + $2 }')
	[ -f "$2" ] || { echo "refresh-seed: $(basename "$2" .wasm) FAILED: $(tail -3 "$scratch/stage.log")" >&2; exit 1; }
}
# stage <compiler> <output>: the compiler compiling wax's source, prepared and timed
stage() {
	local start=$SECONDS
	prepared "$1"
	timed "$1" "$2" "$seed_run"
	echo "refresh-seed: $(basename "$2" .wasm) $(wc -c <"$2" | tr -d ' ') B in $((SECONDS - start)) s, $cost s CPU, sha256 $(shasum -a 256 "$2" | cut -c1-16)"
}
# the lesser of two costs, the first when the second is empty
least() { awk -v a="$1" -v b="${2:-$1}" 'BEGIN { printf "%.1f", (a < b ? a : b) }'; }
runner=$seed_run
previous=$seed_run
for name in $STAGES; do
	stage "$previous" "$name.wasm"
	if [ "$previous" != "$seed_run" ] && cmp -s "$previous" "$name.wasm"; then echo "refresh-seed: $name is the same bytes as the stage before: a fixpoint"; fi
	runner=$previous
	previous=$name.wasm
done
chosen=$previous

# the seed and the compiler that built the last stage, timed in turns, each by its best round, both alike: the seed holds
# no library or warm state (it cannot write the tree's, whose forms only the new compiler knows), so neither compiler is
# given one, each reads wax's types module beside it, and only the compile is timed
round_timed() { prepared "$seed_run" && timed "$1" "$scratch/timed.wasm" "$1"; }
old_cost=
new_cost=
for round in $(seq "$TIMING_ROUNDS"); do
	round_timed "$seed_run"
	old_cost=$(least "$cost" "$old_cost")
	round_timed "$runner"
	new_cost=$(least "$cost" "$new_cost")
	echo "refresh-seed: timing round $round: the seed $old_cost s CPU at best, the new compiler $new_cost s"
done

hello=$(wax_ran "$chosen" "$scratch/hello.wax" "$scratch/hello.wasm" 2>&1 && wax_ran "$scratch/hello.wasm" 2>&1)
echo "$hello" | grep -q Hello || { echo "refresh-seed: $(basename "$chosen" .wasm) runs no hello ($(echo "$hello" | tail -1 | cut -c1-200)); the seed stays" >&2; exit 1; }
echo "refresh-seed: wax's source took $new_cost s CPU with the new compiler, $old_cost s with the seed it replaces"
awk -v new="$new_cost" -v old="$old_cost" -v most="$SLOWER_PERCENT" 'BEGIN { exit !(new * 100 <= old * most) }' || { echo "refresh-seed: the new compiler is over ${SLOWER_PERCENT}% of the seed's time; the seed stays" >&2; exit 1; }
# the build stamp appended to a compiler, the custom section wax.build of lines: the tree's commit, when it was built
# (`wax version` shows it, wax/extensions/native/commands.wax; as warp's stamp, core/native/warp.warp stamped)
stamped() {
	python3 - "$1" "$2" "$(date '+%Y-%m-%d %H:%M')" <<'PY'
import sys
path, commit, built = sys.argv[1:]
name = b"wax.build"
payload = bytes([len(name)]) + name + f"{commit}\n{built}".encode()
size, leb = len(payload), bytearray()
while True:
    byte, size = size & 127, size >> 7
    leb.append(byte | (128 if size else 0))
    if not size:
        break
open(path, "ab").write(b"\0" + bytes(leb) + payload)
PY
}
source_commit=$(git -C "$tree" rev-parse HEAD)
# the seed, what it reads beside it and the native wax built by it (wax/extensions/native/driver.wax), staged in the
# scratch folder as installed: <staged>/wax beside <staged>/wax-seed and the runtime library in <staged>/lib
folder=$(dirname "$seed")
native=$(dirname "$folder")
staged=$scratch/staged
# the tools are built from the tree and embed its library module and warm state (wax/prove/laws.wax), so the new seed
# writes both first
prepared "$chosen" || exit 1
for held in "$WAX_LIBRARY_MODULE" "$WAX_WARM"; do cp "$scratch/${held##*/}" "$tree/$held.$$" && mv -f "$tree/$held.$$" "$tree/$held" || exit 1; done
mkdir -p "$staged/lib" && cp -p "$native/lib/libwarp_wasmtime".* "$staged/lib/" && mkdir "$staged/wax-seed" &&
	cp "$chosen" "$staged/wax-seed/wax.wasm" && stamped "$staged/wax-seed/wax.wasm" "$source_commit" &&
	wax_beside_mirrored "$tree" "$staged/wax-seed" && wax_tools_built "$tree" "$staged/wax-seed/wax.wasm" || { echo "refresh-seed: the seed was not staged; the seed stays" >&2; exit 1; }
wax_linked "$native"
"$tree/wax/extensions/native/build.sh" --fast "$staged/wax-seed/wax.wasm" "$tree/wax/extensions/native/driver.wax" "$staged/wax" "${WAX_LINKED[@]}" || { echo "refresh-seed: the native wax was not built; the seed stays" >&2; exit 1; }
# the staged wax checked as it will be used (scripts/lib/wax-beside.sh wax_staged_checked); the seed's folder keeps the
# library's source, as a native program's build reads types/host.wax, which no warm state holds yet
failed=$(wax_staged_checked "$staged/wax" "$tree" "$scratch") || { echo "refresh-seed: the staged wax $failed; the seed stays" >&2; exit 1; }
# every library module compiled alone with it and the proof vocabulary verified by the staged wax, as with the seed it
# becomes (scripts/lib/wax-beside.sh): each red named, the seed refused only for a red of a module the proofs read
# that test/reds.txt does not know
library=$(wax_library_compiled "$chosen"; wax_library_verified "$staged/wax" "$tree") || { printf '%s\n' "$library" >&2; echo "refresh-seed: library verification failed to complete; the seed stays" >&2; exit 1; }
grep '^✗' <<<"$library" >&2
refused=$(wax_library_refused "$tree" <<<"$library") || { echo "refresh-seed: the proofs read library modules red beyond test/reds.txt:$refused the seed stays" >&2; exit 1; }
wax_library_shaped "$staged/wax" "$scratch"
if [ -n "$check" ]; then
	cmp -s "$chosen" "$seed" && echo "refresh-seed: the seed is that stage" || echo "refresh-seed: the seed differs from that stage (--check: kept)"
	exit 0
fi
# installed by one move each, the old seed's folder taken into the scratch folder, which goes with it
mv "$folder" "$scratch/replaced-seed" && mv "$staged/wax-seed" "$folder" && mv -f "$staged/wax" "$native/wax" && echo "refresh-seed: installed $seed and $native/wax" || { echo "refresh-seed: the install broke off; the old seed's folder is $scratch/replaced-seed" >&2; trap - EXIT; exit 1; }
# the types module's certificates, made by the new seed and signed into its folder, go with it; where none can be made, the
# seed goes without them and every wax verify searches its proofs
"$tree/scripts/certify.sh" --install || echo "refresh-seed: the types module was not certified; the seed is published without certificates" >&2
beside=$scratch/wax-seed-beside.tar.gz
COPYFILE_DISABLE=1 tar -czf "$beside" -C "$folder" $(cd "$folder" && ls | grep -v -e '\.cwasm$' -e '^wax\.wasm$') || { echo "refresh-seed: what the seed reads beside itself was not packed" >&2; exit 1; }
release=wax-seed-$(date +%Y-%m-%d)-$(shasum -a 256 "$seed" | cut -c1-8)
gh release create "$release" "$seed" "$beside" --repo "$REPOSITORY" --prerelease --title "$release" --target "$source_commit" \
	--notes "wax's seed compiler: wax/compiler.wax of ${source_commit:0:10}, compiled by the stages A B C." ||
	{ echo "refresh-seed: $release was not published (its source ${source_commit:0:10} must be on GitHub first: push it); wax-seed.lock is unchanged" >&2; exit 1; }
echo "refresh-seed: published $release"
echo "$release $(shasum -a 256 "$seed" | cut -d' ' -f1)" >"$tree/$LOCK"
git -C "$tree" add "$LOCK" && git -C "$tree" commit -q -m "chore: $LOCK names $release, built from ${source_commit:0:10}" -- "$LOCK" &&
	echo "refresh-seed: $LOCK committed in $tree: push it with the tree"
