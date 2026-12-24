#!/usr/bin/env bash
# Every headless sample program compiles (card samples-compile): the .wax files of samples/ outside the
# folders that paint, play or serve, compiled by the tree's compiler; the ones that fail are named with their first error.
# bash test/wax/test_samples.sh [--samples <folder>]   the folder defaults to the checkout's samples/
source "$(dirname "$0")/compile.sh"
# the folders whose programs need a window, a speaker, a device or a server, and todo/, the samples that do not work
NOT_HEADLESS="gpu graphics sound events servers native todo"
samples="$tree/samples"
[ "${1:-}" = --samples ] && samples=$2
[ -d "$samples" ] || { echo "✗ no samples folder at $samples: pass --samples <folder>"; exit 1; }
skipped=$(printf '%s|' $NOT_HEADLESS)
# the packages the samples name, from the registry, as a run of them fetches them (wax/extensions/packages)
tools_built >/dev/null || exit 1
check "the samples' packages are fetched" "$($wax "$(dirname "$compiler")/fetch.wasm" program "$samples/modules/use_package.wax" 2>&1 | grep -v '^fetched\|^to keep')" ""
failed=""
for program in $(cd "$samples" && find . -name '*.wax' | grep -v -E "^\./(${skipped%|})/|/packages/" | sort); do
	said=$($wax "$compiler" "$samples/$program" "$stage/sample.wasm" 2>&1 >/dev/null) || failed+="$(echo "$said" | grep -v '^hint' | head -1 | sed "s|$samples/\./||")"$'\n'
done
check "every headless sample compiles" "$failed" ""

# What a sample prints is the text kept for it: expected/<folder>/<name>.txt of the samples, or golf's beside its programs,
# the short one's too. A sample runs from its source in its own folder, muted and with no window, given a line of its
# .args file each; one without a kept text (times, random numbers, a server) is not compared.
SECONDS_TO_RUN=60
# printed <sample>: what it prints on its standard output
printed() {
	local name given=() line
	name=$(basename "$1" .wax)
	cd "$samples/$(dirname "$1")" || return
	[ -f "${name%.short}.args" ] && while IFS= read -r line || [ -n "$line" ]; do given+=("$line"); done <"${name%.short}.args"
	timeout "$SECONDS_TO_RUN" $wax --no-window --mute "$name.wax" ${given[@]+"${given[@]}"} </dev/null 2>/dev/null
}
unlike=""
while read -r kept; do
	program=${kept#expected/}
	for sample in "${program%.txt}.wax" "${program%.txt}.short.wax"; do
		[ -f "$samples/$sample" ] || continue
		said=$(printed "$sample")
		[ "$said" = "$(cat "$samples/$kept")" ] || unlike+="$sample: $(diff <(echo "$said") "$samples/$kept" | sed -n 2,3p | cut -c1-120 | tr '\n' ' ')"$'\n'
	done
done < <(cd "$samples" && find golf expected -name '*.txt' 2>/dev/null | sort)
check "every sample with a kept text prints it" "$unlike" ""
exit $((failures > 0))
