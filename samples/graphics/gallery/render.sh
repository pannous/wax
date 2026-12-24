#!/usr/bin/env bash
# render.sh [program.wax…]: each gallery program (all without arguments) run headless in a job slot, its painting
# saved beside it as <program>.png
set -euo pipefail
WAX_TREE=${WAX_TREE:-$HOME/dev/angles/wax}
cd "$(dirname "$0")"
render() {
	local program=$1 output
	output=$("$WAX_TREE/scripts/job-slot.sh" wax --no-window --mute "$program" 2>&1) || { echo "$program failed:" >&2; echo "$output" >&2; return 1; }
	cp "$(sed -n 's/^painted [^:]*: //p' <<<"$output" | tail -1)" "${program%.wax}.png"
	echo "${program%.wax}.png"
}
programs=("$@")
[ $# -gt 0 ] || programs=(*.wax)
for program in "${programs[@]}"; do render "$program" & done
wait
