#!/usr/bin/env bash
# probes/objects/measured.sh <executable>…: instructions (million), CPU seconds, peak memory (MB) and size (KB) of a run
for run in "$@"; do
	{ /usr/bin/time -l "$run" >"$run.out"; } 2>"$run.err"
	awk -v run="$(basename "$run")" -v kb=$(($(stat -f %z "$run") / 1024)) '/ real /{cpu=$3+$5} /maximum resident/{m=$1/1048576} /instructions retired/{i=$1/1e6} /^made/{made=$0} END{printf "%-26s %8d M instructions %6.2f s %5d MB %5d KB %s\n", run, i, cpu, m, kb, made}' "$run.err"
done
