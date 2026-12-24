#!/usr/bin/env bash
# the prover rebuilt, then the programs given: probes/run.sh <program>...
cd /Volumes/Worktrees/induction-work || exit 1
rm -f probes/verify.wasm
bash probes/prover.sh > probes/prover.log 2>&1
if [ -f probes/verify.wasm ]; then bash probes/said.sh "$@"; else cut -c1-500 probes/prover.log | head -30; fi
