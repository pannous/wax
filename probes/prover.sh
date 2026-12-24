#!/usr/bin/env bash
# the tree's `wax verify` compiled by the tree's compiler into its seed folder: probes/prover.sh, then probes/said.sh <program>
source /Volumes/Worktrees/induction-work/test/wax/compile.sh
cd "$seed_folder" || exit 1
echo "$seed_folder" > "$tree/probes/seed-folder"
"$tree/scripts/job-slot.sh" "$wax" --heap-mb 4096 wax.wasm "$tree/wax/prove/verify.wax" "$tree/probes/verify.wasm"
