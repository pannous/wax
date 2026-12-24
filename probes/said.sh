#!/usr/bin/env bash
cd /Volumes/Worktrees/induction-work
seed=$(cat probes/seed-folder); ln -sf "$seed"/types-*.wasm probes/
for program; do echo "--- $(tail -1 "$program")"; timeout 200 wax --heap-mb 4096 probes/verify.wasm --seed "$seed" "$program" 2>&1 | grep -v '^rests on: list\|^certificates' | cut -c1-900 | head -60; done
