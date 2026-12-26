#!/usr/bin/env bash
# compiles one draft of the wasm half; shows errors and goals: try.sh <module> [lines]
cd "$(dirname "$0")"
timeout 400 bash m.sh "$1" > try.out 2>&1; echo "exit $?"
cut -c1-1000 try.out | grep -A60 'error\|⊢' | grep -v '^[a-z_'"'"']* :' | head -"${2:-90}"
