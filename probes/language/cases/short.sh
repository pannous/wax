#!/usr/bin/env bash
# one draft's errors and goals, the hypotheses left out: short.sh <module> [lines of each goal]
cd "$(dirname "$0")"
bash try.sh "$1" 0
awk -v most="${2:-12}" '/: (error|warning)/{print; left=4; next} /^⊢/{left=most} left>0{print; left--}' try.out | cut -c1-230 | head -150
