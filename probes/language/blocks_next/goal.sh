#!/usr/bin/env bash
# the errors of a draft module and the head of its open goal: goal.sh <module> [lines]
cd "$(dirname "$0")" || exit
bash l.sh "$1" 400000 > "../$1.txt"
/usr/bin/grep -n "error\|sorry\|rests on" "../$1.txt" | cut -c1-300
/usr/bin/grep -n "^⊢" -A"${2:-40}" "../$1.txt" | cut -c1-230 | head -"${2:-40}"
