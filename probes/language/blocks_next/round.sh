#!/usr/bin/env bash
# builds these draft modules in a job slot and tells of each failing one its errors in short; round.sh <module>...
cd "$(dirname "$0")" || exit
(date; bash ../../../scripts/job-slot.sh python3 b.py "$@"; date) > rebuild.log 2>&1
cat rebuild.log
for m in $(sed -nE "s/^failing: \[(.*)\];.*/\1/p" rebuild.log | tr -d "',"); do echo "--- $m"; bash e.sh "$m" | /usr/bin/grep -v "rests on" | head -c 6000; done
