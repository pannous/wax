#!/usr/bin/env bash
# builds what these modules rest on, then says what Lean says of the last
cd "$(dirname "$0")" || exit 1
python3 b.py "$@" | tail -3; bash l.sh "${@: -1}" 5000
