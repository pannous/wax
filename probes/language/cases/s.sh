#!/usr/bin/env bash
# compiles the drafts in turn up to the first that fails, errors with their goals only: s.sh <module>...
here=$(cd "$(dirname "$0")" && pwd)
for m; do out=$(bash "$here/q.sh" "$m"); python3 "$here/g.py" h <<<"$out" 2>/dev/null | head -c "${size:-6000}"; grep -q "error" <<<"$out" && exit 1; done; exit 0
