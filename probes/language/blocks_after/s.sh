#!/usr/bin/env bash
# compiles these draft modules one after the other, ending at the first that fails: s.sh <module>...
cd "$(dirname "$0")" || exit
for m in "$@"; do said=$(bash l.sh "$m" "${LONG:-4000}" | grep -v "rests on"); if [ ! -f "knot/$m.olean" ] || [ "knot/$m.olean" -ot "knot/$m.lean" ]; then echo "--- $m fails"; echo "$said"; exit 1; fi; echo "--- $m made"; done
