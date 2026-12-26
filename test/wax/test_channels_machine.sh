#!/usr/bin/env bash
# `channel "name"` is one channel for every program of the machine (wiki/async.md "Channels")
source "$(dirname "$0")/compile.sh"
folder=$(mktemp -d "$data/channels.XXXXXX")
name="wax-test-$$"
cat >"$folder/receiving.wax" <<E2
use channels
values = channel "$name"
print "ready"
print values.receive()
print values.receive()
E2
cat >"$folder/sending.wax" <<E2
use channels
values = channel "$name"
send "one" to values
send "two" to values
E2
wax=$(tools_built) || exit 1
timeout 120 "$wax" --no-window --mute "$folder/receiving.wax" >"$folder/received" 2>&1 &
receiver=$!
while kill -0 "$receiver" 2>/dev/null && ! grep -q ready "$folder/received"; do sleep 0.2; done
"$wax" --no-window --mute "$folder/sending.wax"
wait "$receiver"
check "one program receives what another sends on the channel of a name" "$(cat "$folder/received")" "ready
one
two"
exit $((failures > 0))
