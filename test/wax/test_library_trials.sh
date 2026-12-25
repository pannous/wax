#!/usr/bin/env bash
# the laws of lib/ and wax/laws whose trial runs past the time cap of wax verify, by file; none is expected
source "$(dirname "$0")/compile.sh"
native_wax=$(tools_built) || exit 1
cd "$(dirname "$0")/../.." || exit 1
for file in lib/*.laws.wax $(find wax/laws -name '*.wax'); do
	said=$(timeout 1500 "$native_wax" verify "$file" 2>&1)
	status=$?
	echo "TRIALS $file: status $status, $(grep -cE ': (Proved|Tested|Untested|Unproven|Axiom|FAILED)' <<<"$said") verdicts, $(grep -cE ': Untested' <<<"$said") Untested"
	check "$file: every trial ends within the cap" "$(grep -E 'its trial ran|the laws did not run|: FAILED' <<<"$said")" ""
	check "$file: wax verify ends" "$([ $status -lt 2 ] && echo yes)" "yes"
done
exit $failures
