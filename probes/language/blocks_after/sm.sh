cp /Volumes/Worktrees/language-proof/probes/language/blocks_after/knot/statements_made.lean /Volumes/Worktrees/language-proof/probes/language/blocks_next/knot/
cd /Volumes/Worktrees/language-proof/probes/language/blocks_next
time bash l.sh statements_made 192000 > sm.log; /usr/bin/grep -v "linter\|Hint\|apply\]\|warning\|^  \[" sm.log |cut -c1-300 | /usr/bin/grep "error\|rests\|^⊢"
tail -1 ../blocks_after/rebuild.log
