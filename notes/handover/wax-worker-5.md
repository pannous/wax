# wax-worker-5 handover  

- Worktree: /Volumes/Worktrees/text-views, branch wip-next at 1d37b8705 (= an old origin/main), tree clean, nothing to commit or push.  
- Task: walkless group C (supervisor). The other 6 C lines are green on main 1d37b8705. Only  
  test/wax/test_theory_elaborate.wax:88 "recursion on a list's rest's rest" is still red.  
- Cause so far: any function over a generic `Stack<T>` (non-recursive too, data/s7/groupc/nonrec.wax `size1`) closes  
  with no definition. The monomorphic twin works (data/s7/groupc/mono.wax).  
- Chain, probed:  
  - typed_form → termed on the Case (match).  
  - body_formed → typing_formed → case_read → match_term (wax/core/analyze/terms.wax:1135) returns ø without a raise.  
  - termed writes TERM Empty, closed_define reads "body no term", and the law refuses "a type may depend only on values the program computes".  
- Suspect: match_term's family-index check. `indices_given(enum_member(domain))` reads Stack's type parameter T (at  
  nat) as an index that is no variable, then `return ø`. A type parameter should not count as an index of the motive.  
  Not confirmed yet.  
- Interrupted: the probe run that prints each match_term exit ("PROBE mt: …").  
  - Instrumented tree: data/s7/patched/tree (walkless edit + probes in terms.wax, types.wax, calls.wax).  
  - Rerun: `bash data/s7/patched/wax0.sh <abs>/data/s7/patched/build`, rebuild verify.wasm from the tree, then run  
    nonrec.wax and grep "PROBE mt" around "4:28 (Case".  
  - data/s7/patched/probe-run.sh does all of it, but its `head -60` cuts output.  
- Next: confirm which exit fires, then send the supervisor the shape (likely ≤3 lines in match_term: indices only from  
  the family's index positions, never its type parameters). Bar: line green, walked ≤ main, rejected ≤ main.  
- Waiting on others: nothing. wax-memory and wax-worker offered help with a "walk deletion" I was never assigned.  
  I told wax-worker to take group D (int-split's per the supervisor).  
