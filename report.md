# Cloud landing suite: land-cloud-refl-unjudged-b

## Setup warnings
none

Branch: land-cloud-refl-unjudged-b, d8fbdeb, "test: refl-unjudged and the programs with proofs, never to land"
First parent: 42c5142 (not fetched locally; read from the commit object). main: 0834086
Areas asked: (none) — no cloud-areas line; whole suite. Areas run: whole suite, 510 tests, none NOT RUN. Samples folder present and test_samples ran.
Baseline: ae2a9c8 (36 minutes old): wax tests: 6715 ✓, 275 ✗, 23 ⊘ skipped in 504 tests, 16884 s; failed: test
This run: wax tests: 6899 ✓, 279 ✗, 23 ⊘ skipped in 510 tests, 19156 s; failed: test

## NEWLY FAILING (6, all verification lines)
✗ verifies lib/exact_reals.wax
✗ verifies lib/extra/real_field.wax
✗ verifies lib/hyperreal.wax
✗ verifies lib/laws.wax
✗ verifies lib/reals.wax
✗ verifies samples/errors/errors.wax

✗ verifies lib/hyperreal.wax: got 1 refused by argument type: y is a Term, and list·size(Term) takes a list<Term>
✗ verifies lib/exact_reals.wax: got 1 refused by argument type: y is a Term, and list·size(Term) takes a list<Term>
✗ verifies samples/errors/errors.wax: got 1 , expected 0 
✗ verifies lib/reals.wax: got 1 refused by argument type: y is a Term, and list·size(Term) takes a list<Term>
✗ verifies lib/extra/real_field.wax: got 1 refused by argument type: y is a Term, and list·size(Term) takes a list<Term>
✗ verifies lib/laws.wax: got 1 trial: lib/laws.wax line 38:63: refused by argument type: no LawTrial takes (() -> bool, list<text>); the nearest:, expected 0 

## NEW lines (file absent from baseline): none found

## NEWLY PASSING (2)
✗ test_certificates.sh exited 137
✗ test_certificates.sh ran to its end
(test_certificates.sh no longer exits 137)

Native wax built: yes (hello 13 ✓). Compiler packed: yes (wax1-ac8b49a445de00ea, 7.7M). Setup 33 s; run about 319 min (19156 s).
