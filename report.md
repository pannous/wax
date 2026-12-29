# Cloud landing suite: land-cloud-narrowed-reads

## Setup warnings
none

INCOMPLETE: subtype quotients theory functions law_runs direct_run_proof_steps (named in cloud-areas but no test_<area>.wax / test_<area>.sh exists; the first run aborted with "no test of quotients", so the rest ran without them)

- Branch: land-cloud-narrowed-reads 0f52b13 "test: narrowed-reads in the cloud"; first parent 93ab360; main c3c3cc1
- (land-cloud-map-laws was newest but already claimed by another run; this branch is the next free one)
- Areas: cloud-areas line present (not whole suite)
Areas asked: certificates conversion conversion_page direct_run_proof_steps exact functions functions_calls law_runs laws_page number_page number_wanted numbers quotients rules samples subtype subtype_page theory types 
Areas run: conversion conversion_page subtype_page types numbers number_page number_wanted exact rules functions_calls certificates laws_page samples
- Baseline: c3c3cc1, 66 minutes old at fetch
- Summary: wax tests: 660 ✓, 3 ✗, 3 ⊘ skipped in 19 tests, 2217 s
- Baseline summary: wax tests: 6568 ✓, 287 ✗, 23 ⊘ in 502 tests (whole suite)
- NEWLY FAILING: none (the 3 ✗ are all in test_number_wanted.wax, red in baseline too: 0.3̅ * 3; text((1/3) as decimal); text(real_x / 3))
- NEW lines: none
- NOT RUN: none among the files that ran; samples ran (clone had them)
- Newly passing: 0 (comm count of base-only reds among files compared is not meaningful for an areas run; 282 listed lines are baseline reds of tests outside these areas)
- Native wax built: yes (hello green, 9 s)
- Compiler packed: yes (wax1-e95ff26ccf373033, 8.9M)
- Setup: 45 s; run: about 37 min
