# Supervisor handover (restart for the macOS update, night of 2026-12-23)  

After the login the launch agent com.pannous.wax-supervisor-resume resumes wax-supervisor once and removes itself.  
wax-supervisor then resumes each session below that is not running, from its folder:  
`FORCE_SPAWN=1 CLAUDE_MODEL=<model> CLAUDE_EFFORT=medium CLAUDE_RESUME=<id> ~/dev/bin/claude-remote.sh <session> <folder> "<RESUME prompt>"`  
(`CLAUDE_NO_PREFIX=1` for Voynich, wean and wasm2c-gc). RESUME prompt: "RESUME after a restart. You are <session> again. Check your worktrees with  
git status --short -uall, rerun what was interrupted, then carry on; report only landed, blocked or a decision."  
wax-notes stays idle on purpose.  

| session | Claude id | model | folder |  
|---|---|---|---|  
| Voynich | a0b29459-9278-4fa1-9d01-24e11a531c0f | claude-opus-5-5 | /Users/me/Documents/uruk_egypt.nosync/texts/voynich |  
| wax-bigint | 5882335f-74f8-4a1f-9b68-9a511da97909 | claude-opus-5-6 | /Volumes/Worktrees/bigint |  
| wax-finds | 7d3687c8-fc89-49b8-901e-fb4c624307f2 | claude-opus-5-6 | /Volumes/Worktrees/codepoint-literal |  
| wax-fixer | f989d10d-7f5b-4cef-8821-ee89cfe14b61 | claude-opus-5-6 | /Volumes/Worktrees/types-shadow |  
| wax-integrator | 0a41e21a-f954-440a-af77-b2df2dd1e4b2 | claude-opus-5-6 | /Volumes/Worktrees/integrator |  
| wax-notes | 577ba584-0447-4a76-b71d-dbe0d8a6b58d | claude-haiku-5-5 | /Volumes/Worktrees/notes-cleanup |  
| wax-samples-basics | 9f38c8b4-1fa8-4dba-8bc2-2cd4745ea5ad | claude-opus-5-6 | /Volumes/Worktrees/samples-basics |  
| wax-samples-numbers | 71a06dcb-e9e3-4e2b-9e7c-f989f24c8d34 | claude-opus-5-6 | /Volumes/Worktrees/samples-numbers |  
| wax-simplifier | e0250493-fa67-42a1-81aa-5e4896edda36 | claude-opus-5-6 | /Volumes/Worktrees/prune-notes |  
| wax-supervisor | b16a6386-352e-4ea2-99ee-3c077fe9aac6 | claude-opus-5-6 | /Users/me/dev/angles/wax |  
| wax-wasmtime | f6303472-5234-41dc-8685-a5598451d4cf | claude-opus-5-6 | /Volumes/Worktrees/wasmtime-tuning |  
| wasm2c-gc | 319e23a0-0770-4fdf-b805-49e519e80a1c | claude-opus-5-6 | /Users/me/dev/angles/wabt |  
| wean | 2bf3f7f4-a769-433c-95bd-79a4e7778b8a | claude-opus-5-6 | /Users/me/dev/angles/wean |  

State, decisions and open questions: data/night/2026-12-22.md. Session crons die with the session: make them again.  

## Rerun after the restart  

- wax-bigint: hello on proof-function-any-2 (1294bb04a, the lib/logic.wax fix), read its cloud report, hand off (the certificates wait for it); then the traced prover build for nonzero-quotient-untested. Cloud: land-cloud-optional-and-logic, land-cloud-law-named-quotient-2.  
- wax-samples-basics: only read the report of land-cloud-text-patterns, then hand off (wip-text-patterns 7ce6fecf1).  
- wax-simplifier: only read the report of land-cloud-reached-once; is-one-pattern 5c30459c2 is queued at wax-integrator.  
- wax-fixer: `bash probes/un/run.sh` in /Volumes/Worktrees/types-shadow (unknown-event-note, 93aac283a, local only).  
- wax-samples-numbers: `bash probes/tour_new.sh` in /Volumes/Worktrees/samples-numbers-kind (then the build.sh fix lands alone); `bash test/wax/run.sh --wait hello element_wise math julia_page lists` in /Volumes/Worktrees/samples-numbers. Reports to read: generic-class, page-3, word-in-default.  
- wean: `bash scripts/wasm.sh wean` in /Users/me/dev/angles/wean, then the checks of commit 116458e64 (structuralNamedF, kernel_maxheartbeats, instruction counts, the sample, the kernel comparison).  
- wax-finds: the last 66 of the 240 other samples (count so far in data/samples/count.md); the list, dynamic, library, maps, markup and loops tests for mixed-numbers-in-lists. Reports to read: assigned-name-reads-back, mixed-numbers-in-lists, main-reds-2, samples-census.  
- wax-wasmtime: only read cloud runs 51192810819 (law timings), 51195396024 (two full suites), 51203752325 (nine censuses); sorted-listing dd0e6494d is pushed for wax-integrator.  
- wax-integrator: read the reports land-cloud-{types,keys,widening,dispatch,optional,patterns}-landed, set SIZE_NODES, then land sorted-listing dd0e6494d. narrowed-types and is-one-pattern are on main.  
- wax-supervisor: remove the worktree /Volumes/Worktrees/narrowed-types (landed).  
