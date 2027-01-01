# Procedure: branches, tests, cards, handoff  

Startup reading for every role that takes cards or touches branches (AGENTS.md "Rules for every wax session"); the  
others look things up here when a task needs them.  

## Where to work  
- Every change, notes, wiki, scripts and tests included, in your own worktree, never in the shared main checkout  
  /Users/me/dev/angles/wax: from it `cowtree add -b <card> /Volumes/Worktrees/<card> origin/main`, branch named as the  
  card (Codex branches use `codex/<card>`). A Codex worker attaches that existing path with `attach_worktree`; every command explicitly uses the worktree root as its working directory. Verify `git rev-parse --show-toplevel` before editing. An attachment receipt alone is not proof the chat's displayed cwd changed. Other clients use EnterWorktree with `path` (load  
  it with ToolSearch "select:EnterWorktree,ExitWorktree"), and ExitWorktree `keep` when the card is handed off,  
  before entering the next one. Inside, compound commands (`;` chains, `<(…)`, a `cd`) and git on another tree are  
  refused: a temporary diagnostic script goes under the tree's probes/, another tree waits for ExitWorktree. Commit your own paths by name (`git commit -- <paths>`), then `git fetch --no-write-fetch-head origin main &&  
  git rebase --rebase-merges origin/main` (never `git pull`, never a stash). A branch moves to a newer main by that rebase in place  
  and `git push --force-with-lease`, never as a copy under a new name (`-on-main`, `-2`): landed means gone. Hand the commit or patch to the  
  integrator (Handoff), never push it onto main. Never touch  
  /Volumes/Worktrees/wax (cowtree's donor) or the Integrator's trees. At most 2 open worktrees per worker, the one  
  handed off and the one being built: hand off before opening another; waiting work is a plan on its card.  
- A branch starts from origin/main only, never from an unlanded branch: a card that needs an unlanded step waits in  
  Backlog until that step lands. Handed-off work waiting in In review never stops a worker from taking the next card; a refused landing  
  goes back to its worker or to whoever is free.  
- Every wax file has one owner, its expert (notes/agents/wax-owner.md "Owners"), who reviews every change to it;  
  outside wax/core and wax/kernel a change of about 10 lines lands at once and is reviewed afterwards.  
- Commit and push your branch's progress all the time, notes, handovers and WIP included: a box or session can  
  disappear. Before and after a task `git status` shows a clean tree, up to date with origin/main.  
- Deliverable source starts in its proper tracked folder: examples in samples/, libraries in lib/, compiler proofs in wax/proofs/, outcome tests in test/. Never develop these in data/ for later promotion. Temporary diagnostic source belongs in probes/.  
- Generated output (logs, dumps, builds) goes in your own worktree's data/. Logs that must outlive your session:  
  /Users/me/dev/angles/wax/data/logs/<role or card>/. Nothing goes under ~/Library: all data stays local in the repo.  
- Whoever meets the user's uncommitted edits integrates them at once: complete, run, commit as "(user)", push.  
- Absolute paths and `git -C <worktree>`; in zsh `${var}:path`. Files named `*_local*` are globally git-ignored.  
- A search whose answer you don't know where to find goes to the `repo-search` agent (Haiku), and every rename or  
  signature change starts with `call-sites`: their excerpts come back, the dumps stay out of your context. Grep  
  inline only for a target you already know.  
- Renames of wax words go through `wax rename [--at <place>] <word> <new> [<file|folder>]`, and `wax usage <word>`  
  lists the places as the compiler binds them; never sed or fastmod over wax source. Where the tool falls short (a  
  missed place, a wrong one, too slow, a missing option), tell wax-supervisor with the exact command: the tool gets  
  fixed, not worked around.  

## Testing  
- Tiers, cheapest first: test_hello.sh for every branch; the test_<area> files (test/test_<area>.wax,  
  test/wax/test_<area>.sh) of what a change touches, in the background, as the worker's feedback; the whole run.sh  
  (and --stage, the census ratchet) only by the integrator, or alone and niced after telling it.  
- Everything the cloud can run goes there: test areas, however few, the whole suite, law comparisons, and work that needs  
  no Mac. The Mac runs only test_hello, test_self, the census, native and page tests that need macOS, and a single test  
  you are debugging; a landing tree's areas run in the cloud too, after the push. Push your branch as `land-cloud-<branch>`.  
  The push starts .github/workflows/suite.yml on GitHub's own runners, no agent in it. To run some areas  
  only, put a line `cloud-areas: <a> <b> …` in the tip's commit message. Its branch must hold that workflow, so it  
  starts from a main that has it. `gh run list -R pannous/wax -w suite.yml` shows the runs, `gh run watch <id>` waits  
  for one; the report is origin/cloud-results/land-cloud-<branch> (report.md, results.txt), its first line INCOMPLETE or  
  UNFINISHED when tests are missing. Read it, then delete both branches. A new tip goes under a new name  
  (`land-cloud-<branch>-2`), or as a further commit on the same one, which ends its older run.  
  Runners are shared: one run per finished branch, never per step, never split, never repeated for a red you have  
  not looked at. A worker has one run going at a time, the fleet at most four; `checker_proof` and `language_proof`  
  only when the change reaches the types library, the kernel, typing, the emitter or what is proved. Branches that  
  land together are tested together, by the integrator's one run.  
  Speed and size (test_self,  
  census) stay on the Mac.  
- Speed is the instruction count test_self reports. Counts of one build differ by 1 to 2 % from run to run on a busy  
  Mac: one run per tree settles a difference above 3 %, a smaller one takes the mean of three runs of each tree. No  
  wall-clock timing runs; memory is measured as peak RSS from the same run.  
- Tests that passed before and fail after your change: fix them or roll the change back. A core change may land with  
  some tests red when a card names the red lines and how they get adjusted (`reds: <card>` in the merge message).  
  test_hello and the seed stay green.  
- Wait only for the smoke build (test_hello, about half a minute). Census, test_self and area runs go in the  
  background while you keep implementing the next thing; a branch is taken up again only when one of them reports a  
  red.  
- Start from the clean baseline: don't rebuild or retest main before your change. Whoever pushes keeps main green (a  
  red main: fix it at once or revert your push).  
- One heavy job of yours at a time (a compiler build, a census, a whole run), through scripts/job-slot.sh. A compiler  
  built once for a state of wax/ is shared by every tree (/Volumes/Worktrees/Build/wax-store/wax1-<hash>/): never rebuild it "to be sure".  
- Kill only your own processes, by PID, never pkill/killall by pattern. Every run that might paint gets `--no-window`.  
- GitHub API quota is shared: never poll `todo list` or `gh` in a loop.  

## Cards  
- The board: https://github.com/users/pannous/projects/10 (todo finds it from this checkout). Mechanics: `todo --help`.  
- Work is tracked on the board only: no session keeps a task list.  
- A card's text is minimal: the title and the few lines a reader needs (what fails, where, the test line). Nothing  
  implicit, no history (taken, handed off, landed, areas run): when something changed, a tiny commit link only.  
- `todo pick` shows the next cards in board order; `todo take <card> <session>` (the session keeps its name; a fresh worker's  
  first card takes `--rename`, which renames the session after the card). Before taking, check nobody has a branch or worktree for it; a  
  Backlog/Later card is checked for relevance first (fixed, duplicate → archive). The column is the priority; roadmap  
  (topic) cards belong in Roadmaps, and a roadmap's priority is its sub-cards' columns (`todo move <roadmap> <column>  
  --all` moves them, so none stays unpicked in Later); the user's own cards (drafts, issues not "Added by <session> with `todo add`") stay where the user put them.  
- When idle, take the next card of your roadmap yourself (`todo pick --topic <roadmap>`, then `todo take`); the  
  Supervisor names your roadmap and may hand you an urgent card first.  
- Every branch has a card; a card moved to In progress names its branch (`todo note <card> "branch: <name>"`), which  
  the worker also takes from. A parked branch gets its handover as a card note.  
- The Supervisor's plan for a card is pre-approved: implement it without asking, except a change to wax/core or  
  wax/kernel, which needs the user's OK (Layers). An undoable idea of your own beyond it may be built too, in its own  
  commits on the branch.  
- Explore before the first edit of a card, a bug or a "why" question: spec, history, live work and evidence.  
- Every feature plan, the smallest core change and the Supervisor's OK of one included, starts with a grep of wiki/ for  
  the form and its other spellings; the plan quotes the lines found, and a plan against one of them goes to the user.  
- Quick cards first: those that touch no wax/ source (scripts, tests, notes, wiki). A change in wax/ needs a compiler  
  build: never quick.  
- A TODO in the code names an existing card: `# TODO (card <name>) <text>`; without one it stays a plain TODO.  
- No card for what the wiki or a test already says: the page or the red test is the to-do. An edge  
  case gets no card: wax's board has no Edge column.  
- A new card's title is one plain sentence the user understands without context (what goes wrong or is wanted); keys,  
  names and paths go in the body.  
- Unrelated problems: a `todo note` on the nearest card, or a test line that shows them. Tiny no-choice fixes (typo,  
  stale comment, wrong path) on the spot, own commit.  
<!-- - No focus on edge cases unless a program, sample or wiki example needs them (user, 2026-11-18). They never halt  
  progress: a lib fix that needs no rebuild, else a card in Later with the root cause, and you take the next card. -->  
- A card is closed only with a commit: `todo done <card> <commit>`. Never retire holding a card: done, or  
  `todo release <card> "done: …; left: …; branch: …"`.  
- A red main: first `todo list "In progress"`. A card there with an Agent is owned: wait, don't report it again. Report only a  
  red with no card.  

## Handoff  
No Ready column, no merge queue: the worker never lands, pushes to main or publishes its work. Finished work goes to  
warp-integrator as the local commit or branch plus a patch, handed off by `todo handoff <card> [<tip>]` (`todo landing`); the  
integrator applies and checks it on the user's Mac and pushes to main. The handoff sets the fields Branch and Tip and moves the card to In review, the  
integrator's queue; a refused landing goes back to In progress with the reason as a note and you as Agent (`todo refuse`).  
A handoff builds on main only: a branch carrying another card's unlanded work is refused (`todo handoff`); wait  
for it to land, or build a different card.  
A card that needs no Mac (no measure, no native or Mac-only build: scripts, tests, lib, cloud tooling) may go to a  
cloud worker, a cloud session the Supervisor starts. Its brief and its handoff are comments on the card's issue: branch,  
tip, measures, outcomes. The integrator lands its change as one commit authored by pannous, without the cloud session's  
trailers.  
A handoff names one integrator: wax-integrator for theory and simplify-plan big items, wax-integrator-2 for small  
ones; the other takes it only when passed on.  

## Done  
- A major feature ships with its wiki page updated and its test lines in the same task.  
- Landing checks, then the handoff: `wax format <file>` on the .wax files you wrote; merge origin/main into the branch  
  (a real merge, its message summing up the change); run the checks of its path on that merge; hand it off; then  
  `todo done <card> <commit>`.  
- The areas run in the cloud, not on the Mac: push that merge as `land-cloud-<branch>` and hand off once  
  origin/cloud-results/land-cloud-<branch> shows no newly failing line, naming that report in the handoff.  
- Paths, checked on that merge, phase by phase; what later tests find is fixed forward, never by rewriting a landed  
  phase:  
  - **express** (the default): a green test_hello.sh (the compiler builds from the seed and says Hello) and  
    scripts/compiler-growth.sh (the three-uses rule, Layers).  
  - **normal**: express plus the test_<area> files the change touches.  
  - **careful**, for a change that may break the compiler for everyone (reader, emitter, value layout, self build,  
    seed): normal plus test_self.sh. The census ratchet never holds a landing: it runs after the push as a report,  
    and a red becomes a test/reds.txt line or a fix-forward card.  
- Results the user can try get a try line (`/Users/me/dev/bin/wax <full path>`) to warp-interviewer.  
- After the push remove your worktree and branches (local and remote). Deleting merged or stale things needs no  
  confirmation, except files the user touched.  
