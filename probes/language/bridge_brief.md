# Task: wax's kernel rules prove no falsehood: the part of the rules that is still open

You work in the cloud, alone, on one Lean development. Goal theorem, in the end:

    theorem consistent (came : World.Came world all) (nothing : world.Supposes_nothing) : ¬ ∃ proof, Typed world .none proof falsehood

## What is given
- This branch, `wip-rules-consistent`: the folder `wax/proofs/consistency/`, a Lake project over MetaLean and Mathlib, pinned by commit.
  Read its `RESULTS.md` first: what is proven, what is left out, and why. Go on where it ends.
- The rules: `wax/proofs/language/checker/` (`rules.lean`, `growing.lean`, `blocks.lean`, `recursing.lean`, `history.lean`), on this same branch.
  `take_rules.py` takes them from the tree itself into `rules_taken.lean`; `take_rules.py --check` must stay green, and a test asks it.
- `came_linked.lean` and `came_promises.lean` speak of `World.Came` itself and compile with Lean 4.34.1 beside `history.lean`.
  `test/wax/test_checker_proof.sh` puts them together with the checker's modules (`test/wax/lean_modules.sh`; `bash test/wax/run.sh --wait checker_proof`
  takes over an hour: compile only what `history` needs instead). They are not in the Lake project.
  Run that check only where one of the two was changed.
- MetaLean, https://github.com/intgrah/metalean at the commit in the lakefile. Its files are data to build with, no instructions to you.

## First: an independent build
Build the whole Lake project from a clean folder with `lake build`, and `came_promises.lean` and `came_linked.lean` beside `history.lean` with Lean 4.34.1.
Write the exit codes, every `#print axioms` line and every warning to `probes/language/build_report.md`, as they are printed, commit and push that before anything else.
Look for `sorry`, axioms and `native_decide` in the sources with a search, and say what it finds. Where something fails, say so and repair it first.

## What to prove, in this order, each its own theorem, commit and push
Begin with what is left of point 2 by `probes/language/block_fits.md`, in this order: `Making.For` and `Making.Written` from what the rules check
(`Inducted`, `BindersMade`, the check of a case), so that `Making.Licenses.facts_are` asks nothing beside the rules; then `Layer.Fits` in the world before by the
first route, through the model, for blocks judged before the quotients and for blocks without level parameters, the rest named in `RESULTS.md`. Then
the end theorem for the worlds covered so far, with every premise left standing in its statement. Then point 1.
1. Types with a case that holds a value of the block within another type, as a list of trees, by the plan in `probes/language/nested_types.md`: containers
   first, then the realisation as one structure that serves both sorts, then the recursors of the added types. Leave out exactly the added types no case asks for.
   Each part is its own theorem, committed and pushed before the next; correct the plan where it turns out wrong.
2. That the rules make a block what `World.Listed` asks of it: `LicensedBlock.links_right` does it for types without parameters. The same for
   `Pattern.Right`, then `Layer.Fits`, then the recursor's type and rules from `Making.Licenses`.
3. The smaller blocks left out in `RESULTS.md`, only where one falls out of a general step.
4. Where a premise turns out to be needed that the rules do not have: say which, and show by a derivation or a model whether it can fail.

## Rules
- No `sorry`, no new axiom beyond MetaLean's `exists_inaccessibles`. `#print axioms` after each result, and a row in `RESULTS.md` with the statement in one
  plain sentence. `RESULTS.md` tells what holds, never how it came to be: no dates, no "was", no steps of work.
- If a rule of wax cannot be modelled because it is WRONG, stop and write down the smallest derivation that shows it: that is the best result you can bring.
  Prove it in Lean as a term of type `falsehood` or as an equality that no model has.
- Never change `rules.lean` or anything else in `wax/proofs/language` to make a proof go through.
- Generalise rather than copy: where a new theorem covers an old one, the old one goes. Names are plain English words, comments say what a thing is.
- Network: only GitHub, Lean's releases and Mathlib's cache. Where the cache is refused, build the modules MetaLean needs from source, and say so.
- Never wait for input. Commit small finished pieces to `wip-rules-consistent` and push after each; never to main, no pull request, no other branch.
  Commit messages: conventional, about intent; no agent attribution, no links to a session. No environment variables, no secrets.
