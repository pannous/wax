# The proof of the whole language  

Three theorems, checked by Lean, about wax as it is written: its logic is consistent, its checker follows that  
logic, and a compiled program does what the program means. The state of each row is in  
[the ledger](../wax/proofs/soundness.md); the sources are in `wax/proofs/language/`.  

## The three statements  

1. **Logic.** `∀ e, Declared e → DisclosesFail e → AxiomFree e → ¬ ∃ p, Proves e p False`.  
   `Declared` is an environment built by the kernel's declaration rules, `Proves` their typing judgment. It follows  
   from a set model in which every rule is true.  
2. **Checker.** `∀ e t A, Runs type_of (e, t) (returns A) → Proves e t A`, and the same for `equal` and `declared`.  
   Only accepting runs count: a refusal, a budget used up or a trap says nothing.  
3. **Compiler.** `∀ p w, Runs compile p (returns w) → ∀ b, WasmDoes w b → Means p b`.  
   `b` is what a run shows: its value, its output, its raised error, or that it does not end.  

Theorems 1 and 2 give: what `wax verify` calls Proved, resting on no axiom, is true. All three give: it is true of the  
running program.  

## How a theorem is tied to the source  

- **Pure functions**: `wax verify --lean` writes them as Lean definitions, and the theorem is about those. The proof  
  names them by their wax signature (`names.lean`), so moving a line changes nothing, and a changed rule fails the  
  test (`test/wax/test_language_proof.sh`).  
- **Functions with effects**: `type_of`, `equal` and the emitter keep caches, raise and loop, so the export holds  
  their names only. They need `Runs`, the meaning of the forms of wax/kernel/forms.wax as Lean data, and an export of  
  a function's forms. That is the `Means` of theorem 3 too: one meaning serves both.  
- Where only a Lean copy of an algorithm is proven, its name and its ledger row say **model**.  

## What is assumed  

Beside Lean's three axioms:  

| assumption | reason |  
|---|---|  
| there are as many inaccessible cardinals as wax has universes | no system proves its own consistency; a hypothesis of theorem 1, never a Lean axiom |  
| wasm runs as its specification says, garbage collection, exceptions and task switching included | the bottom of the proof |  
| each host operation does what its row declares | the bottom of the proof |  
| a wax text is a Lean String, equal and joined as Lean's are | the export writes it so; the kernel computes these two operations only |  
| `Fail` stands in no statement and no proof | the kernel holds `Fail : (A : Sort u) → A` as a row resting on nothing, so an environment with it is no `Declared` one of theorem 1 |  
| a signed certificate's proof was checked, effects included | the trust model of wiki/proof.md |  

Preconditions the checker theorem carries until a proof about their makers discharges them: a numeral is never negative,  
no level parameter has the empty name, a promise is kept without a circle.  

## What is reused  

Each is pinned to a commit and counts only after its own `#print axioms` was read here. What needs Mathlib is built and  
checked in the cloud, never on the Mac; the theorems tied to exported source need Lean's core library only.  

| source | for |  
|---|---|  
| [MetaLean](https://github.com/intgrah/metalean), Apache-2.0 | theorem 1: Lean's rules with nested inductives, quotients and eta, a set model, `consistency`; its one axiom is the inaccessible cardinals |  
| [Con-Leche](https://github.com/leanprover/con-leche), Apache-2.0 | theorem 1 by another way: an accepted export has a set model and no proof of False |  
| [Silmaril](https://github.com/hiloopai/silmaril-lean) or WasmPi, MIT | theorem 3: the semantics of wasm 3.0 in Lean, garbage collection and exceptions included |  
| [Iris-WasmFX](https://github.com/logsem/iris-wasmfx), MIT | read for task switching, which no Lean semantics has |  

wax's kernel differs from Lean's in: numerals of any size, arithmetic switched on by theorems, texts opened into a  
library function, projections only out of types that do not hold themselves, rows, and promises. Each difference is a  
lemma of its own on top of the reused rules.  

## The order  

1. Universe levels: value kept by simplification (exported); then `level_at_most` and `levels_equal`.  
2. The smallest whole slice: numbers, `let`, `if` and calls of functions, through all three theorems down to wasm.  
   It fixes the shape of `Runs`, the export of forms and the choice of the wasm semantics.  
3. The kernel rule by rule: terms and substitution, `compute`, `equal`, `type_of`, declarations, inductives, quotients,  
   numbers. Beside it the differences from Lean's rules, for theorem 1.  
4. The emitter form by form: records and lists, `match`, `try`, loops, function values, then tasks.  
5. Lowering, the rewrite rules, typing and the reader, stage by stage.  

## What is hardest  

- The kernel's `equal` with its caches: a kept answer must stay true while the environment grows and is taken back.  
- That equal terms have equal types when `equal` compares projections without their structures.  
- Task switching together with garbage collection: nobody has published it.  
- The rewrite rules: a theorem has to hold for every rule a program may add, or say which rules it covers.  
