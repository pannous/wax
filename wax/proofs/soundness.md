# What we trust about soundness  

Wax can develop useful checked proofs without first formalizing its entire metatheory. The discipline is to say  
exactly what a result assumes, keep those assumptions small enough to discuss, and leave an independent checker a  
precise claim to establish. A reasonable belief is support for development, not a completed proof.  

## The claim  

Logical soundness means that a derivation accepted by the checker has the meaning its conclusion claims, under an  
interpretation in which its hypotheses and declared axioms hold. It does not mean that every axiom somebody writes  
is true. Consistency is the narrower consequence that an environment satisfying those assumptions cannot derive  
`False`.  

Executable correctness is another claim: the compiled program behaves according to the meaning used by its proofs.  
A correct proof of an equation about mathematical integers does not by itself establish that a wrapping machine  
operation obeys that equation. Runtime effects, foreign calls and the compiler's translations have their own  
contracts.  

The statements below are obligations about the system. They do not enter ordinary programs as axioms and give the  
prover no additional powers. A theorem about an abstract checker is conditional on the supplied checker's contract;  
calling a parameter `sound` does not prove that the implemented checker satisfies it.  

## What different kinds of evidence establish  

| Evidence | What it establishes | What remains trusted |  
|---|---|---|  
| A fresh source proof accepted by wax | The running checker accepts this proof of this statement. | The rules, checker implementation, its build and execution. |  
| A reported empty `axioms of` list | The checker reports no object-language axiom dependencies for that declaration. | Dependency accounting and the implementation trust base. The list covers the axioms the kernel is given by name; a type taken for a word that nothing declares, `axiom «Even(0)» : Type` in what `wax verify --lean` writes, is not in it. |  
| A reused certificate or compiled theorem | A result from a trusted producer is available under the reuse contract. | The producer's check, provenance, applicable statement and dependencies, and dependency disclosure. |  
| An independently checked Lean proof | Lean accepts the exact statement and proof it receives, relative to their axioms. | Lean's trust base and correspondence with the intended wax statement. |  
| Tests, examples and self-hosting | Particular executions satisfy their checks; some regressions and counterexamples are excluded. | The universal claims that these executions do not cover. |  

Wax uses a benevolent trust policy for certificate and compiled-theorem producers. Reuse does not require the proof  
body to travel with the result or to be checked again on every import. This is a deliberate trust boundary, not a  
fresh local proof check. A signature can establish who supplied an artifact; it does not establish that its theorem  
is true or that it applies to the present definitions. Producer trust, applicability and axiom disclosure are three  
separate requirements. The policy does not turn an unidentified arbitrary artifact into a mathematical proof.  

The corresponding language contract is [trusted certificates and compiled theorems](https://github.com/pannous/wax/blob/main/wiki/proof.md#trusted-certificates-and-compiled-theorems).  
The implementation boundaries are described in [the theory notes](../../notes/theory.md) and  
[the consistency plan](../../notes/coc-plan.md).  

## The belief ledger  

Each row names a claim that can be reviewed or replaced by a proof independently. Believing every row is not a  
machine-checked proof of their composition: the connections between their exact statements also need checking.  

| Assumption | Precise obligation and boundary | Why it is a reasonable working belief | What would discharge it |  
|---|---|---|---|  
| The logical rules have a compatible interpretation | The chosen universes, dependent functions, propositions, equality, inductives and quotients admit an interpretation validating the declared rules and chosen logical axioms. | These mechanisms follow an established family of dependent type theories; the plan spells out the intended interpretation. Similarity alone is not a proof for wax's exact combination. | A model or soundness theorem for the exact rules, with its own mathematical assumptions listed. |  
| Specialized rules preserve that interpretation | Structure equality, mutual/nested inductive translations and numeric shortcuts preserve the relevant judgments and meanings, subject to their stated side conditions. | Their intent can be compared with the general constructions they replace. Each shortcut has a smaller local obligation than a theorem about the entire language. | Separate proofs of the transformations and shortcuts, including positivity, universe and arithmetic conditions. |  
| The checker implements its rules | Every successful checker judgment is licensed by the declared rules in its actual environment. Failure or exhaustion grants no judgment. | A small rule implementation, review and outcome tests make discrepancies easier to find. They do not prove this universal implication. | A refinement proof between the executable checker and a precise rule relation, covering every accepting path. |  
| Dependency reports are faithful | A theorem's reported assumptions include the axioms its derivation depends on, including through imported declarations and reused results. | Explicit dependency accounting makes the claim inspectable and testable. | A dependency-preservation invariant for declaration creation, serialization, import and reuse, plus their composition. |  
| Reused results come from trusted checks and still apply | The trusted producer accepted the stated result under the recorded definitions and assumptions; reuse refers to the same statement and the dependencies relevant to that proof. | Trusted producers and explicit applicability records allow useful reuse without repeated proof checking. | Producer validation and applicability invariants; independent proof checking can discharge particular results. A signature alone cannot discharge this row. |  
| Execution implements the proved meaning | Compilation, erasure, recursion translation and host primitives implement their specified meaning within explicit arithmetic and effect conditions. The checker itself also runs as built. | Source review, boundary contracts and executions compare implementation behavior with that meaning. | Refinement or simulation proofs for the translations and primitives, with explicit runtime, toolchain and hardware assumptions. |  
| External checking preserves the claim | Exported definitions, hypotheses, conclusion and proof correspond to the wax judgment being reported; unsupported constructs are not silently replaced by stronger assumptions. | Explicit export and independent checking expose disagreements between implementations. | A faithful-translation theorem, or independently justified correspondence for the checked fragment, together with the external checker's accepted proof and axiom report. |  

If the first three assumptions fail, an accepted derivation can lack its intended meaning. If dependency reporting  
fails, a true conditional result can be presented with conditions missing. If reuse fails, a valid producer result  
can be applied to the wrong statement or definitions. If execution fails, a logical theorem can remain valid while  
the running program violates it. If export correspondence fails, the external checker can correctly prove the wrong  
claim. These are different failures and require different evidence.  

### Proven rows  

Theorems about wax's own source, in [language/](language), as [the plan](../../notes/language-proof.md) orders them.  
**Proven** is about the definitions `wax verify --lean` exports from the source; **model** would be about a copy.  

| Row | State | Theorem | Rests on |  
|---|---|---|---|  
| A level found always or never zero is so for every value of its parameters | proven | `isZero_sound`, `neverZero_sound` | Lean's axioms |  
| Simplifying a level keeps its value | proven | `simplified_value` | the same |  
| The level of a function type is the imax of its domain's and its result's | proven | `imaxLevel_value` | the same |  
| A level the comparison of simplified levels finds at most another, once no parameter decides an Imax, is so for every value of its parameters | proven | `lastStep_sound` | Lean's axioms. `Fail` occurs in the exported `??` and is never reached |  
| `level_at_most` answers yes only where the first level is at most the second for all values of the parameters, `levels_equal` only where both are equal | proven on assumptions | `levelAtMost_sound`, `levelsEqual_sound` | as `lastStep_sound`; the item at place 1 of a list is its first (`FirstItem`); a run that answers yes is its body unfolded to some depth (`EndingRuns`) |  
| The item at place 1 of a list is its first | open, assumed by `levelAtMost_sound` | `FirstItem` | `#` on lists reads memory, so the export holds it by name only |  
| A run of a function calling itself that ends gives what its body gives, unfolded to some depth | open, assumed by `levelAtMost_sound` | `EndingRuns` | belongs to the compiler theorem: what the wasm of a call does |  
| What the kernel proves by a value of an empty type names that value | open | | `Fail`, a value of every type, is a row the kernel holds and `axioms of` names it: with `type below = int where it < it` and `small(n: int): below := n`, `small(n) < small(n)` rests on `Fail`. That no accepted declaration uses a `Fail` it does not name belongs to theorem 2 |  
| Where the guards of an int row hold, the machine's sum, difference, product, quotient, remainder and comparison are the exact ints' | proven of a model | `small_two`, `factors_size`, `sum_exact`, `difference_exact`, `product_exact`, `quotient_exact`, `remainder_exact` | Lean's axioms. `wax/proofs/language/words.lean` writes the guards' words as the emitter does (`not_small`, `large_factors`); the check of a module's own instructions ties them to it |  
| A counted loop runs once for each place up to its count | false past the small ints | | a known difference between compiler and language: the emitted loop compares machine words, so a count below -2^62 runs rounds where it means none, `for i in 1 to n { … }` with `n = 0 - 2 ^ 70`. The compiler theorem says nothing of a run that comes to such a loop |  
| The kernel's sum, difference, product, quotient, remainder and comparisons of ints are the integers' own | proven | `add_is`, `subtract_is`, `multiply_is`, `divide_is`, `remainder_is`, `below_is`, `equal_is` | Lean's axioms |  
| The forms the compiler makes of `factorial` run, for every int, to the value of the kernel's own `factorial` | proven | `factorial_runs` | Lean's axioms. The forms are the program as `wax/prove/forms_exported.wax` prints it, their meaning is `Runs` in `forms.lean`; that the export prints what the emitter takes is read, not proven. `factorial` covers the forms number, name, choose, call and prim; block, set, loop, count, give and leave have a meaning, but no example with a proof |  
| The kernel's `placed_all`, compiled, ends on every term and list of values with the term that has each value in its variable's place (the values as they are, `instantiated_all` lets closed ones in only); `bound_from` ends with the term in which each `Free` of the id, or each constant of it where asked, is the binder's variable | proven | `placed_all_is`, `bound_from_is` | Lean's axioms. About the forms the compiler makes of wax/kernel/terms.wax, as `factorial_runs`; `Term` in `kernel/trees.lean` is the calculus's term, `Held` says which objects of a run hold it, its kept hash, `loose`, `holds_free` and `holds_parameter` included. The objects there before stay as they were |  
| The kernel's `with_levels`, compiled, ends on every term with the term that has each level in its parameter's place, where there is a level for each name | proven | `with_levels_is` | as the row above |  
| The kernel's `instantiated`, `instantiated_all`, `after_arguments`, `abstracted` and `replaced_by`, compiled, put closed values for the variables of a body's binders, give what a function type is after its first arguments, make a free variable a binder's, and put a closed value for a free variable of a term without a loose one | proven | `instantiated_is`, `instantiated_all_is`, `after_arguments_is`, `abstracted_is`, `replaced_by_is` | as the row above. A value with a loose variable is refused by a raise, of which these say nothing |  
| A finished call of the emitted `placed_all`, `bound_from`, `same`, `with_levels`, `after_arguments` or `replaced_by` gives what the rows about their forms say, in a store that holds every object as it was, or the machine had no room for a value; `level_same` answers for all levels | proven on assumptions | `placed_all_in_wasm` and its siblings in `wasm/terms.lean`, `new_in_wasm` | as `compiles_carries` and `terms_serve`. Together they take records, `match` over cases, and the reading and making of lists down to a finished run of wasm |  
| The kernel's comparison `same`, compiled, ends on every two terms without a raise, and its yes means that both are one term, the names of binders and constants aside | proven | `same_is` | as the row above. Two projections count as one term where their structures have one id: the structure's levels are no part of the term, for `type_of` reads them off the value's type |  
| A finished `type_of`, compiled, gives a type the kernel's rules give the term, and a finished `equal` that answers yes is of two terms the rules make equal, however deep they go and whatever they keep on the way, by the variables alone that were supposed before | proven on assumptions | `type_of_right`, `equal_right` | Lean's axioms. About the forms the compiler makes of wax/kernel/typing.wax, as `placed_all_is`; the rules are `Typed` and `Equal` of `checker/rules.lean`, one constructor each; where a step goes over a term in between, that names only variables its ends reach (`Reached`). Assumed: what is declared is whole (`World.Whole`: no variable of its own, as many levels at a constant as its declaration has), and a check starts from an environment that tells of the declared world, with nothing wrong in its caches (`Stands`), and in a program that has read each constant the kernel keeps from its first read on, such as `PROP`, before (`Constants`). A run that raises or never ends says nothing |  
| `added`, compiled, puts a checked declaration that is no inductive type under a new id, or in the place of a promise of the same type, and changes nothing else that was declared | proven on assumptions | `added_is` | as the row above; assumed is that each part of the environment stands apart from the others and says what the world does (`Enrolled`) |  
| A finished `declared`, compiled, lets in only what the rules license: the declaration's type is a type, a law's a proposition, the value offered has that type; the world with it is as whole as before; a name `promise`d is let in the same way as an axiom, and only that one waits for its declaration | proven on assumptions | `declared_right`, `promise_right` | as the two rows above, for the declarations checked by themselves (an axiom, a row, a definition, a law, an opaque value) where no certificate vouches; a rule that a declaration of a block stands for is not said. No variable is supposed: what a check supposes on its way is left out of its judgements again (`Licensed.unsupposed`) |  
| A finished `inductive_declared`, compiled, lets in types declared together only where the rules license them: each header and each case is a type, a case gives its own type of the block at the block's parameters, its fields lie in no higher universe than the block and hold the block's types only where they are strictly positive, types inside containers included; and the recursor that goes in with each type has the type and the rules that block gives it | proven on assumptions | `inductive_declared_goes` | as the rows above; the rules are `LicensedBlock` of `checker/blocks.lean` and `Making.Licenses` of `checker/recursing.lean`. Assumed too: the declared world is settled (`World.Settled`: whole, and nothing in it names what is not declared), its blocks' headers and cases have just the binders their counts say (`World.Counted`), and no promise waits for its declaration |  
| Every axiom the kernel is given is one the program wrote, or is named with what rests on it | open | | An assumption of every row here that speaks of what a program proves: the kernel believes the axioms it is given, so a false one proves anything. The elaborator hands it some by itself: the cases of enums it can make no block of (`cases_assumed` in `wax/core/analyze/inductives.wax`) and a type for each word nothing declares. No theorem here says that these are true, or that `axioms of` names them |  
| The world with a block's recursors in it is settled again, and every environment a program makes is one the rows above may start from; the quotients are let in only where the rules license them | open | | |  
| `text(int)` is the number's decimal digits | assumed | `int.text` in `forms.lean` | the checker's theorems take it by this meaning, where the kernel names a binder or says what it refuses; its emitted code is not proven |  
| Every finished run that wasm's specification allows has the outcome that the instructions' big-step rules give, for every instruction | proven | `ends_of_steps` | Lean's axioms; the specification is WasmPi's relation `Step`, and for a call of a host function, which it leaves out, `HostCall` |  
| Every finished call, from outside, of wasm code that stands for forms ends as the forms' meaning does, for every order of steps the specification allows: with its value, with an exception that carries the raised text, or with a trap where a division by 0 stops it; and the instances in its memory hold what the forms leave in them. Loops, counted loops, `break`, `continue`, early returns, tail calls, `match`, enum cases and the making, reading and writing of a class's instances, the making, reading, growing, writing and cutting of lists, function values with the variables they keep, optional values, variables every function shares, constants kept from their first read on, a machine's 64-bit words and their operations, and the making of texts and the reading of their bytes are included. `compiled_whole` says the same of the program on a machine: it answers as the unbounded meaning does, or the machine had no room for a value | proven on assumptions | `compiled_right`, `compiled_whole` | Lean's axioms; the wasm is the one of the row above; `Heap`: a word stands for a whole number, equal numbers have one word; `Heap.Serves`: each slow word of the int rows does its operation wherever the result is a word's or one of the ints the machine is said to keep, with less than 2^30 bits (not asked of a run whose int rows all are done by the machine's own instructions, as the library's own big ints are meant to run), the globals hold the program's texts and its cases of written parts, the raising function raises, the comparing one compares texts and the joining one joins them, and the structs of the module's cases and classes have the fields its tables say, no class sharing its struct's type with a case. It says nothing of a byte read outside of its text or a shared variable read before it has a value. It says nothing of a call that does not end, nor of one of 2^62 steps and more, for a counted loop counts in a machine word (146 years at a step a nanosecond), nor of one that comes to a loop with a count below -2^62, to an int of 2^30 bits or more to a list of 2^30 items or more or to a joined text of 2^32 bytes or more, nor of one that wasmtime stops because its stack or memory is full: the specification has no such step |  
| Code the checker accepts stands for its forms | proven on assumptions | `compiles_carries` | as `compiled_right`; the functions stand in the store as the module declares them (`Installed`). The checker knows numbers, truths, names, `let`, `if`, blocks, `while`, `break`, `continue`, `return`, the int rows with `÷`, `%`, the shifts, `and`, `or` and `xor`, the machine's own operations on 64-bit words, `==`, `!=`, calls, raises of a constant text, texts, their comparison and their joining, enum cases, `match` over cases, literals and names, classes, lists and their slices, function values, optional values, the program's own variables, constants, texts among them, kept in a global, values no one takes, the bytes of a text and counted loops, not whether two texts are the one array, the writing of a text's bytes, `try` or the copy of a whole text; the memory a program shares with its host and the calls of `fd_write` and `proc_exit` it knows. No two cases have one tag, nor two classes; it checks both |  
| A finished call of the emitted `factorial` gives the kernel's own `factorial` of every int where the factorials on the way are a word's or among the ints the machine is said to keep, with less than 2^30 bits | proven on assumptions | `factorial_in_wasm` | as `compiles_carries`. The code is `factorial.mod.wasm`, the program and what it reaches of the library in one module, as `wax build --wasm` leaves it and WasmPi's reader reads it; `factorial.wasm`, which ships, is that module after wasm-merge and Binaryen, both trusted |  
| The emitted code of functions with loops, counted loops, `break`, `continue` and early returns is what their forms compile to | proven for this program's own functions | `loops_compile` | as `compiles_carries`; the program is `wax/proofs/language/loops.wax` |  
| The slow words of the int rows (sum, difference, product, quotient, remainder and the four comparisons) do their operations where the result is a word's or one of the ints the machine is said to keep (`Room.machine`): they are wax of the same module, and a finished run of their emitted code gives the exact result's word and changes nothing the program has | proven on assumptions | `slow_is`, `carried_does` | Lean's axioms; `Installed`, and the types and globals the module is said to have (`Half`). Fewer than 2^29 ints are kept, each with at most 2^28 limbs once scaled by 10^18 (`Allowed`). Bit operations and shifts past a word are unsaid: a program that comes to one has no meaning here (`keeps`) |  
| A loaded module's own store does what is asked of a heap: a word stands for one whole number and equal numbers have one word, each text, case and constant is at its global, a new struct or a changed field disturbs no word or text, a refusal raises its text. For the kernel's module the runtime's functions compile as their forms, and each slow word of the program is one of them | proven on assumptions | `program_serves`, `terms_serve`, `terms_answered`, `runtime_compiles`; the heap is `Layout.heap` | as `slow_is`, and that the code of the module's `equal` reads as its forms (`Layout.Compares`), which `compares` computes for the kernel's module |  
| Each finished instantiation of the kernel's emitted module, given its two host functions, leaves one store, or traps as its table did not grow. In it each text, written case and function that is a value is at its global, the globals of program and runtime are apart, the types are the ones the module's places name, and its functions are the ones its forms compile to | proven for this module | `terms_loaded`, `begins`, `program_installed`, `loaded_serves` | Lean's axioms; at most the ints `Allowed` names are kept; that WasmPi's reader reads the module's bytes rightly. The module is the whole emitted file, and Lean's kernel computes the store its start leaves; the general theorems are `leaves_is` and `Begins.half` |  
| Each finished call of the function that runs the program's statements comes past the first of them, which make the runtime's variables, to a store in which the program's heap is ready, with nothing made and no big int kept, and ends as the forms of the other statements do from there | proven for this module | `statements_run`, `variables_number` | as `terms_loaded` |  
| Each finished call of the loaded module's `main`, the function a host starts, passes `yes`, `yes`, `no`, `yes`, `yes` and `yes` on to the host, each on its line, and ends without a value; or it traps, having passed on the first bytes of that and then ended the program, with status 141 where the reader is gone, else with status 1 after the first bytes of a message on the error output. So the program says what the kernel's definitions make of its questions, whatever the host answers | proven for this program and module | `main_says`, `statements_say`, `program_says` | as `statements_run`, and what `wax/proofs/language/host.lean` says of the host: open, see the next rows. `main` calls the function above inside a `try`; nothing is raised in this program, so what `main` does with a raised text is not part of it |  
| `print` of a text or a truth passes the bytes of its text and of a line's end on to the host, in as many writes as it takes, or ends the program after the first of them | proven of the forms | `prints`, `prints_answer` | Lean's axioms. The host may take fewer bytes than given, none, or say an error, at each write anew. The program's memory grows where it has to: a machine that refuses it memory is left out |  
| A call of `fd_write` passes on some first bytes of what its buffers name and says an error, 0 for none; where it says none, the count it leaves is how many; it changes nothing else in the program's memory. `proc_exit` ends the program. Neither calls back into it | open, assumed by `main_says` and by every theorem about emitted code | `World.write`, `HostCall` | WASI preview 1 as wasmtime keeps it. A theorem holds for every host that does so (`Hosted`), whatever it answers |  
| There is a host that does so: the one that takes every byte. By what the assumption says, a write leaves every byte of the program's memory but its count as it was | proven | `willing_answers`, `World.write_keeps` | Lean's axioms |  
| The machine never refuses a program the memory it asks for | open, assumed by `main_says` and by every theorem about emitted code | `Moves` | `memory.grow` may answer -1 by the specification; the emitted code goes on then, and traps where it writes past the memory's end; of such a run the theorems say nothing |  
| The module's emitted `equal` on two texts says yes exactly where their bytes are the same, and changes nothing the program has | proven for this module | `equates`, `comparing_is`, `compares` | Lean's axioms; runs of less than 2^62 steps. Its first line, which asks the machine whether both are one struct, is read as instructions, the rest as forms |  
| The module's emitted `joined` on two texts gives a text that has the bytes of the first and then those of the second, or the other text itself where one has none, and changes nothing the program has | proven for this module | `joins`, `copying_ends` | Lean's axioms; the two have less than 2^32 bytes together, for no array has more items. Its code and that of `bytes_copied`, which it calls, are read as instructions |  
| The emitted code of functions that join texts is what their forms compile to | proven for this program's own functions | `sentences_compile` | as `compiles_carries`; the program is `wax/proofs/language/sentences.wax` |  
| A finished call of the kernel's emitted `level_same` answers whether two levels are one, for all levels | proven on assumptions | `level_same_in_wasm` | as `compiles_carries`; the kernel's own source in wax/kernel/terms.wax, compiled for this test, not the module that ships |  
| The emitted code of functions that match an enum's cases, literals and cases inside cases, and build new ones, is what their forms compile to | proven for this program's own functions | `cases_compile` | as `compiles_carries`; the program is `wax/proofs/language/cases.wax` |  
| A finished call of the emitted `deposit` adds the amount to that account's balance, gives the new balance and leaves every other object as it was, where the new balance is a word's or one of the ints the machine is said to keep | proven on assumptions | `deposit_in_wasm` | as `compiles_carries`; the program is `wax/proofs/language/accounts.wax`. An instance's fields are evaluated in the class's order, and the checker takes no other |  
| A finished call of the kernel's emitted `placed_all` gives the term that has each value in its variable's place, one of `bound_from` the term whose `Free`s of the id are the binder's variable, or the machine had no room for a value; the objects there before stay as they were | proven on assumptions | `placed_all_in_wasm`, `bound_from_in_wasm` | as `level_same_in_wasm` and `placed_all_is` |  
| Where a finished call of the kernel's emitted `same` says yes, the two terms are one, or the machine had no room for a value; a no is not said to be right | proven on assumptions | `same_in_wasm` | as `level_same_in_wasm` and `same_is` |  
| The kernel's forms that make, add, subtract, multiply and compare numbers of any size (`magnitude`, `sum`, `difference`, `product`, `compared` of `wax/kernel/magnitude.wax`) give the exact number, in a new object, and leave the objects there before as they were; each int row they come to is one instruction of the machine, none is left to the slow words | proven | `magnitude_is`, `sum_is`, `difference_is`, `product_is`, `sizes_compared` | Lean's axioms; the numbers have at most 2^28 limbs of nine digits (`Fits`), a difference takes no more than there is, `magnitude` an int of a machine word. Nothing is shown of `raised` and `digits` |  
| The kernel's long division (`divided`) gives the exact quotient and rest, and the big ints of `wax/types/big.wax` add, multiply, divide toward zero and compare as the ints they are; `big` gives the sign and size of an int, small or kept | proven | `divided_is`, `added_is`, `multiplied_is`, `truncated_is`, `order_is`, `big_is` | Lean's axioms; the divisor is not 0, and the scaled numbers have at most 2^28 limbs |  
| `int_of` gives the int of a sign and a size: its own word where it is small, else the place of the one kept big int equal to it, which is added where there is none; all it kept before stays, and it writes nothing but its own lists | proven | `int_of_is`, the lists' invariant `Keeping` | Lean's axioms; the size has at most 2^28 limbs, and fewer than 2^29 big ints are kept |  
| The words that do the int operations past the machine's own (`carried_sum`, `carried_difference`, `carried_product`, `carried_quotient`, `carried_remainder` and the four comparisons) give, for ints small or kept, the exact result's word; they keep at most that one big int more and change no global variable but the lists' own constants | proven of the forms | `carried_sum_is` and its eight siblings | Lean's axioms; the sizes, scaled for a division by up to 10^18, have at most 2^28 limbs, and fewer than 2^29 big ints are kept. Nothing is shown of the bit operations and shifts past a word |  
| The emitted code of functions that share a variable, keep an object from its first read on and read a text's bytes is what their forms compile to | proven for this program's own functions | `shared_compile` | as `compiles_carries`; the program is `wax/proofs/language/shared.wax` |  
| The emitted code of functions that make, read, grow and write lists is what their forms compile to | proven for this program's own functions | `squares_compile` | as `compiles_carries`; the program is `wax/proofs/language/squares.wax` |  
| A function whose code throws its text twice raises that text; the raising function of a built module is such a one | proven on assumptions | `raises_text`, `loops_raise` | Lean's axioms; the module's tag takes two values; what a word or a text stands for does not depend on the exceptions kept |  

## How to use conditional proofs  

An acceptance argument can be split into two contracts: accepted input supplies a checked judgment, and a checked  
judgment supplies the intended conclusion. Composing those contracts is a small logical derivation. Establishing  
either contract for the actual parser, checker or import path is a separate implementation obligation.  

Likewise, two transformations preserving a stated invariant preserve it when composed. This gives a useful shape  
for a compiler argument without assuming that any particular pass already has a preservation proof. Stronger  
assumptions can replace weaker ones when an explicit implication connects them.  

Certificate reuse has the same structure. A trusted-origin claim and a current-applicability claim are inputs to  
the reuse argument; neither is manufactured by calling the result a certificate. An accepted conclusion remains  
conditional on both claims and on the producer's logical assumptions.  

## The checked supplement  

[soundness.lean](soundness.lean) is a small, independently checked library in namespace `Wax.Soundness`.  
It uses Lean's core logic, without additional packages, new axioms or unfinished proofs.  

| Theorem | What follows from its explicit premises |  
|---|---|  
| `implication_chain` | Two implications compose. This also lets a stronger hypothesis replace a weaker one. |  
| `acceptance_sound` | If acceptance supplies a checked proposition, and every checked proposition holds, every accepted proposition holds. |  
| `soundness_excludes_false` | A predicate satisfying that reflection contract cannot accept `False`. |  
| `stage_preservation` | Two transformations preserving their respective predicates preserve the composed predicate across the composed transformation. |  
| `certificate_reuse` | Trusted origin and applicability supply a checked statement under the producer contract; the checker's contract then supplies its meaning. |  

These are conditional proof schemas. Their premises are universally quantified arguments, not global axioms. An  
empty logical-axiom report therefore does not remove their premises. In particular, `accepts` is an abstract  
predicate over Lean propositions, not the implementation of wax's checker. `stage_preservation` does not identify  
any actual compiler pass, and `certificate_reuse` does not implement signature or dependency checking. Connecting  
those parameters to wax is exactly the work named in the ledger.  

[The outcome test](../../test/wax/test_soundness.sh) checks the source with Lean and requires an empty `#print axioms`  
report for each of the five theorems. This is evidence for the schemas, not for the ledger's implementation claims.  

### The Wax proof boundary  

The existing Wax example below is a recorded failing outcome in `test/wax/test_theory_verify.wax`:  

```wax
law self_implies(p: Prop): p implies p := h => h
```

The current verifier refuses its lambda proof, reporting that a law's proof is `refl`, its statement computed, or  
`by` the laws it follows from. The companion verifier with the current tree reproduces the refusal; using the  
installed seed is not the sole cause. Generic Wax versions of these schemas are therefore blocked. The Lean file  
is an explicitly separate supplement, not evidence that wax accepts these proofs. The reproduction and checker  
artifact are recorded on the `soundness-dossier` task; the existing test retains the desired Wax behavior.  

## Independent checking, without a proof project on the critical path  

For each ledger row, keep the exact statement, its definitions, its dependencies and the relevant implementation  
boundary together. A future Lean development can discharge one row at a time. The theorem it proves should match  
that statement, rather than a convenient model with the difficult side conditions omitted.  

Declaring the same belief as a Lean `axiom` only transfers the assumption. Replacing it with a proof establishes it  
relative to the assumptions of that proof. A successful export check similarly establishes one exported result; it  
does not prove the soundness of every wax rule or the fidelity of every future export. Lean's `#print axioms` makes  
the remaining logical dependencies visible; it is not an audit of the compiler, operating system or hardware.  

The immediate work is to keep the interfaces precise, check useful local derivations, preserve axiom provenance,  
and test the implementation at those boundaries. A complete formal metatheory is an independent body of work, not  
a prerequisite for each language or library improvement.  
