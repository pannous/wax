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
3. **Compiler.** `Checks p w → ∀ b, WasmDoes w b → b = exhausted ∨ Means p b`.  
   `p` is the program's forms as the emitter gets them, `w` the module's own bytes read by Lean, and `Checks` a  
   validator written and proven in Lean. `b` is what a run shows: its value, its output, its raised error, that it does  
   not end, or that wasm's stack or heap ran out.  

Theorems 1 and 2 give: what `wax verify` calls Proved, resting on no axiom, is true. All three give: it is true of the  
running program, and of the running `wax verify` once its own module passes `Checks`.  

`Checks` takes a program and its module, not the emitter: it accepts any order of functions, any helper and any guard  
left out that it can justify, and names the function it refuses. So the theorem speaks of the bytes that run, whatever  
compiler wrote them, and holds for the modules checked. That the emitter's every module passes is a theorem of its  
own, over the emitter's forms.  

A finished run is taken apart instruction by instruction (`runs.lean`, `instructions.lean`), jump-free  
code is computed (`straight.lean`), the rows of int arithmetic follow (`guards.lean`, `calls.lean`, `rows.lean`).  
`standing.lean` says which wasm value stands for which value of the forms: an instance is an object by its place, the  
forms' k-th object being the store's k-th struct of a class's type. `patterns.lean` tests and opens a match's patterns,  
`sieves.lean` those that ask for a list's items or look inside wrappers,  
`records.lean` makes structs and writes their fields, `arrays.lean`, `spans.lean` and `helpers.lean` do the lists (a list  
is a span of a shared array), `slices.lean` cuts them, `closures.lean` makes and opens function values, `texts.lean`  
makes texts and reads their bytes, `bits.lean` the shifts and bit operations, and `compiled.lean` says which code stands for which form. A proof by the height of the run closes the circle of calls  
(`sound.lean`), `checks.lean` is the validator and `decoded.lean` applies it to a module's bytes; all in  
`wax/proofs/language/wasm/`.  

One store holds two halves: the program's objects and the runtime's, which keeps the ints past a word. Each half has  
its own globals and constants, and what one does the other does not see. `layout.lean` is a store with two such halves,  
`runtime.lean` gives the runtime's proven code as the program's slow words, `equality.lean` and `equating.lean` its  
comparison of texts, `copying.lean` and `joining.lean` the joining of two, and `loaded.lean` joins all to a real  
module's places. What a half asks of the store it begins with is `Half`.  

A real module is shown to leave such a store by running its start inside Lean. `types.lean` gives each type a module  
writes its meaning after loading, `starting.lean` computes what an instantiation and the start leave and proves that  
every finished run leaves just that, `shaping.lean` and `started.lean` turn equations about that store into what a heap  
asks, `halves.lean` does it for both halves and takes the run past the statements that make the runtime's variables.  
`whole_module.lean` reads a module file whole, and `program_loaded.lean` has the equations of the kernel's module, each computed by  
Lean's kernel; every place and type in it is read off the module, none is written down. A case with written parts, `Parameter("u")`,  
is made once by the start: `started.lean` says of its texts what it says of the module's own.  

What a program shows is what it passes on to its host. `host.lean` says what a write and an exit do to the memory the  
two share and to the list of what was seen; the forms' meaning and the wasm's steps both use it, so neither side has a  
host of its own. WasmPi's `Step` has no rule for a call of a host function: `hosted.lean` adds the two, and keeps what  
was seen in the store as data segments of its own. `memory.lean` and `crossing.lean` prove the instructions that read,  
write and grow that memory, `held.lean` the check that a list of bytes fits. `written.lean`, `printing.lean` and  
`saying.lean` follow `print` through its forms, `printed.lean` a program's statements, and `program.lean` puts that  
together with the emitted code: what the program says, said of its bytes. `wrapped.lean` takes it out through the functions  
that only call or try it, up to the module's `main`.  

The checker's own proof is `wax/proofs/language/checker/`, about the forms of wax/kernel/typing.wax. `rules.lean` says the  
rules: a term becomes another forwards only (`Becomes`), and two terms are equal where both become one. `growing.lean`  
says that one more declaration keeps every judgement, `history.lean` how a world comes of the empty one, step by step,  
and which promises wait at each step: only a promise is ever replaced. `followed.lean` follows a program of which only the  
runs that give a value count: a refusal or an endless run is let go, and a function that calls itself is assumed right  
of the calls inside (`whenever.lean`). What the checker keeps between two calls is in `checking.lean`, its environment in  
`tells.lean` and `stands.lean`: a kept answer was good when it was put in, and what is new makes no old answer wrong. Then  
one file for each step: a term computed to its head (`unfolding`, `iota`, `making`, `expanding`, `opening`), two terms compared  
(`definitional`, `shapes`, `equalled`), a term typed (`concluding`, `stating`, `fielding`, `spelling`, `walking`, `judging`). `tying.lean`  
and `knotted.lean` close the circle of the three by the depth of the calls. `enrolled.lean`, `enrolling.lean` and  
`admitting.lean` are about the environment itself, which a declaration changes, and `licensing.lean` puts both together: what  
`declared` lets in is licensed by the rules.  

Types declared together go in by `inductive_declared` (`inductive_declared.lean`). `blocks.lean` says when a block is  
licensed, `recursing.lean` when a recursor of it is. The files follow the kernel: a header and a case gone into  
(`entering_blocks`, `headers`, `cased`, `positive`), a type inside a container added to the block (`unnesting`, `unwinding`,  
`restating`), the recursors made from what was found (`making_all`, `motives`, `minors`, `rules_told`, `recursors_licensed`), and  
both sets of declarations let in under the ids they were given (`given_ids`, `together`). `belonging.lean` shows the world  
with the block in it as whole as before. A call finds its function among the program's by its place (`found.lean`).  

The laws the kernel makes itself are made by hundreds of small functions that only put terms together. `typing.lean` gives  
forms a type: what a function takes and gives, an environment, a term, a list of names. A typed function that calls only  
typed ones keeps what is good of a state (`typed_sound.lean`), and `derived.lean` finds and proves the types of all functions a  
root reaches. A function that touches the checker's own objects is a door: its promise is proven by hand (`doors`,  
`environment_doors`, `checker_doors`). So `logic_made.lean` has equality and truth, with their laws, let in by licensed steps  
alone, without following how each law is put together: a wrong law would be refused.  

## How a theorem is tied to the source  

- **Pure functions**: `wax verify --lean` writes them as Lean definitions, and the theorem is about those. The proof  
  names them by their wax signature (`names.lean`), so moving a line changes nothing, and a changed rule fails the  
  test (`test/wax/test_language_proof.sh`, the checker's `test/wax/test_checker_proof.sh`). Each of the two builds its modules with  
  two compilers at once, so the suite runs the two one at a time (`# one at a time: lean` at their heads).  
- **Functions with effects**: `type_of`, `equal` and the emitter keep caches, raise and loop, so the export holds  
  their names only. They need `Runs`, the meaning of the forms of wax/kernel/forms.wax as Lean data, and an export of  
  a function's forms. That is the `Means` of theorem 3 too: one meaning serves both. It is an evaluator given a depth,  
  whose outcome is a value, a raise, stuck or out of depth, over a state with a heap, so it is run against real runs.  
  For the kernel's functions on terms `keys.lean` finds a function of the exported program by its signature,  
  `forms_meet.lean` computes what a body does down to its calls, `kernel/ranges.lean` has the rule for loops and  
  `kernel/rounds.lean` takes a counted loop a round at a time. `trees.lean` says which objects are a term, `placed.lean`,  
  `leveled.lean` and `opened.lean` what the functions on terms make of it.  
- **Both ways at once**: a pure function has a Lean definition and forms. A bridge, `Runs f args v → v = f args`, joins  
  them, so what is proven of the definition holds for the run; it is what `EndingRuns` of `levels.lean` assumes.  
  `wax/proofs/language/laws/` makes it by itself for functions over ints, truths, texts and enums (`agrees.lean`):  
  `shows "Tree"` says which value of the running program is which of the kernel's, `agree "mirrored (Tree) -> Tree"` proves  
  the bridge of one function, those it calls before it. It walks the body, splits where a pattern or a condition waits,  
  and leaves an equation of two terms that `by_definition` computes to one. The run may fail or go on for ever: only a  
  value counts. Then a law the program states and the kernel proves is a law of the runs and of the emitted code  
  (`laws_in_wasm.lean`, `test/wax/test_laws_proof.sh`).  
- The theorems about emitted wasm are about the module with its library inside (`wax build --wasm --whole-library`),  
  made by the same compiler from the same source as types.wasm. What a program's module and types.wasm do together is  
  not yet proven.  
- An int is unbounded: a small one an i64, any other a big int through the library's words, which are wax of the same  
  module and proven to keep their contract (`runtime.lean`). The contract covers results a word has and a finite list of larger ints that the  
  machine is said to keep, each of less than 2^30 bits, for no memory holds every int:  
  `Program.within` is the program on such a machine, where any other int or a longer list leaves the run unsaid. Without that  
  bound no module satisfies the contract, and a theorem resting on it would say nothing.  
- A machine's word of 64 bits (`i64.mul` and its siblings) may be the word of no int, for an int's word has 63. The  
  meaning has a value for it, `bare`: word operations take it, and an operation on ints given one says nothing.  
- Where only a Lean copy of an algorithm is proven, its name and its ledger row say **model**.  

## What is assumed  

Beside Lean's three axioms:  

| assumption | reason |  
|---|---|  
| there are as many inaccessible cardinals as wax has universes | no system proves its own consistency; it is MetaLean's one axiom, `Cardinal.exists_inaccessibles`, and only theorem 1 rests on it |  
| wasm runs as its specification says, garbage collection and exceptions included: the rules are WasmPi's relation `Step`, and wasmtime keeps to them, or stops because its stack or memory is full | the bottom of the proof; nothing is said of assembly or the processor |  
| task switching runs as its proposal says | the bottom of the proof; `Step` has no rule for it, so its rules are written here |  
| wasm-merge and Binaryen keep what a module does | `Checks` reads each module as the emitter writes it; the program that ships is these modules joined and optimized |  
| each host operation does what its row declares: `host.lean` writes it down for `fd_write` and `proc_exit`, and every host that keeps to it is covered, one that takes part of a write or says an error included | the bottom of the proof; `a_host.lean` has a host that keeps to it |  
| the machine gives a program the memory it asks for | the runs in which `memory.grow` is refused are left out |  
| a wax text is a Lean String, equal and joined as Lean's are | the export writes it so; the kernel computes these two operations only |  
| `Fail` stands in no statement and no proof | the kernel holds `Fail : (A : Sort u) → A` as a row that `axioms of` names, so an environment with it is no `Declared` one of theorem 1 |  
| a signed certificate's proof was checked, effects included | the trust model of wiki/proof.md |  

The kernel's constants that are kept once made (`ONE`, `PROP` …) need not be made before a check begins: `run_like` in  
`checker/kept_constants.lean` says of any program that a run which makes such a constant at its first read ends as one that  
had it from the start, with its objects at other places. The checker's theorems speak of the second run, `checker/program_start.lean`  
carries them to the first. The same theorem serves every later claim that an object's place does not matter.  

A kept answer of the checker may come from under a binder, beside variables supposed there. A judgement needs none of them  
but those its terms reach: named in them, or in the type of a reached one (`Typed.alone`, `Equal.alone` in  
`checker/reaching.lean`), so one about terms without a variable needs none (`Typed.unsupposed`). A model alone does not  
give it, for a supposed variable's type may be empty. Therefore each rule with a term in between its ends says that this  
term reaches nothing new, and each thing the checker computes or infers is proven to keep to it.  

A count has one literal, and the kernel refuses every other spelling (`numeral_rule`; the proof found that it must: with -1  
or an empty Large as a count, `n + 0 = n` and what the literals compute to contradict each other). So a term from a file's  
bytes may hold any literal: `declared` judges what an imported module carries. What a certificates file lets in  
unchecked (`certified`) rests on its signature. `wax/proofs/language/examples/literals.wax` asks the kernel.  

## What is reused  

Each is pinned to a commit and counts only after its own `#print axioms` was read here. What needs Mathlib is built and  
checked in the cloud, never on the Mac; the theorems tied to exported source need Lean's core library only.  

| source | for |  
|---|---|  
| [MetaLean](https://github.com/intgrah/metalean), Apache-2.0 | theorem 1: Lean's rules with nested inductives, quotients and eta, a set model, `consistency`; its one axiom is the inaccessible cardinals |  
| [Con-Leche](https://github.com/leanprover/con-leche), Apache-2.0 | theorem 1 by another way: an accepted export has a set model and no proof of False |  
| WasmPi, MIT, [the artifact of its paper](https://doi.org/10.5281/zenodo.24356427), md5 57394e91fad80b2a6088158e551bbc29, Lean 4.34.1 without Mathlib | theorem 3: the semantics of wasm 3.0, garbage collection, exceptions, tail calls and several memories included; its interpreter passes the 65,290 commands of the official suite's 258 files. Its reader of bytes and its instantiation are not proven, and it has no host functions |  
| [Silmaril](https://github.com/hiloopai/silmaril-lean), MIT | read for host functions and type soundness |  
| [Iris-WasmFX](https://github.com/logsem/iris-wasmfx), MIT | read for task switching, which no Lean semantics has |  

wax's kernel differs from Lean's in: numerals of any size, arithmetic switched on by theorems, texts opened into a  
library function, projections only out of types that do not hold themselves, rows, and promises. Each difference is a  
lemma of its own on top of the reused rules.  

## The order  

1. Universe levels: value kept by simplification, `level_at_most`, `levels_equal`.  
2. The smallest whole slice: numbers, `let`, `if` and calls of functions, through all three theorems down to wasm, on  
   one real recursive function: the wasm semantics chosen by reading its module, its forms exported and run, `Checks`  
   and its proof, the bridge to its definition.  
3. The kernel rule by rule: terms and substitution, `compute`, `equal`, `type_of`, declarations, inductives, quotients,  
   numbers. Beside it the differences from Lean's rules, for theorem 1.  
4. `Checks` form by form: records and lists, `match`, `try`, loops, function values, then tasks, until the module of  
   `wax verify` passes. Whether Lean's kernel can evaluate it there is measured first; compiled evaluation is disclosed.  
   Its forms (`forms_exported.wax` on `wax/prove/verify.wax`) are about 14,600 functions of 7 MB beside 2.7 MB of packed  
   library text, which is no UTF-8 and needs a literal of bytes. No task is in them. Patterns that take a list  
   apart or look for a `Node`'s case inside its `Meta` wrappers are sieves (`sieves.lean`).  
   An operation without a meaning in the forms (floats, the host's files and clock, a cast to a type other than `int`,  
   a function's name) ends every run the theorem speaks of: nothing is said from there on, so `Checks` takes whatever  
   code follows it (`silent.lean`, `Compiled.fell`). A function that reaches one is read, and its claim ends there.  
   A value of any type stands as nothing, a boxed int or a reference (`Ty.any`). A list that is only read may be a  
   `list<T>` where a `list<T?>` is asked for, which share one emitted function (`Ty.seen`); which lists the program  
   writes, and so own their items' type, is found over the whole program and checked at each use. `same_object` is  
   answered for objects, by their places; of two values of an enum it says nothing, for the forms know no place of theirs.  
   A form the exporter has no word for (`Form.other`: an array of bytes, a class as a value) and a text whose bytes are no  
   characters are exported as such, by name, and end what is said in the same way.  
   Two linked modules bring twins: two enums, two maps, two copies of one function or one lambda, and a host's function taken  
   in twice. Each use is read with the twin that its code names: a table's place says for which kind of function it is,  
   and a constant's place which of the types it has there. The tables of places are guessed by compiled code  
   (`decoded.lean`) and checked at each use, so a wrong guess refuses a function and never lets one in.  
   A function whose code only calls another copy of itself is what that copy is. A constant's function may return early,  
   and a small constant stands in the code as what it computes to.  
   Of the tool's 15214 functions 12924 are read right. The other 2290 are of three kinds. 996 have no code of their own: most are  
   words of one line that the compiler writes out at each call, `#xs`, `xs.add(item)`, `x is missing`, the keys and the values of  
   a map. 13 have code that the reader refuses: `SMALL_FLOAT`, `root_asked`, four of `text(Node)`, four of `show(Node)`,  
   `hypotheses_split`, `program_module` and the lambda that shows a proved law. The remaining 1281 have code that fits and call,  
   by themselves or through others, one of those 13. The checker's eight entrances are read right, so all that they call is too  
   (`shipped_doors`).  
   Why the 13 are refused is open. `SMALL_FLOAT` keeps its value in two variables as every constant does, and is a float. The reader  
   that traces a refusal (each form beside the code it met) takes more than 30 minutes of processor time on the whole tool, so it  
   has to be given less: one function with what it calls.  
   Lean's kernel reads the tool in 384 parts of about ten seconds and 3.3 GB each (`tool_read.lean`). What keeps it so:  
   - it computes directly only a closed `X =?= true` with `X` on the left, so a proof is `Eq.refl X` with its wanted  
     type given as a hint (`computed.lean`);  
   - whatever is looked up in a module's tables goes through a tree by number, never along the list (`index.lean`);  
   - a text is a number whose cost grows with the square of its length: only the texts that the forms write are read;  
   - the parts stand in modules of their own, elaborated one after the other (`Elab.async false`).  
5. Lowering, the rewrite rules, typing and the reader, stage by stage.  

## What is hardest  

- The kernel's `equal` with its caches: a kept answer must stay true while the environment grows and is taken back.  
- That equal terms have equal types when `equal` compares projections without their structures.  
- Task switching together with garbage collection: nobody has published it.  
- The rewrite rules: a theorem has to hold for every rule a program may add, or say which rules it covers.  
