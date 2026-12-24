# Effects guide  

Timing and folding: [[charged]] · Related: [[pure]], [[evaluation]]  

## Model  
A function's effects are what it may do beyond computing a value: **State**, **Allocation**, **IO**, **FFI**,  
**Async**, **Unsafe**, **Div** (may not end), **Noncomputable** (cannot be computed), **Eval** and **Fail**. The compiler finds a function's effects itself, so  
they never need writing; `! Pure` or `! IO` beside a function's result type is a claim about them, which the compiler checks. FFI comes from the `use lib` or `import` that  
brings in the C functions. `effects of f` names them; a function with none is **Pure**.  
- **Fail**: the function can stop with an Error: `raise`/`throw`/`fail`/`panic`, `error "…"`, and `/`, `/!`, `÷`, `%`,  
  `rem`, `/=`, `%=` by a divisor that is not a nonzero literal, and library calls that answer with an Error. `try`  
  removes it; folding ignores it, and a proof refuses it.  
- Host words carry their effects: `print` and file or network access are IO, `exec` runs a process (IO). Functions of  
  a C library brought in with `use` are FFI, except the math library, which is Pure.  
- A function has the effects of everything it calls, recursion included; so do the function values written in it or given to it:  
  `xs.map(x => { print(x); x })` is IO, and `twice(loud, x)` has the effects of `loud`. Top-level code counts as a function of its  
  own, so defining an IO function is not IO; calling it is.  
- Seen in the body itself, beyond the calls:  
  - **State**: the `global` keyword, reading a main-level `global` that is not a parameter ([[charged]] §3), or a  
    write into a value the function did not make: `c.n += 1`, `xs#1 = 0` or `xs.add(1)` on what it is given is State,  
    while changing a list it made itself stays pure, `doubled(xs) := xs.map(x => x * 2)`  
    The write counts however the function reaches what it was given: through another name (`ys = xs; ys.add(1)`),  
    through a list or record it stored it in, through a function that gives it back, from a function value written in  
    the body (`xs.each(x => acc.add(x))`), or by handing it to a function that changes its argument. A list the  
    program made, like a `global` list, is the caller's too: giving it to such a function is State.  
  - **Div**: a `while` that may run, self-recursion that shrinks neither toward a guarded base case nor in a measure, or  
    mutual recursion.  
    A build proves no loop's or recursion's ending: every `while` of the program that may run and every self-recursion  
    is Div there, while the types library's loops are taken as ending (`print` stays IO), and a `! Pure` claim on such  
    a function is judged by `wax verify`. `wax verify` proves the ending: a self-recursion that shrinks toward a  
    guarded base case is Pure, a loop that counts toward a bound it does  
    not change ends, so `count_to(n) := { k = 0; while k < n { k = k + 1 }; k }` is Pure, and a loop whose variable is  
    not seen to step toward the bound stays Div, named: `while i < n { i += 0 }` ([[proof]]).  
    A call shrinks when its argument is a part of the given value (a field, a field of a field, an item of a list it holds reached through `map` or a lambda:  
    `1 + sum(map(t.children, size))`) or a natural divided by 2 or more under a guard (`bits(n ÷ 2)`); arguments that may  
    grow, as in `g(b, b ÷ 2)`, may not end  
  - **Eval**: running code given at run time (`interpret`)  
  - **Allocation**: a list `[a b]`, record `{name: a}` or text join `"hi " + n` written in the function: reported by  
    `effects of f`, but construction is [[pure]], so proofs, folding and memoization ignore it  
  - **Async**: starting, awaiting or controlling a task (`go`, `await`, `stop`, …), signals and channels ([[async]]): not pure  
- A function that returns nothing is never pure, even where none of these is found: it is called for what it does, so  
  its calls are never folded, memoized or dropped, and a proof refuses it.  
- A recursion ends where a measure falls at every call: by default the sum of the parameters' sizes (a number's own  
  value, a tree's nodes). `@decreasing(m)` before the function names another, any whole-number expression of the  
  parameters; where the measure is not seen to fall, the function is Div:  
  ```wax
  @decreasing(b)
  gcd(a: nat, b: nat): nat := if b == 0 then a else gcd(b, a % b)
  ```
- A function that may not end (Div) still runs, by its body as written; it proves nothing.  
- **Noncomputable**: a function resting on excluded middle or on choosing an x from an `exists`, or a bool over every  
  value of an infinite type (`for n: nat`), and everything that calls or is given one. Proofs use it; a run, folding,  
  an `if` or a `while` refuses it, naming what it rests on. `! Noncomputable` (also `! Classical`) claims it, `! Pure`  
  refuses it ([[decidability]]).  

## Effect handlers: `emit` and `on`  
A function can ask for a value instead of knowing it, with `emit`:  
```text
price(net) := net * (1 + emit tax_rate)
```
The program answers with `on <event> { answer }`:  
```wax
price(net) := net * (1 + emit tax_rate)
on tax_rate { 0.2 }
price 100     // 120
```
Every `emit tax_rate` gets the handler's value, 0.2, in every function, however deep the call; the code that asked  
goes on with it. An emit nobody handles does nothing and warns "no handler for event tax_rate". Used as a value, like in  
`price`, it has no value to compute with: without a handler that is a compile error, "no handler for event tax_rate:  
`emit tax_rate` gives no value to compute with; add on tax_rate {…}".  

The compiler knows what a function asks for: `effects of price` is `tax_rate`, and a function limited by `! IO` that  
emits an unhandled event is an error (a declared `! tax_rate` allows it).  

## State-from-global  
Reading a variable declared `global` at the main level (or reading a free variable after `global y` in the body) is **State**: shared state at call time ([[charged]] §3). Such a function is not Pure, so it is neither folded nor memoized.  

```wax
global y = 1
f() := y * 2
effects of f   // State
```
```wax
y = 3
def z(){ global y; y * y }
effects of z   // State
```
```wax
y = 1
f() := y * 2
effects of f   // Pure — y is a constant free variable, not global
```

A parameter that shadows a global does not count as a State read (`global y=1; f(y) := y*2` → Pure).  

## Folding  
[[charged]] §3 is the meaning; effects decide what the compiler may precompute:  

* **Pure** parts with known inputs may be folded, hoisted, or memoized. The compiler decides alone: there is **no**  
  user memoization syntax.  
* **Never precomputed:** anything with effects (I/O, `now`, `random`, mutation, task operations, Eval, **State** reads  
  of a reassigned or `global` variable) runs at every call, in order.  

## Limits  
`f(x): int ! IO := …` or `! IO, FFI` limits what f may do, and `! Pure` claims it does nothing but compute its value:  
`double(x): int ! Pure := x * 2`. A function without types, or with a type letter like `T`, is checked for every type it is called with: `smaller(a: T, b: T): T ! Pure := …`.  
The limit stands in the signature, beside the result type and before `:=`; a head  
with no result type takes it alone, `greet(name) ! IO := print(name)`. The effects are found either way; a claim is only checked.  
A function past its claim is an error naming the chain: "f is declared ! IO but has FFI via f → load → dlopen",  
"log_twice is declared ! Pure but has IO via log_twice → print".  
A proof (`refl`, `wax verify --strict`) refuses a function that is not pure, naming the chain the same way.  
`! IO` on a value that is no function (e.g. `answer := 42 ! IO`) is a loud "misplaced effect constraint" error.  

<!-- internals:  
(Code: `src/analyzer/effects.rs` · Tests: `tests/functions/test_effects.rs`, `tests/functions/test_precomputed.rs`, `tests/control/test_run_time_blocks.rs` · Design: DESIGN.md "Effects", "Effects as enforced capabilities")  
- Closed set `Effect { State, Allocation, IO, FFI, Async, Unsafe, Div, Eval, Fail }`, `Pure` = empty set.  
- **Fail**: the function can stop with an Error: `raise`/`throw`/`fail`/`panic`, `error "…"`, `/`, `%`, `rem`, `/=`, `%=`, `//` and `div`  
  by a divisor that is not a nonzero literal, and library or crate calls that answer with an Error (std adapters,  
  `foreign_call`). `try` removes it; a proof refuses it; folding ignores it. (not tracked yet: fields and casts)  
- Trusted signatures: `TRUSTED_EXTERNALS` (fetch/read/warning → Host/IO, print/puts/puti/putl/putf → Wasi/IO, fd_write → Wasi/IO+Unsafe, execute → Sql/IO, exec → Process/IO).  
  FFI functions declared by `import f from lib` / `use lib` get `FFI` (via `analyzer::extract_ffi_imports`), except libm which is Pure (capability Libm).  
  The host word `run_block` (run-time `!` / `interpret`) gets `Eval` (capability Host).  
- Resolution reuses `analyzer::extract_user_functions`; every symbol naming a user function or external  
  counts as a call. Nested definitions and `import`/`use` statements are skipped. Top-level code is the  
  pseudo-function `main`, so defining an IO function is not IO; calling it is.  
- Effects = union over callees, iterated to a fixpoint (recursion safe).  
- Inferred on the body itself (`own`), beyond callees:  
  - **State** — the `global` keyword, reading a main-level `global` that is not a parameter (State-from-global, [[charged]] §3), or a write into a value the function did not make: a write into a parameter's value passes the State to the caller that gives it what the caller holds, a write into a local bound to a literal or a new record stays inside  
  - **Div** — a `while` that may run, self-recursion that does not shrink a measure toward a guarded base case, or mutual recursion  
  - **Eval** — only via the `run_block` call (below)  
  - **Allocation** — a list `[a b]`, record `{name: a}` or text join `"hi " + n` written in the function: reported by `effects of f`, but construction is [[pure]], so proofs, folding and memoization ignore it  
  - **Async** — starting, awaiting or controlling a task (`go`, `await`, `stop`, …), signals and channels ([[async]]): not pure  
## Effect Eval (run-time `!`)  
A block known only at run time is compiled and run through the host import `run_block` ([[charged]] §5) (src/lowering/control/run_time_blocks.rs). That call carries effect **Eval**: the function and every caller are not [[pure]].  

```wax
f(xs) := interpret(xs#1)
effects of f   // Eval
```

Compile-time `!` of a constant block is inlined (no Eval). Run-time `!` / `interpret` of an unknown block is never folded or memoized.  
## Fold rules (as implemented)  
[[charged]] §3 is the meaning; effects decide what the compiler may precompute:  

* **Pure** (empty `EffectSet`) parts with known inputs may be folded, hoisted, or memoized. The compiler decides alone — there is **no** user memoization syntax.  
* **Never precomputed:** anything with effects (I/O, `now`, `random`, mutation, task operations, **run-time `!` / Eval**, **State** reads of a reassigned / `global` variable) runs at every call, in order.  
* Query check: `effects of f` reports `State` for a global reader and `Eval` for a function with run-time `!`; both stay out of the fold path (`tests/functions/test_precomputed.rs`).  

## API  
- `EffectReport::of(&node)` → `effects_of(name)`, `entry_effects()`, `needs(Capability)`, `call_chain(f, effect)`, `violations`.  
- `effects::effects_of(code, "f")` convenience.  
- Source query: last statement `effects of f` evaluates to `Pure`, `IO`, `Eval`, `State`, or `(IO FFI)`.  

## Constraints  
`f(x): int ! IO := …` / `f(x) ! IO, FFI := …`.  
Violation → `Error("effect violation at L:C: f is declared ! IO but performs FFI via f → load → dlopen")`.  
`! Effects` on a non-function (e.g. `answer := 42 ! IO`) is a loud "misplaced effect constraint" error.  
`without_constraints` strips them before emission.  
-->  
<!-- internals  
## Imports follow effects  
`WasmGcEmitter::emit_for_node` calls `derive_imports_from_effects`: WASI/host imports only if such a call  
resolves, FFI imports pruned to called functions (`use m; 3` imports nothing). Explicit `set_*_imports(true)`  
still wins. `eval_parsed` picks the linker from `emitter.imports(Capability)`. The old `code.contains("puts ")`  
heuristics are gone.  

Consequence: WASI no longer changes `main`'s type. `main` always returns a Node, WASI call results are boxed  
with `new_int`, `read_bytes_with_wasi` returns a Node (shared `val_to_node` in wasm_reader.rs).  
Before, `puts('ok')` (no space) silently skipped printing; now it really prints.  

## Known gaps / next  
- `puts x` / `puti x` where `x` is a *function parameter* panics "Undefined variable" (WASI emitter looks up  
  main's scope). Pre-existing, now reachable more often.  
- WASI output written with no trailing newline glues onto libtest's `test … ok` line, so test.sh can miss  
  such tests (e.g. test_list_index_after_puts passes but isn't counted).  
- Once `src/semantic/` exists: store `EffectSet` on `Expr`/`FunctionDecl`, spans from the IR, and let the  
  import manager emit per-function imports (fd_write only) instead of per-capability groups.  
-->  
