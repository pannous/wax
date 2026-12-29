# Charged and uncharged: when code runs  

[[Code]] is [[data]] that is charged: it carries code that fires later. This page is the specification of *when* an  
expression is evaluated. Where another page ([[evaluation]], [[assignment]], [[literal]], [[data]], [[code]],  
[[block]], [[full-evaluation]]) disagrees, this page wins.  

Goal: as general as lisp (code is data, data can be run, functions can take unevaluated arguments), and as foolproof  
as possible: the timing of every expression is visible where it is written, a typo never silently becomes data, and  
every surprising case is a loud diagnostic at the place where it was written.  

## Vocabulary  

Every page of this wiki uses these words in this sense:  

| word | meaning |  
|---|---|  
| **value** | the result of an evaluation: `x = 1+2` binds the value 3 |  
| **charged** | carries code that fires at every use or call: `f := e`, `def f …`, a function |  
| **uncharged** | inert until a call fires it: `x := {e}`, run by `x()` |  
| **[[block]]** | unevaluated code meant to run (`{statements}`, `code e`, a `block` parameter); its type is `block` |  
| **[[data]]** | unevaluated content never meant to run: a data file, `data e`, plain words |  
| **[[code]]** | what a program consists of; `code e` is a synonym of `block e` |  
| **[[closure]]** | a function value (lambda) together with the variables it reads |  
| **group** | `( … )`: evaluated on the spot |  
| **[[symbol]]** | a named value of an enum: `Color.red` |  
| **`x()` / `interpret x`** | run a block (once / fully, [[full-evaluation]]); `x!` only unwraps an [[optional]] |  
| **[[literal]]** | text taken literally: strings, templates, literal arguments (`import graphics`) |  

## 1. Default: programs are code, data files are data  

* A program (a `.wax` file run or compiled, the playground, `eval`) is **code**.  
* A data file (`wax data <file>`)<!-- parse_data, ParserOptions::data() --> is **data**: nothing is evaluated, `(cube 3)`  
  `[cube 3]` `{cube 3}` are lists, `print 3` is the symbol `print` and the number 3.  
* Inside a program, data is written explicitly (section 4).  
<!-- not yet: a script mode (the shell, [[REPL]]) may keep assignments symbolic as [[evaluation]] describes -->  

This is the main difference to lisp: lisp quotes data inside code; wasp needs to mark it only there, and a whole  
file of data needs no marking at all.  

### Unknown words  

One rule everywhere in code, brackets change nothing:  

* **A word on its own is the value it names;** a word nothing defines is refused, so write `"red"` or `Color.red`  
  (`{age: agee}` → "did you mean age?").  
* **A word applied to an argument, or called with empty parentheses, is an error:** `cube 3`, `cube(3)`, `cube()`, `[cube 3]` with `cube` undefined are the error  
  `undefined function: cube`. Write `data [cube 3]` for the data.  

## 2. Value, charged, uncharged  

| form | kind | evaluated | type of the name |  
|---|---|---|---|  
| `x = expr`, `x = {expr}` | **value** (neither charged nor uncharged) | **now**, once | the value's type `T` |  
| `f := expr`, `f x := expr` | **charged** (expression form) | on **every use** | a function `() → T` / `X → T` |  
| `def f(x): …`, `def f {…}`, `to f x: …`, `fun f(x){…}` | **charged** definition (*def = deferred*) | on **every call** | a function |  
| `x := {expr}` | **uncharged** | **never**, until `x()` | `block` |  

Charged means it carries code that fires later, at every use. Uncharged means an inert [[block]] that fires only when  
a call `x()` charges it. A value has already fired.  

`:=` and `def` share one timing: `:=` is the expression form, `def` the statement form. Both behave like Python's  
`def` (section 3). A `:=` without parameters is **always charged** : a *getter* that  
evaluates its expression at every use and reads the variables as they are then; assigning it afterwards (`z = 6`,  
`z += 1`) is an error that names the definition. Inside an object, `key := value` is a getter entry too (section 4).  

```wasp
global y = 3  // y changes below, and the block w reads it
x = y*y        // value: 9
z := y*y       // charged
w := {y*y}     // uncharged: the block y*y
x              // 9
z              // 9, evaluated at this use
w              // y*y, a block
w()           // 9
<!-- w!             // 9   syntax dropped-->
y = 4
z              // 16: a getter reads the current y
```

Not getters: `f := {…}` (a block), `f := x => …` and `f := it*2` (functions), and a name applied to arguments later  
(after `use haskell`, `total := fold +; total [1 2 3]`, a function value).  

A function value on the right of `:=` is bound as that function, as with `=`: `double := x => x*2` gives  
`double(3)` 6, and `rootSum := sum | sqrt` (a composition, `|` or `&`) gives `rootSum [1 3 5]` 3. The bare name of a  
function without parameters stays a getter: `pwd := cwd` calls `cwd` at every use and gives the folder, not the  
function; the bare name of a function that takes arguments is that function: `g := floor` is floor ([[lambda]]). An alias of the function  
itself is `h = square`.  

## 3. Charged bodies behave like Python functions  

* **Free variables are read at call time** (Python's late binding), but a free variable that **changes** after the  
  definition must be declared: `y=3; def z(): y*y; y=4; z()` is a compile error at `y=4`: "z reads y (line 1):  
  declare `global y` in z to read its current value, or pass y as a parameter". With  
  `y=3; def z() { global y; y*y }; y=4; z()` → 16. Details:  
  * a block reads names as a function does: `x=1; inc := {x+1}; x = inc()` needs `global x` too;  
  * a free variable that is never reassigned needs no declaration (it is a constant, see below);  
  * `global` may stand on either side: in the reading function (`def z(): global y; …`) or on the variable at the  
    main level (`global limit = 10; def ok(x){x < limit}`), which makes it shared for every function;  
  * in-place mutation counts as a change (`xs.add(1)` for a list z reads);  
  * `global y` marks z as reading shared state: z is not [[pure]], so it is neither folded nor memoized.  
  Python needs `global` only for writes; wasp also for reading a changing variable, so the dependency on later  
  state is always visible in the function.  
* **Loop variables need no declaration:** a function created inside a loop that reads the loop variable captures  
  that iteration's value. `fs = []; for i in 0..3 { fs.add(x => x + i) }; fs#1(0), fs#2(0), fs#3(0)` gives 0, 1, 2,  
  not Python's 2, 2, 2.  
* **Assigning an outer variable** inside a body needs `global x` (Python's `global`); without it the assignment is  
  refused, naming `global x` to change the outer one and `let x` for a new local.  
* **Default arguments are evaluated per call**, not once at definition (Python's shared mutable default is a  
  footgun, [[Footguns]]).  
* **Call arguments are evaluated before the call** (strict), unless the parameter is declared `block` (section 5).  
* **Getters are the exception:** a `:=` without parameters reads a changed variable without `global`  
  (`y=3; z:=y*y; y=4; z` → 16<!-- , P71 -->): reading the current value is what a getter is for, and its definition says so.  
* **Effectful getters:** a zero-parameter charged definition whose body has effects (`id := next_id()`, `now`) is  
  allowed but gets a got-it warning at the definition: "id runs next_id() at every read; write id = … for  
  one value". Pure bodies get none: for a pure expression the timing cannot be observed (wasp's [[effect]]).  
* **Needless charging:** a zero-parameter charged definition whose body is pure and reads only constants  
  (`area := 3*4`) is computed once (folding, below) and gets a got-it note at the definition: "area never changes:  
  write area = 3*4".  
* **Constants are computed once:** a constant whose body only computes its value, a call included (`SHA256 :=  
  sha2_of_32(…)`), is computed at its first read and kept: every read gives that one value, so after `TALLY :=  
  Tally(0); TALLY.count += 1` the next read sees count 1.  

### Precomputed and precompiled paths  

"Every call" is the *meaning*, not the machine code. The compiler may compute anything earlier whenever no program  
can tell the difference, that is for every [[pure]] part whose inputs are known:  

* **Constant calls are folded:** a pure call with constant arguments is computed at compile time and replaced by its  
  value (`def fib(n): …; fib(10)` compiles to `55`).  
* **Constant free variables are folded:** a free variable that is never reassigned after the definition (no  
  late binding can be observed) is inlined as its value; a reassigned one must be declared `global` (above) and  
  stays a read at call time.  
* **Invariant parts are hoisted:** inside a body, a pure subexpression that depends on neither the parameters nor a  
  reassigned variable is computed once (at compile time, or at the first call), not at every call.  
* **Pure functions may be memoized:** results of a pure function may be cached per argument (`fib` without  
  exponential blow-up); the compiler decides alone, there is no syntax for it.  
* **Specialized paths:** a call with some constant arguments may get its own precompiled variant (partial  
  evaluation), e.g. `power(x, 3)` → `x*x*x`.  
* **Never precomputed:** anything with effects (I/O, `now`, `random`, mutation, task operations, running a run-time block) and  
  every read of a variable that is reassigned; these run at every call, in order.  

So `def` is Python's semantics with a compiler's speed: the observable behaviour is per call, the work is done as  
early as purity allows. The same applies to `:=`.  

## 4. Blocks and data inside programs  

Two words for two intentions:  

* A **[[block]]** is code meant to run later: `x := {expr}`, or the prefix `code expr` / `block expr` (synonyms). Its  
  type is `block`; `x()` runs it.  
* **data** is never meant to run: the prefix `data expr` (`data [cube 3]`), and plain words (section 1). Running data  
  (`interpret d`) is allowed but gets a got-it warning ("running data as code").  

Both are unevaluated Nodes; the difference is the intention, which decides the warnings. The word `quote` is not used ([[quote]] redirects here).  

### `{}` in a program  

`{ … }` with entries is an object, as a map is:  

* `key: value` entries are data: the value is evaluated where the object is written, as in any map (a literal is that  
  value; a word is the value it names);  
* `key := value` entries keep code (as in section 2): `o = {a: 1, s := clock()}` reads the clock at every `o.s`, and  
  the body reads the object's other fields and the variables as they are at that read; with parameters it is a method;  
* braces after `=` run at once and give their value, `x = {1+2}` is 3; after `:=` they keep the block, `x := {1+2}`  
  runs by `x()` → 3; the group `(1+2)` is evaluated on the spot;  
* control flow takes blocks as `block` parameters (section 5): `if c {…}`, `while c {…}`, `for x in xs {…}` and  
  `def f {…}` run their block when they decide to, so they need no special rule.  

```wasp
a = 1; b = 2
o = {
  s1: a+b     // data: 3
  s2 := a+b   // getter: a+b at every read of o.s2
  age: 3
}
```

`:` keeps its other meanings, decided by position: a type after a field name declares a field  
(`person{name:text age:int}`), named call arguments are evaluated (`f(x: a+b)`, call arguments are strict), the  
colon of a definition or branch (`to square x: x*x`, `if c: x else y`) is syntax, and a data file is all data.  

## 5. Running blocks: a call, and `block` parameters  

* A block runs by a call, `x()`, as a function of no parameters does <!-- decision blocks-run-by-call -->: one level is  
  removed. `interpret x` evaluates fully, including nested blocks ([[full-evaluation]]).  
* `x!` runs nothing: it unwraps an [[optional]], its value or the error `unwrapped ø`, and is an overloadable postfix  
  operator. `body!` of a block is refused with the fix `body()`.  
* **Names inside a block resolve where the block is written**, as in a function: a variable the block reads that  
  changes later needs `global` (section 3).  
* **Lisp macros without macros:** a parameter declared `block` (synonym `code`) receives its argument unevaluated,  
  and the body runs it with a call when it wants to: `unless(c, body: block) := if !c: body()`. The laziness is  
  visible in the signature, so the call site looks normal and the IDE marks such arguments.  

### Run-time blocks  

A block known only at run time (built by the program, read from input) is compiled when a call runs it: the program  
hands it to wax's compiler through a host import and runs the result in the same store, sharing its values:  

* **Rights:** a block that arrives at run time is pure by default: no I/O, files or FFI unless the program grants  
  them explicitly (`x() with io`); data read at run time is tainted (like `eval_untrusted`).  
* **Outside wax's runners:** `wax compile` of a program running a run-time block gives a warning, and the module  
  loads a shared compiler lazily the first time the block runs.  
* Running a run-time block is an effect: its function and every caller are not [[pure]] (no folding, no memoizing),  
  and everything visible at the call site stays in the module.  
* A run-time block reads the call site's local variables as they are when it runs and assigns only declared globals.  

## 6. Brackets in code  

| | data file | program |  
|---|---|---|  
| `( … )` | list | group or call, evaluated on the spot |  
| `[ … ]` | list | list of evaluated elements; a word is the value it names (section 1) |  
| `{ … }` | list / map | an object (section 4), or a block after `:=` or as a block argument |  
