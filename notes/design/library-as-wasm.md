# The library as compiled WebAssembly  

A program's compile types and writes only what depends on the program's own types. Everything else of the library is compiled once, in the library's modules, and linked by its header line. This is the design, with what was counted. G and M are wasm operators; an edit is a compile by a compiler that waits with the basic library read. 1 G takes about 105 ms in V8 under node, about 190 ms in the page.  

## In short  

- **The library names a program's class almost nowhere.** Of the 11.0 G todo_app spends typing library functions, 0.3 G name its class `Todo`. The rest is the same for every program.  
- **What keeps it from being compiled once is the dispatcher.** `show(any)`, `==(any, any)`, `text(any)` and their like hold one choice for each class and boxed type of the program, so they, and every function that reaches one, are compiled again in each program.  
- **Recommended: the dispatcher is compiled once, and a program adds its choices when it starts**, as wiki/wasm-representation.md says. Generic functions keep their typed copies, each compiled once by the first module that names all its types.  
- **Boxed bodies for all generic functions are not recommended.** They would save at most about 7 % more of todo_app's edit, and a loop over floats would take two to three times as long.  
- **julia gains almost nothing from this.** Its library functions already come compiled: typing and writing the rest is about 0.1 G of its 2.8 G. Its cost is taking the modules in, which the waiting compiler does before the edit (below).  

## What an edit costs  

Counted with a compiler that waits with the basic library alone:  

| M operators | julia | todo_app |  
|---|---|---|  
| reading, shaping, binding, modules taken in | 1769 | 2076 |  
| typing: library functions | 100 | 11035 |  
| typing: the program's own functions | 219 | 972 |  
| typing: work over the whole program | 615 | 2721 |  
| writing (emit): library functions | 6 | 1083 |  
| writing (emit): the program's functions | 4 | 105 |  
| the rest of writing, and encoding | 35 | 877 |  
| together | about 2750 | about 18870 |  
| V8 under node | 0.3 s | 2.0 s |  

The library's part of the typing, by what an instance depends on:  

| M operators (functions) | julia | todo_app | compiled once? |  
|---|---|---|---|  
| not generic | 33 (36) | 6348 (578) | yes, once dispatchers are |  
| generic, at library types only | 21 (5) | 3484 (435) | yes, where a library module uses it so |  
| takes a function | 34 (2) | 726 (112) | where the library's own code gives the function |  
| generic, at an unboxed item (`list<int>`) | 12 (3) | 153 (20) | where a library module uses it so |  
| names the program's class | 0 | 324 (39) | no |  

todo_app: 9.8 G of 18.9 G, 52 % of the edit, is typing that goes away. With the library's part of writing it is about 57 %.  

## Modules taken in before the edit  

A waiting compiler is used for one compile, so nothing has to be carried from one compile to the next. It reads the program as it stands, takes in the library modules its `use` lines name and binds them, then waits. An edit that changes the `use` lines takes in what is missing. The program's own modules are not taken in, as they may change meanwhile.  

| | julia | todo_app | a program without modules |  
|---|---|---|---|  
| an edit before, M operators | 2762 | 18927 | |  
| an edit now, M operators | 1251 | 18045 | |  
| the wait, M operators (before: 664) | 2178 | 1549 | |  
| memory kept while waiting, MB in V8 | 64 | 51 | 24 |  

The result is the same: 18 programs, each compiled by a compiler that waited for it and by one that waited for another program, gave the bytes of a fresh compile (probes/linked/same.mjs).  

## The dispatcher  

A plain word of the library has a **head**: a shared place holding the function that answers for the word. Library code calls the head.  

1. The library's own dispatcher is the first head. It tests the library's definitions.  
2. A module or program that defines the word for a class of its own, or boxes a list type of its own, compiles a dispatcher with only those choices. Its last step calls the head it found.  
3. At its start it reads the head and puts its own dispatcher there.  

So a compiled `show(xs: list<any>)` prints a `Todo` inside a list, though it was compiled before `Todo` existed. No loop over entries, no registry, no test of its own: the joined part is the dispatcher the compiler writes today, shorter.  

- **Ranking** stays the compiler's. It knows every header when it compiles the program, so a program's dispatcher holds the ranked choices down to its own last definition, library ones among them called by header, and leaves the rest to the next.  
- **A test for a class that others may extend** asks for the tags of all classes extending it, so it is open for the same reason. It becomes a word with a head too: a class extending it joins. One mechanism for both.  
- **A field read on an any**, `.title(any)`, is a word of the same kind.  

The probe (probes/linked/dispatch/run.sh) has a compiled library and a program in wasm text. The library's list function reaches the program's class, also in a list inside a list: beside each other and merged into one module, in V8 and in wasmtime. It is written by hand, not by the compiler.  

| ns a call, one library type | V8 beside | V8 merged | V8 merged and optimized |  
|---|---|---|---|  
| today: a direct call of the chain of tests | 2.1 | 1.1 | 0.8 |  
| a head held in a global | 3.9 | 1.7 | 1.7 |  
| a head held in the table | 4.9 | 2.0 | 2.1 |  

In wasmtime the three are 4.5, 4.8 and 5.5 ns. The global is the cheaper place. Only calls on an any pay; a call whose types are known goes to its overload by its full name.  

## Typed copy or boxed body  

One rule decides: **an instance is compiled by the first module that names all its types.** `map` from text to `list<Element>` belongs to markup; `filter` over `list<Todo>` belongs to the program. Nobody has to know which loops are hot.  

Timed for 100 000 items in V8, a boxed body against today's typed copy, two runs on a busy machine (each a median of nine), so only the direction is certain:  

| | typed, ms | boxed, ms | |  
|---|---|---|---|  
| map, int | 11.9, 12.7 | 18.3, 21.0 | 1.5 to 1.7 × |  
| map, float | 8.9, 8.7 | 19.1, 30.3 | 2.1 to 3.5 × |  
| filter, int | 10.6, 11.6 | 12.3, 12.3 | 1.1 to 1.2 × |  
| sort, int | 39.0, 34.9 | 38.9, 42.9 | 1.0 to 1.2 × |  

- **A `list<int>` reaches a boxed body only as a copy**: its items lie unboxed in an array of another type. Copying in takes 14 to 24 ms and out 7 to 10 ms, more than the map itself. A body that changes its list would change the copy.  
- **A `list<Todo>` too**, as wasm arrays of different reference types do not fit each other. If every list of references had one layout, one body could serve all classes without a copy. That saves at most 0.3 G here and changes every list read, so it waits until a program shows the need.  
- **julia's pixel loop** is the program's own code and stays as it is in each of these designs.  
- **`wax build`** keeps the same rule. `--fast` and `--sources` go on compiling everything from source, typed throughout.  

## Beside or merged  

| | |  
|---|---|  
| the page | beside. The modules are fetched and compiled once; an edit brings only the program's module. Merging would write the library's bytes again at each edit. |  
| `wax app.wax` | beside, for the same reason. |  
| `wax build` | merged by wasm-merge, unused functions dropped, then optimized: as today. One file to ship. |  

Both links exist already: modules are imported by header line and share one memory, table and raise tag. Nothing is relocated by the compiler. Warp held a class's functions in a descriptor object in each value; that gives a method of one argument without tests, but not `==(a, b)`, a list type or a field read, and adds a word to each object.  

## Core lines  

Estimates from reading the code, not counts of built code.  

| | core | extensions |  
|---|---|---|  
| heads: called, exported, joined at the start; a dispatcher's last step | +25 to 35 | |  
| class tests that join | +5 to 10 | |  
| the open mark, separate exported dispatchers, choices for the library's boxed types | -20 to -30 | |  
| `open_functions`, `asks_classes`, `boxed_by` and their passing around | | -45 to -60 |  
| instances exported and found by header | +5 to 10 | +10 to 15 |  
| together | **+15 to +25** | **-30 to -50** |  

The compiler shrinks slightly as a whole; the core grows slightly. Keeping typed functions between edits (steps 1 and 3 of the other note) is 90 to 130 core lines and helps only the page. This helps the page, `wax app.wax`, tests and `wax build`, and makes those two steps mostly needless.  

## Seconds for an edit  

| | julia, G | todo_app, G | todo_app in V8 | in the page |  
|---|---|---|---|---|  
| the basic library alone taken in | 2.8 | 18.9 | 2.0 s | 3.6 s |  
| 1. modules taken in before the edit (counted) | 1.25 | 18.0 | 1.9 s | 3.4 s |  
| 2. heads | 1.25 | about 12.0 | 1.3 s | 2.3 s |  
| 3. instances by header | 1.2 | 4.6 to 7.6 | 0.5 to 0.8 s | 0.9 to 1.4 s |  

Steps 2 and 3 are differences of counted parts. The range in step 3 is the work over the whole program: nobody knows yet how much of it follows the number of functions. An imported function still costs about 0.8 M to read, which is in the numbers.  

## Risks  

- **Results.** Library code is compiled for the result the word has there. A program's `text(t: Todo)` that gives an int cannot join. It has to be refused, with the word's result named.  
- **Effects.** A compiled caller of `show(any)` was typed as one that only computes. A program's `show` that prints, changes something, can fail or may not end would make that untrue. The head has a written effect, and a definition with more is refused, naming the word, the place and the fix. This is the one point that can go wrong silently, so it comes first in the tests.  
- **Proofs.** See below.  
- **Order of starts.** A module joins after those it uses. In a merged build the order is the one `modules_starting` writes.  
- **Several modules with wide definitions of one word** that do not know each other: the later one is asked first. The wiki wants a refusal when several overloads fit.  
- **Speed.** About 1 to 2 ns for each call on an any.  
- **Module size.** Ready modules grow by the instances they export. Not counted.  

## Laws over a head  

- **A head is opaque to proofs**: a constant of its type and effect that never unfolds to the library's choices. So are class tests and field reads on an any, or a proof could rest on "these are all the classes" through them.  
- **A proof uses a law of a head only where the word states that law over any.** No word does at first, so a proof knows a head's type and effect alone.  
- **Such a law is proved for the dispatcher after joining**, in each program, or named as an assumption in "rests on". The library's proof covered only the library's classes. For a law over two values, such as symmetry of `==(any, any)`, the mixed pairs count too; where two modules join that do not know each other, the program using both proves those pairs.  
- **A call whose types are known** goes to its overload, and its proofs stay as they are.  
- **Unfolding in a program's own proof** would be sound for the dispatcher that runs after all starts, with that dispatcher's choices in the certificate's key. It waits until a law needs it.  

Tests: a program whose `show(t: Todo)` can fail is refused. One whose `==(Todo, any)` is not symmetric is allowed while `==` states no such law, and no proof may use symmetry.  

## First step of the dispatcher  

Heads for the words with an any parameter, one mechanism, no list of names. It alone takes about 6 G, a third, from todo_app's edit, and the compiled modules then hold all 578 functions that are not generic. Before the compiler changes, its test: a module's compiled function shows, compares and reads a field of a class of the program, in a list too, in the page, in `wax app.wax` and in `wax build`.  

## The wiki  

The specification already has the dispatcher: "It knows the module's own overloads, and the overloads of modules loaded later join it through a shared dispatch table at instantiation." Step 2 builds this sentence.  

Step 3 adds to "A function over any list can’t be precompiled for every element type, so its body goes along and the importer compiles a copy for its own types." Proposed after it: "A copy the module itself uses is exported under its own header, `sort(xs: list<text>) → list<text>`, and the importer calls that one."  

## Count it again  

`probes/linked_setup.sh`, `probes/linked_counting.sh`, then `probes/linked/counted.sh todo_app` and `probes/linked/instances.py data/linked/todo_app.costs Todo`. `probes/linked/edited.sh` counts an edit, `probes/linked/edit.mjs` times one, `probes/linked/generic.wax` compares boxed and typed.  
