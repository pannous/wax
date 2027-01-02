# The library's functions kept from one edit to the next  

An edit of a program types, erases and emits every library function the program uses again, though an edit of a value changes none of them. This is how one compiler keeps them. G and M are wasm operators after the wait; 1 G takes about 190 ms in the page.  

## What ties a typed library function to one program  

In the typing stage only its key: the definition and its argument types. Counted by that key:  

| M operators of typing | julia | todo_app |  
|---|---|---|  
| names nothing of the program | 2429 | 8606 |  
| a function value inside a library function | 23 | 1063 |  
| a dispatcher, which gathers a word's definitions | 0 | 996 |  
| names a class of the program | 0 | 313 |  
| the program's own functions | 30 | 972 |  

- **Ids**: a constant's id is its file's and its place's, so the library's stay. Typed names are numbered by one counter (`TYPED_NAMES`); a kept function's numbers stay and the program's start after them. Where such a number reaches the name section it must become the place, or the bytes differ from a fresh compile.  
- **Tables**: a typed function holds its own locals, settled types and effects. What it refers to lies in `TypingState` (about 25 tables), the kernel environment and the effects' joining, all by key.  
- **Open functions** (those asking for the program's classes or boxed types, 36 % of julia's library typing, about half of todo_app's) are open when emitted, not when typed: a caller holds the dispatcher's name and its written result, which boxed types do not change. Only the dispatcher is written anew.  
- **Definitions of the program** reach library code where the program defines a word the library calls. So the key of the whole kept set is the program's declarations: its `use` lines, class, enum, rule and operator declarations and its functions' headers, without bodies. While that text is equal, kept functions stay. Where it differs, the compile starts from the waiting state, as today.  
- **Emitted code** is tied to one module by its numbers: function, type, global and text indexes stand inside the code. It needs its references by key.  

## One compiler goes on, and nothing is taken out  

The kept state is never given to a program. Each compile starts on a copy of its tables (the tables only, not what they hold), and after a compile without a refusal the library functions that name nothing of the program are added to the kept state. What nobody adds cannot leak into the next edit, and a refused or trapped compile leaves the kept state as it was. Two ways not chosen:  

| | goes on, copied tables | goes on, program taken out | store with keys |  
|---|---|---|---|  
| core lines (estimate) | 110 to 160 in all steps | about the same | 150 to 250: typed nodes, types and effects written and read back |  
| memory in the page | the kept functions, below | the same | little, the store lies outside |  
| cost of an edit | copying the tables | finding the program's entries in every table | reading back; today's ready modules already cost julia 733 M to take in |  
| risk | a kept function changed in place by a later compile | a table forgotten: the last program leaks, silently | a key that misses something, and a second form of every typed node |  
| helps | the page, `wax dev` | the same | also tests and builds |  

The copy leaves one danger: compiles share the kept functions themselves, and typing writes into a `TypedFunction` in place (its effects, its result). Only settled ones are kept, and the check below is there to catch the rest. State outside typing has to be sorted once into kept (types, rule words, ready modules) and begun anew (sources read, notes said, obligations, readings): about 18 globals.  

**How long**: one page and one program, in the compiler that waits now. Another sample, a changed declaration, a trap or a memory limit begins a new waiting compiler.  

**How we know it is the same**: a script outside the compiler takes every sample, compiles it, changes one value, compiles again in the same compiler, changes it back, compiles a third time, and compares each result byte for byte with a compile from nothing. Functions must then be emitted in the order the program reaches them, never in the order they were typed. Each step below lands only when this is equal for all samples.  

## What it gives  

| step | core lines (estimate) | julia, G | todo_app, G |  
|---|---|---|---|  
| the waiting compiler and the cheaper dispatchers (both built, counted) | +2 | 4.83 | 19.1 |  
| 1. library functions stay typed | 50 to 70 | about 2.4 | about 9.5 to 10.5 |  
| 2. modules and their bindings are taken in before the edit, by the compiler that waits (built, counted alone: library-as-wasm.md) | 5, and 8 in compiler.wax | 1.25 | 18.0 |  
| 3. emitted code stays, its references by key | 40 to 60 | about 1.0 | about 6.8 to 7.8 |  
| 4. the program's unchanged functions stay too, by the same rule | 20 to 40 | about 0.9 | about 4 to 5 |  
| 5. the editor's pause of 300 ms follows the last compile's time | 0, page only | | |  

Steps 1 to 4 are differences of counted parts, not counts of built code; the table copies are not in them. Step 1 comes first because it saves most, and alone it already needs the copied state and the check. Step 5 pays once a compile takes less than about 100 ms.  

- **The goal is not reached by this alone.** A program without libraries needs 0.17 G. julia at 0.9 G is about 170 ms, todo_app at 4 to 5 G still 0.8 to 1 s. What is left there is mostly work over the whole program: effects joined, statements refitted, callers found, every function encoded.  
- **Memory**: live data peaks at 40 to 55 MB compiling julia and 75 to 100 MB compiling todo_app, 20 MB or less for the wait. The kept state lies below those peaks; the waiting compiler's 17 MB a page would become at most about 55 and 100 MB. Step 1 has to measure it.  
- **Free**: `wax dev` gains the same once it keeps its compiler running. Tests and builds start one compiler for each file and gain nothing; for them ready modules stay the way.  
