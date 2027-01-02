# Fewer objects for the collector  
  
Goal: programs that make many small objects (points, pairs, rows) run near C++ speed. The programmer writes nothing new: no ownership, no lifetimes, no keyword. The compiler removes an object where it can prove nobody misses it, and the collector keeps the rest.  
  
## Step 0: what could be won  
Measure before building, on made-up programs, built natively:  
- `points`: a loop that makes a point or a pair per step and reads it at once  
- `cloud`: a list of a million points, moved, summed and searched several times  
- `shapes`: the polygon library's own benchmark (unions, buffers)  
- `json`: rows read, grouped and written  
  
For each: the share of its cycles spent making objects, collecting them, and following pointers. The upper bound comes without any compiler work: the same program written by hand with plain numbers and one list per field. A step whose bound is under 10 % on `shapes` and `json` is not built.  
  
## Step 1: objects that never leave their function  
Binaryen's `heap2local` pass turns such an object into local variables. `wasm-opt -O2` runs in both builds, `wax build` and `wax build --wasm` (linking.wax `TRIMMED`), yet a loop over `Point(x, y)` keeps every object: the pass sees only objects made in the function itself, not behind a call. So the constructor has to be written out in place first. Cost in core: none.  
To settle:  
- which objects stay, and why: a call that is not written out in place, a list's own record, a boxed number, a captured value  
- a program does the same and fails the same: bounds, division, overflow, `cast` errors keep their text and place  
- build time and program size  
- where small functions must be written out in place first, and whether Binaryen or clang does it better  
  
Wax's own pass is written only for what Binaryen cannot see, and goes to the user with its measured gain and its core lines.  
  
### Measured  
Made-up data, one run each (1 to 2 % is noise), clang's inline size 700, json on the library of json-speed. The probes are in `probes/objects/`.  

| program | instructions at -O2 | at -O3 twice | objects | by hand | C++ |  
|---|---|---|---|---|---|  
| points | 2224 M | 1324 M | 75 → 40 M | 206 M | 195 M |  
| points in a function | 1965 M | 437 M | 75 → 10 M | 206 M | 195 M |  
| cloud | 5318 M | 4461 M | 32 → 22 M | 5491 M | 380 M |  
| shapes | 3937 M | 3947 M | 6.4 M | | |  
| json | 40199 M | 39911 M | 242 M | | |  

The values by hand were built at -O2 with clang's own inline size.  

- The native build runs wasm-opt before wasm2c (linking.wax `EXECUTABLE_TRIMMED`). At -O2 a constructor stays a call, so `heap2local` sees no object; at -O3 it is written out. The second -O3 reaches the functions the first made small. `--monomorphize` between them brings nothing measurable and takes 2.5 s more on shapes.  
- What stays: a value at file level (a WebAssembly global), a value replaced on each pass of a loop, one a function given to `map` or `fold` returns, one given to a larger function that stays a call.  
- Flat lists by hand save cloud's memory, 257 to 43 MB, and 8 % of its instructions at -O2.  
- Peak memory of cloud: 301 to 316 MB, and 257 to 477 MB when its code is in a function. The collector waits until three times the live bytes are newly made; with fewer objects its collections fall where the old and the new cloud are both alive (77 MB live, not 42 to 62), so the heap grows further before the next. It is timing, not a leak.  
- File-level names as locals, tried on the finished module: points 1324 to 432 M; cloud, shapes and json gain nothing. In core the place would be `local_kind` (analyze/variables.wax), a guessed 10 to 15 lines; the finished module needs none.  

## Step 2: flat lists  
A list of points kept as one list per field: all x, then all y. That works in the browser too, where WebAssembly's objects cannot lie inside each other. Reading `points[i]` makes a point, which step 1 removes again.  
Safe only where the whole program shows, for that class:  
- every field is a number or a truth value, and none is assigned after the object is made  
- nobody asks whether two of them are the same object  
- its lists never become a list of anything else  
  
First the bound of step 0 (`cloud` by hand), then one demo on a copy. It changes what the emitter writes, so it needs the proofs and the user's yes, with the measured gain and the core lines.  
  
## Step 3: memory freed at once  
All objects of one request, frame or `go` block in an area dropped at its end; native only. Worth a plan once 1 and 2 are measured.  
  
## Names of a file's top level  
A name made at the top level of a file is a WebAssembly global, so `heap2local` keeps its object. A loop inside a function has none of this. What locals instead would win, tried on finished modules trimmed with `-O3 --closed-world -O3` (M instructions):  

| program | names moved | before | after |  
|---|---|---|---|  
| points | 14 | 1324 | 432 |  
| cloud | 9 | 4433 | 4628, memory 316 to 477 MB |  
| shapes | 17 | 3954 | 3950 |  
| json | 20 | 39947 | 39934 |  

Only a name that the start function alone touches, and that is not exported, may move. Three ways:  
- **Through WebAssembly text**: no core lines, but 0.6 s (points) to 1.4 s (shapes) on every build. Out.  
- **On the module's bytes**: needs the length of every instruction, and so follows each new one; `wax/extensions/native` reads custom sections only. Out.  
- **In the compiler**: `added_variable` (core/emit/places.wax) already decides between a global and a slot of the function. No time lost in a build, a few core lines by a guess: the user's decision.  

## Products of ints  
`a * b` is one machine instruction while both factors are below about 2^31; past that `carried_product` (types/prelude.wax) computes it. Writing a float such as 17.5 asks for about 15 such products. A factor at most the last small int divided by the other makes a small product, which the machine computes itself: json on made-up rows takes 14635 M instructions instead of 30570 M and makes 58 M objects instead of 181 M. Counting the factors' bits (`i64.clz`) is 1 % faster, but the Lean forms give that instruction no meaning.  

## Not planned  
- Ownership or lifetimes in the language.  
- A program without a collector: a short one never collects anyway.  
  
## First demo  
`points` and `cloud` in `samples/`, as people would write them, with a table: today, step 1, by hand, and the same in C++: time, peak memory, objects made.  
