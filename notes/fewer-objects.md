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
  
## Step 2: flat lists  
A list of points kept as one list per field: all x, then all y. That works in the browser too, where WebAssembly's objects cannot lie inside each other. Reading `points[i]` makes a point, which step 1 removes again.  
Safe only where the whole program shows, for that class:  
- every field is a number or a truth value, and none is assigned after the object is made  
- nobody asks whether two of them are the same object  
- its lists never become a list of anything else  
  
First the bound of step 0 (`cloud` by hand), then one demo on a copy. It changes what the emitter writes, so it needs the proofs and the user's yes, with the measured gain and the core lines.  
  
## Step 3: memory freed at once  
All objects of one request, frame or `go` block in an area dropped at its end; native only. Worth a plan once 1 and 2 are measured.  
  
## Not planned  
- Ownership or lifetimes in the language.  
- A program without a collector: a short one never collects anyway.  
  
## First demo  
`points` and `cloud` in `samples/`, as people would write them, with a table: today, step 1, by hand, and the same in C++: time, peak memory, objects made.  
