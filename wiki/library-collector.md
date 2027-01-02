# The collector  

The collector frees the values a program no longer reaches. `--heap-mb <n>` says how many MB they may take ([[cli]]); a  
program whose values no longer fit stops and says so.  

```wax
use collector
```

`collect()` collects the heap now. `collecting(no)` pauses collecting: the heap fills and, once full, stops the run,  
saying `GC paused and heap full`; `collect()` still collects while paused. `collecting(yes)` resumes it.  

`wax --no-gc` runs a program without a collector: it stops once it has allocated the whole heap.  

## Examples  

```wax
use collector
for round in 1 upto 40 { xs = (1 upto 500000).map(i => i); collect() }
print "done"
```
→ `done`, in a 64 MB heap (`wax --heap-mb 64 collected.wax`)  

```wax
use collector
collecting(no)
for round in 1 upto 40 { xs = (1 upto 500000).map(i => i) }
print "done"
```
→ stops, saying `GC paused and heap full`, in a 64 MB heap; with `collecting(yes)` after `collecting(no)` it prints `done`  
