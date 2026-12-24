# The collector  

A program run by the native wax keeps its values in one heap of a fixed size, 2 GB unless `--heap-mb <n>` says  
otherwise ([[cli]]). The collector frees what the program no longer reaches whenever the heap is full; a program whose  
live values outgrow half the heap stops, saying so.  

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
