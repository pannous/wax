[[async]] threading follows the go/zig path to be invoked on the caller side.  
On the callee side, functions are agnostic whether they are called in a synchronous or asynchronous way. This way ["function coloring"](https://journal.stuffwithstuff.com/2015/02/01/what-color-is-your-function/) and its huge syntactic and semantic async/await overhead mess is avoided:  

```wasp
shared done = false
go { sleep 1s; print "second"; done = true }
print "first"
last = go { wait { done }; "third" }
print await last or "no third"
```

prints first, second, third. A task works on copies ([[task]]): only `shared` values (and shared arrays) are seen by  
every task <!-- decision P106 -->, so `done` is declared shared.  
`cancel last` stops the waiting task, and `await last or "no third"` then gives the fallback:  

```wasp
shared done = false
last = go { wait { done }; "third" }
cancel last
print await last or "no third"
```

`wait { done }` in a task lets the other tasks run until the condition holds. <!-- Write `after (n == 5) return x` with parentheses for now. -->  

Concurrent or asynchronous [[task]]s can be paused, stopped, etc  


Avoiding Function coloring:  
https://news.ycombinator.com/item?id=28657358  

<!-- ## Prior art: Bend/HVM  

The parallel let comes from [Bend](https://github.com/bendlang/bend) 2 (HigherOrderCO, Victor Taelin):  

```text
a b = sum(d - 1) sum(d - 1)   # Bend
```

The parallel let is written without `let`: names on the left, as many calls on the right. `let a b = …` is not it:  
`let` before two names defines a function `a` of `b`, so it fails with "let needs a value".  

runs both calls at once: the first as a [[task]], the second on the current thread, then waits for the first. As in  
Bend's runtime BendRT, a fork met while all cores are busy runs as a plain call, so a recursive split forks only its  
top levels. Bend's earlier runtime HVM (interaction nets) is not used: Bend itself left it. Ideas taken, no code copied.  
 -->  

# Threads on the Web  
Web Workers in the page and wasm threads natively give real parallelism: a thread works on copies and exchanges values by message, and only shared values live in shared memory.  
<!-- WasmGC objects can’t be shared between threads or workers yet (the proposal hasn’t shipped), so for now `go {task}` is implemented with fake JavaScript thread concurrency. -->  
 <!-- In the page, shared memory also needs special server headers that GitHub Pages can’t set (there’s a service-worker workaround).  -->  