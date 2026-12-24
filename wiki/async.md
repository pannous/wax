async/await colours functions (https://journal.stuffwithstuff.com/2015/02/01/what-color-is-your-function/): wax starts  
a task at the call site, with `go`.  

Correct way of handling [[thread]]s: See [[zig]] and [[go]], hell, even [[Java]]  

`go figure()` right  
```goable figure (){}; await figure()``` wrong

In the Wax language, a concurrent call is created by the [[go]] keyword, whether in a thread or not should be of no concern when writing code! It creates a typed [[task]] object wich can be stopped etc and can be assigned to its value type through auto [[cast]]ing:
```wasp
job=go download "https://example.com"  
html=await job  
```

(`url` must be a string with a scheme; a bare identifier is not a URI.)

Here `await` makes sure the task is started (if it was paused) and waits for its value.
A plain `fetch url` waits for the answer, on a page too; `go fetch(url)` runs it as a task, awaited later.
(`!` after a method mutates in place and `x!` unwraps an optional, so `job!` is not await; a block runs by a call,
`x()`.) <!-- decision blocks-run-by-call -->

Real threads <!-- wax, 2026-10-04, user decision; design in [notes/threads.md](https://github.com/pannous/warp/blob/main/notes/threads.md) -->: `go f(x)` runs f on its own thread, in a
fresh instance of the program, so two tasks overlap:

```wasp
f(ms) := { sleep(ms); ms }  
a = go f(200)  
b = go f(200)  
await(a) + await(b)  
```

A task can also stand for its value (`a + b`), but then the program waits there without saying so: wax warns
(`a is used as its value: the program waits for the task here; write await a to say so`), an error under `use strict`.

Values are copied, never shared: the arguments are copied into the task and the result is copied back by `await` (or
by using the task as its value). The task sees the program's initial variables, not later changes of the caller, and
an error inside the task is the error of `await` (`task f: index out of range`), which `try` catches. A task nobody
awaits still finishes before the program ends. Numbers, texts, characters, lists and functions (with what they
capture) cross:<!-- an exact number beyond the 63-bit integers (a ratio like `1.5`, a big integer) is a clear error for now -->

```wasp
shout = s => s + "!"  
apply(g, v) := g(v)  
await(go(apply(shout, "hey")))  
```

A task runs truly in parallel on its own thread, with no extra keyword.<!-- Only the JavaScript page runs tasks
cooperatively (one at a time, switching where a task sleeps or waits) until it offers real threads; decision
tasks-parallel, 2026-11-03 --> `task` and `thread` name the same type.

### Controlling a task <!-- decided 2026-11-03 -->

| word | does | reading the job afterwards |
|---|---|---|
| `finish job` / `await job` | lets it run to its end and waits for it | its value |
| `pause job` / `stop job` | suspends it; `resume job` or an await continues it | its value (the await resumes it) |
| `cancel job` / `job.cancel()` | ends it now, without a result | the error `job was cancelled` |
| `end job` | refused: `end job: did you mean finish job (let it run to its end) or cancel job (end it now)?` | — |

- `finish` is a soft alias of `await`: a library word, so a program may define its own `finish`.
- `stop` means `pause`, as a stopped job in a Unix shell, and warns `stop pauses job; to end it: cancel job`.
- `end` has no default because neither reading can be undone: cancel loses the work, finish may never return.
- Cancelling a task that already finished changes nothing: it keeps its value. Only an unfinished task reads
  `job was cancelled`.
- A task put into a place typed as a value is awaited in between: `n: int = go f(3)` is `n: int = await(go(f(3)))`,
  also for a value-typed parameter, a value-typed return, and a program's final value. An untyped place or one typed
  `task`/`thread` keeps the task: `job = go f(3)`, `job: task = go f(3)`.

```wasp
spin(n) := { i = 0; while i < n { i += 1 }; i }  
job = go spin(3000000)  
pause job  
resume job  
await job  
```

```wasp
job = go spin(100000000000)  
cancel job  
try await job else -1    # -1  
```

`on job.stop:` and `on job.cancel:` run when the task is stopped or cancelled.  
What should follow a task comes after `await job`.  

<!-- In the browser tasks run on Workers (the playground isolates itself for shared memory). -->

Sharing a tree between tasks: you don't, you hand it over (pass a copy, return pieces, or let one owner task apply
changes sent through a channel); only numbers are truly `shared`.
<!-- [notes/sharing_between_tasks.md](https://github.com/pannous/warp/blob/main/notes/sharing_between_tasks.md) -->

## Channels

A channel hands values from one task to another:

```wax
ch = channel()  
go { for i in 1 to 3 { ch.send(i) }; ch.close() }  
total = 0  
for v in ch { total += v }     // 6: receives until the channel is closed and empty  
```

`ch.send(v)` (also `send v to ch`) waits until a receiver took the value, `ch.receive()` waits for one, as Go's
unbuffered channels do. Sending on a closed channel is an error, and so is waiting when no task is left to send.
`channel()` lives in one run; `channel "chat"` is the machine-wide channel of that name, with the same words.

<!-- How it is built and where it goes next (isolates on real threads, the native port's steps, and green threads in
WebAssembly: stack switching, JSPI, Asyncify): [notes/threads.md](https://github.com/pannous/warp/blob/main/notes/threads.md) -->

Shared arrays are the one thing tasks share<!-- P44 -->: `shared hits: 1 * int` makes ints every task reaches (`n * float`
makes floats), `go count(hits)` passes the same array, and `hits#1 += 1` adds atomically:

```wasp
shared hits: 1 * int  
count(xs) := { for i in 0..1000 { xs#1 += 1 }; 0 }  
a = go count(hits)  
b = go count(hits)  
await a  
await b  
hits#1  
```

A block starts as a task too: `go { … }` runs while the program goes on, and the program waits for its tasks before
it ends. The block gets copies of the variables it reads, as they are when it starts:

```wasp
def hi: {sleep(1000 ms); print "hi"}  
go {  
  hi()  
}  
print "faster"  
```

prints faster, then hi a second later. `sleep` takes a duration (`sleep 1s`, `sleep(2 seconds)`, `sleep 300ms`); a bare number counts seconds, with a warning that asks for the unit.
`job = go { … }` names the task, `jobs.add(go({ … }))` collects tasks, and `shared n = 0` is a value every task shares<!-- P106 -->, as `shared xs: n * int` shares an array.
`await_all(xs.map(x => go { … }))` runs one task per item and waits for all of them.  

See [[evaluation]]
