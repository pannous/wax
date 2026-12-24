# Footguns  

<!-- TODO Get rid of all historic clutter in this file, like  
Wax before: ...  
Rid of all internal clutter like tests, files, Decisions, card names, and so on  
Only write how it should be. Check how it's currently implemented.  
If the implementation differs, write small todo, or give it to the interviewer  
 -->  

Footguns in other programming languages and how they are avoided in Wax  

<!-- Check the current implementation of wax too,  
Either this file is outdated or the wax implementation is not yet correct. Bring it to the interviewer if you encounter discrepancies. -->  

## Beware of constructed footguns  

Not every ambiguity a grammar allows is a footgun. A case invented at the desk (`xs ./2` with a list of numbers  
meeting a path, `1.friend`, an operator spaced on one side only) that never turns up in real programs doesn't earn  
special rules, refusal paths or long test lists: that is bloat (clean-compiler-first). Before spending time on one ask:  
- Does it appear in the wild, in samples, user code or other languages' bug reports?  
- Would a wrong reading go unnoticed? A type error at once is cheap, a plausible wrong value is not  
  (refuse, never guess).  
- Do the general rules already give an answer? Then that answer stands, however odd it looks.  
If the case is only constructed, write it down here in one line, maybe with an existing fix-it, and move on.  

# Solved  

See [Solved elsewhere](Solved-elsewhere.md) for comparisons with other languages.  
You may not be aware, but in other languages, you might stumble upon these questions with wrong answers.  
.1 + .2 == .3 ?  Wax : see below  

How to read the entries: **offending language**: `one-liner` → *its wrong answer*; then what Wax does.  
<!-- Every Wax answer below was produced by running the real compiler (`target/debug/wax eval …`, WASM GC round trip):  
* `probes/footguns/footguns.sh` evaluates all cases in `probes/footguns/cases.wax`, output in `probes/footguns/results.txt`  
* `tests/probe_footguns.rs` pins the Solved entries as `is!` tests; its `#[ignore = "next"]` tests are the NOT YET entries with a clear intended answer  

Only entries whose Wax answer was verified are listed here; everything else is under ## Events, signals and channels  
Verified 2026-10-06 with `wax eval` ([[signal]], notes/signals.md). -->  

### Event emitted before its listener exists  
**Node**: `emit` in a constructor before the caller's `.on(…)`; **DOM**: `img.onload` set after `img.src` → *the event is missed*  
Wax: handlers are program-wide, like function definitions: `emit ping; on ping { print "got it" }` prints `got it`.  

### Handlers capturing a loop variable  
**JS `var`**: `for (var i…) el.onclick = () => use(i)` → *every handler sees the last i*  
Wax: a handler made in a loop keeps its own iteration's variable (P70c):  
`fs = 0; for i in 1 to 3 { on click { fs += i } }; emit click; fs → 6`.  

### Writing the loop's name  
**C, JS**: `for (i = 1; i <= 5; i++) { i += 10 }` → *the loop runs once*  
Wax: writing the loop's name changes only this round, the next round takes the next item:  
`rounds = 0; for i in 1 to 5 { i = i + 10; rounds += 1 }; rounds → 5`.  

### Stale state in handlers  
**React**: a `useEffect` listener reads the state of the render that subscribed it  
Wax: a handler reads variables when it runs: `x = 1; on ping { print x }; x = 2; emit ping` prints `2`.  

### A listener that writes what it watches  
**Vue**: "Maximum recursive updates exceeded"; **React**: `setState` in an effect on that state → *endless loop*  
Wax: a listener's own writes do not run it again: `x = 0; on change x { x = x + 1 }; x = 1; x → 2`.  

### Removing a listener while the event is dispatched  
**Hand-written emitters** that splice the array they iterate → *the next listener is skipped*  
Wax: `n = 0; h = on tick { n += 1; remove h from listeners of tick }; on tick { n += 10 }; emit tick; emit tick; n`  
→ `21`: the second listener runs both times.  

### Removing an anonymous listener  
**DOM**: `removeEventListener("click", () => f())` or `f.bind(this)` → *removes nothing, silently*  
Wax: only a named handler can be removed, by its name: `h = on alarm {…}` … `remove h`, short for  
`remove h from listeners of alarm`: a listener knows what it listens to, `alarm = whenever t > 30 {…}` … `remove alarm`  
too (`clear listeners of alarm` removes all).  

### Synchronous or asynchronous dispatch?  
**Node** `emit` and **DOM** `dispatchEvent` are synchronous, promises are not → *code assumes the wrong order*  
Wax: one rule, synchronous in declaration order: `on e { print "handler" }; print "before"; emit e; print "after"`  
prints `before handler after`. An event emitted in a task reaches the program's handlers at its next check point  
(await, loop start, end of the run).  

### A change that is no change  
**Many watchers** fire on every assignment  
Wax: `on change x` runs only when the value differs (`x = 1; on change x {…}; x = 1; x = 2` runs once); `on set x`  
runs at every write. `once e {…}` runs at the first emit only.  

### Events or errors?  
**Node**: `emit("error")` without a listener throws; **Common Lisp** `signal` vs `error`; one word for both makes adding  
a handler somewhere change what every raise means  
Wax <!-- P163 -->: `emit alarm{…}` (or `send alarm{…}` without `to`) sends an event: the `on alarm` handlers run and the  
program goes on; an emit nobody handles does nothing. `raise` and `throw` are errors only: `on alarm {…}` never  
catches `raise alarm`, and says so ("`raise alarm` is an error, `emit alarm` sends the event"). `fire`, `trigger`  
and `signal` work as `emit` with a note. A task failing that nobody awaited ends the run with its error:  
`go { 1/0 }; sleep(50 ms); 0 → Error("task go block 1: divide by zero")`.  

### Handlers share one mutable event  
**DOM**: one listener changes the event object, the next sees the change  
Wax: each handler gets the event as emitted: `seen = 0; on e { event.x = 2 }; on e { seen = event.x }; emit e{x:1}; seen → 1`.  

### A change through a method is not seen  
**Vue 2**: `arr[i] = v` is not reactive; **React**: state mutated in place does not re-render  
Wax: `x.add(v)` (`append`, `push`, `insert`, `pop`, `remove`) is a write of x:  
`n = 0; x = [1]; on change x { n += 1 }; x.add(2); n → 1`.  

### Misspelled event names  
**Node**: `emitter.on("conect", …)` → *never fires, silently*  
Wax: `on conect {…}` with nothing emitting conect is a warning, "nothing emits conect, so this handler never runs;  
did you mean connect?", and the handler is dropped. Page and system events (`on click`, `on interrupt`) come from  
outside and stay quiet.  

### What a signal handler may do  
**C/POSIX**: a signal handler may only call async-signal-safe functions (`printf`, `malloc` → *deadlock*)  
Wax: `on interrupt {…}` is ordinary code, run at the program's next check point (a loop start, a sleep cut short),  
never in the middle of a statement <!-- tests/control/test_system_signals.rs -->.  

### Level or edge: when does a condition watcher run?  
**Watchers that fire at every write while the condition holds** spam their handler, also for writes that changed  
nothing  
Wax: `whenever cond {…}` runs each time the condition becomes true <!-- P156, decided 2026-10-06 -->:  
`x = 0; n = 0; whenever x > 5 { n += 1 }; x = 6; x = 7; x = 3; x = 8; n → 2`; also inside functions, as a named  
listener and on `shared` values (`test_event_footguns.rs`). The other behaviours have their own forms:  
What to write for the other behaviours (each checked with `wax eval`):  

| you want | write | with `x = 0; x = 6; x = 7; x = 7; x = 3; x = 8` |  
|---|---|---|  
| each time the condition becomes true | `whenever x > 5 {…}` | runs 2 times (6, 8) |  
| at every change while it holds | `on change x { if x > 5 {…} }` | 3 times (6, 7, 8) |  
| at every write while it holds | `on set x { if x > 5 {…} }` | 4 times (6, 7, 7, 8) |  
| repeatedly, as long as it holds | `on every 1 second { if x > 5 {…} }` (a timer), or a loop `while x > 5 {…}` | |  

### Signals: hidden and conditional dependencies  
**Solid**: a read after an `if` or inside a helper is not tracked until it runs once; **Vue**: a destructured ref loses  
reactivity  
Wax: dependencies are found at compile time, through `:=` values and called functions:  
`g() := x * 2; x = 1; n = 0; whenever g() > 5 { n += 1 }; x = 3; n → 1`;  
`d := if flag then x else y` follows flag, x and y. `y = x` copies the value, which does not follow x;  
`y := x` derives a value that follows x.  

### Signals: derived values and listeners in functions  
Wax: a `:=` value read in a method's argument is its value (`a = 1; b := a * 2; xs = []; on change a { xs.add([b, a]) }; a = 2; xs → [[4 2]]`);  
a listener made in a function changes the program's variables and subscribes at every call, loops included  
(`n = 0; watch(s) := on change s { n += 1 }; x = 1; for i in 1 to 3 { watch(x) }; x = 2; n → 3`).  

### Signals: a new object with the same content  
**React, Vue**: a fresh object with equal fields counts as a change  
Wax: `on change` compares by value: `p = {age: 1}; n = 0; on change p { n += 1 }; p = {age: 1}; n → 0`.  

### Events emitting each other forever  
**Any emitter**: `a` handler emits `b`, `b` handler emits `a` → *stack overflow at run time*  
Wax: handlers that emit each other without a condition are a compile error naming the cycle:  
`on a { emit b }; on b { emit a }; emit a` → "endless emit loop: on a emits b, on b emits a; emit one of them under a  
condition". An emit under `if` or in a `once` handler breaks the cycle.  

### Listener leaks  
**Node**: `MaxListenersExceededWarning`; **React**: an effect without cleanup subscribes at every render  
Wax: a handler in a block subscribes each time the block runs (by design); in a loop it gets a got-it note:  
`n = 0; for i in 1 to 100 { on tick { n += 1 } }; emit tick; n → 100`, with "a handler in a loop subscribes once per  
pass: each emit tick runs all of them; subscribe before the loop unless that is meant".  

### Channels: deadlocks, closing, ranging  
**Go**: "all goroutines are asleep - deadlock!", send on a closed channel panics, closing twice panics, `range ch`  
over a channel nobody closes hangs  
Wax <!-- P155, native build -->: `ch = channel(); go { ch.send(42) }; ch.receive() → 42`; `for v in ch {…}` receives  
until the sender's `ch.close()`. A receive or send while no task is left to answer is an error naming it  
("ch.receive() waits forever: no task is left to answer it"), a send on a closed channel and a second close are  
errors, tasks still waiting when the program ends stop. `chat = channel "chat"` is the machine-wide channel with the  
same words. The playground runs local channels too (SharedArrayBuffer and Atomics.wait between its task Workers).  

### Signals: listening to an expression  
**Vue**: `watch(() => b + c, …)` needs a getter, a plain `b + c` is watched once  
Wax: `on change b + c {…}` watches the expression as a `:=` value of its own:  
`b = 1; c = 2; n = 0; on change b + c { n += 1 }; b = 5; c = 2; b = 7; n → 2` (`on set b + c` runs at every write).  

### Coalesced signals  
**Unix**: two SIGCHLD before the handler runs → *one handler call*  
Wax: `on set` of a `shared` value runs once per write, also for writes a task made between two polls (each shared  
value counts its writes): `shared n = 0; count = 0; on set n { count += 1 }; job = go { for i in 1 to 5 { n += 1 } };  
await job; sleep(50 ms); count → 5`. `on change` compares values and still sees the latest one.  

### Names HTML and LaTeX spell differently  
**HTML vs LaTeX**: `&circ;` is the letter ˆ, `\circ` the ring operator ∘; `&cdot;` is ċ, `\cdot` is ⋅  
Wax ([[uniscript]]): the LaTeX reading wins, except for Latin letters with a diacritic, which take the HTML one; a  
Unicode name ranks above both:  
`"\:circ \:ocirc \:tilde \:cdot" → "∘ ô ~ ⋅"`.  
The table of names is lib/entities.tsv.  
(test/parser/test_entity_table.pairs.wax)  

### Tiny surprises  
Harmless, but newcomers notice them: `.0` is an exact number, not a float (`type(.0)` → nat), and a character is a  
text too (`'A' is char → yes`, `'A' is text → yes`; its number `ord('A')` is a codepoint).  

`x is T` asks whether x can be a T without loss, not what its type is: `.0 is float`, `3 is float` and `3 is i32` are  
yes; `2.5 is int` and `3_000_000_000 is i32` are no, and so is an int past 2^53, which no float holds exactly. Where  
`is` holds, the branch reads x as that T. `type(x)` stays exact.  

<!-- NOT YET. -->  

### Integer division  
**C, Java, Go, Python 2**: `7/2` → *3*  
Wax: `7/2 → 3.5`. `/` is always division; truncation must be asked for. (`test_division_is_not_truncating`)  
Integer division is `/!`, Euclidean like `%`: `7 /! 2 → 3`, `-7 /! 2 → -4`, `7 /! -2 → -3`, `x /!= 2` divides in place. Julia's `÷` and `÷=` are beautiful synonyms and give a newcomer note that `/` is plain division. `//` is always a comment: a `7//2` meant as Python's floor division warns naming `/!`, and `wax fix` rewrites it. (`test_int_division`)  

### Sum of quotients truncated  
Wax's own bug, fixed: `1/4+1/4 → 0` while `1/4+1/4 == 0.5 → 1`; the sum's result type was inferred as Int and truncated on return.  
Wax: `1/4+1/4 → 0.5`: type inference knows `/` never yields an Int (`analyzer::arithmetic_kind`). (`test_sum_of_quotients_is_not_truncated`)  

### Decimal fractions  
**Python, JS, Java, C, …**: `0.1 + 0.2 == 0.3` → *false* (`0.30000000000000004`), `1/3*3 == 1` → *false* in some cases  
Wax: a decimal literal is a float, divisions of integers are exact:  
`0.1+0.2 == 0.3 → no` with the warning "use ≈", `1/10 + 2/10 == 3/10 → yes`, `1/3 + 1/3 → 2/3`, `1/3*3==1 → yes`,  
`2^-2 → 1/4`. `exact x = 0.1` or `0.1l` keeps a decimal exact.  
Other floats: `sin` and other transcendental functions, `sqrt` of a non-square, fractional powers, host values  
(`mouse_x`, time, audio samples), `as float` and e-notation (`1.5e-7`). A float spreads to what it meets, only where it  
meets it: `mouse_x + 1/2` is a float; `==` warns only when a float is involved, fix: use `≈`.  
Footgun kept small: exact math is slower than f64 in a hot loop, so a host value or `as float` puts a pixel or sample loop on  
floats (a finger-paint stroke 3.3 → 0.3 ms).  
An Int handle may point at a `$Ratio` next to the `$BigInt`s, so integers keep the i64 fast path and only the slow paths  
see ratios <!-- src/wasm_emitter/exact.rs -->. `x /= y` keeps an integer `x` an integer (truncating), `as int` truncates a ratio.  

### NaN and infinity  
**IEEE 754 everywhere**: `NaN == NaN` → *false*, `1/0` → *Infinity*, `sqrt(-1)` → *NaN*, and NaN poisons all later math quietly.  
Wax: exact numbers (ints and ratios) raise `divide by zero`, an error `try` catches: `1/0`, `-1/0` and `0/0` are  
`Error("divide by zero")`, `try 1/0 else 0 → 0` <!-- decision footgun-divzero, P66 -->. A computed IEEE float keeps IEEE:  
`x = 1.0 as float; x/0 → inf`, `x = 0.0 as float; x/0 → NaN`, and NaN never equals itself (`y == y → no`).  
`sqrt -1 → ⅈ`, the exact imaginary unit, not NaN.  

### Octal literals  
**C, Java, sloppy JS**: `010` → *8*  
Wax: `010 → 10`. A leading zero never switches the base; bases are explicit (`0x10 → 16`). (`test_leading_zero_is_not_octal`)  

### Loose equality  
**JavaScript, PHP**: `1 == "1"` → *true* (and `"0" == false` → *true*)  
Wax: `1 == "1"` is refused: a number is never a text, so the comparison is a mistake. Write `1 == "1" as int`.  

### Integers silently becoming doubles  
**JavaScript, JSON parsers**: `9007199254740993` → *9007199254740992*  
Wax: `9007199254740993 → 9007199254740993`; integers are 64 bit, not doubles. (`test_integers_beyond_double_precision`)  

### 32 bit overflow  
**Java, C#, C (`int`)**: `2147483647 + 1` → *-2147483648*  
Wax: `x=2147483647;x+1 → 2147483648`. (64 bit: see Integer overflow below.) (`test_integers_beyond_double_precision`)  

### Power associativity  
**Excel, some calculators**: `=2^3^2` → *64*  
Wax: `2^3^2 → 512`, right associative like mathematics. (`test_power_is_right_associative`)  

### Automatic semicolon insertion  
**JavaScript**: `x = 1⏎-1` → *x == 0* (no semicolon is inserted before a line starting with `-`; likewise `return⏎{a:1}` → *undefined*)  
Wax: `x=1⏎-1⏎x → 1`. A newline ends the statement. (`test_newline_ends_statement`)  

### Braceless call grabbing too little  
**Ruby, Haskell-style juxtaposition** ([wiki/Bad.md](wiki/Bad.md) feared it): `fibonacci number-1` read as *(fibonacci number)-1* → infinite recursion  
Wax: `f := it*10; f 3-1 → 20`, the call takes the whole argument expression `f(3-1)`. (`test_braceless_call_takes_whole_argument`)  
As an operand the call stays inside it: `1 + count xs` is `1 + (count xs)`.  

### Parameter shadowing  
**Many languages** accidentally read the outer variable when a parameter has the same name.  
Wax: `x=1;f(x):=x*2;f(5)+x → 11`, the parameter shadows, the outer `x` is untouched. (`test_parameter_shadows_outer_variable`)  
A local variable or parameter named like a library word hides it only in its own function:  
`f() := { words = ["a" "b"]; words#1 }` gives "a", while `words("a b")` elsewhere still splits the text.  
A local named like a type word hides the type too: after `symbol = "+"`, `x is symbol` compares with the text "+" instead of  
testing the type. Binding a local to a type word will warn, with the hint "name it e.g. op" <!-- card binding-local -->.  

### A variable named it  
`it` is the parameter a block names without declaring it ([[it]]): `square := it * it`, `map [1 2 3] {it*it}`. A  
variable named `it` would turn the code around it into such a block, so wax refuses `it = 1` with the fix-it "it is  
a block's parameter; name the variable otherwise".  

### "0" is falsy  
**PHP, Perl**: `if ("0")` → *false*  
Wax: `if "0" {1} else {2} → 1`; only the number `0` is falsy: `if 0 {1} else {2} → 2`. (`test_zero_string_is_truthy`)  

### Undefined variables  
**JavaScript**: `a + 1` → *NaN*; `a = 1` in sloppy mode silently creates a global; **Perl/PHP**: *0*/warning  
Wax: `a+1` → compile error `Undefined variable: a`. (`test_undefined_variable_is_an_error`; an Error value with its line and column)  

### Unary minus and power  
**Excel, bash**: `=-2^2` → *4*  
Wax: `-2^2 → -4`, as in mathematics and Python; unary minus binds weaker than `^` but tighter than `*`  
(`-2*3 → -6`, `(-2)^2 → 4`). (`test_negative_power_precedence`, `test_negative_literals_after_power_fix`)  

### `not` vs comparison  
**C**: `!1 == 2` → *0* (`(!1) == 2`)  
Wax: `not 1==2 → true`, also `!1==1 → false`: `not` binds weaker than comparisons, tighter than `and`/`or`  
(`not 1==2 and 2==2 → true`). (`test_not_binds_weaker_than_comparison`)  

### `&` and `|` vs comparison  
**C**: `3 & 4 == 4` → *1* (`3 & (4==4)`); **Python**: *False* (`(3&4)==4`)  
Wax: `&` and `|` are the logical `and`/`or` of truth values and combine the bits of whole numbers ([wiki/&.md](wiki/&.md)), and a symbol form next to an ungrouped comparison is  
an error, neither C's nor Python's reading is picked silently: `3 & 4 == 4 → `ambiguous: `&` mixed with a comparison …; fix: 3 & (4 == 4)  
or (3 & 4) == 4``, also `1==1 | 2==3`. Grouped `(1==1) | (2==3)` and the word forms `1==1 and 2==2`, `1==2 or 2==2 → true`.  
(`test_logic_binds_weaker_than_comparison`, `test_symbolic_logic_next_to_comparison_needs_grouping`)  
<!-- Decision: diagnostic for the ungrouped mix (since operator-shall, 2026-10-13, `&` of whole numbers is bitwise; alternatives then: `&` logical and weaker than `==`, answer `true` silently  
as in C; `&` bitwise and tighter than `==`, answer `false` as in Python, breaks wiki/&.md and `square & print` composition). -->  

### Chained comparison  
**C, JS**: `3 > 2 > 1` → *false* (`true > 1`)  
Wax: `3>2>1 → true`, `1<3<2 → false`: mathematical chaining as in Python, `a<b<c` means `a<b and b<c` (also with `<=` `>=`); `==` and `!=`  
chain among themselves the same way, `1+1 == 2 == 2 → yes`, but never with `<` <!-- user, 2026-10-03 -->: `1<2==2` is  
`(1<2)==2 → false` and `1<2 == 2<3` compares the two results. A chain of truth values reads two ways and is refused:  
`p == q == r`, fix: `(p == q) == r` or `p == q and q == r`. Explicit grouping does not chain: `(3>2)>1 → false`.  
(`test_chained_comparison`, `test_equality_never_chains`)  

### Assignment in a condition  
**C, JS**: `if (x = 2)` → *always true, x overwritten*  
Wax: `x=1;if x=2 {3} else {4} → 4` and `x` stays `1`; `if 1=2 {3} else {4} → 4`. Inside an `if`/`while` condition  
`=` is comparison ([wiki/Bad.md](wiki/Bad.md) "assignment, declaration, comparison"); a `{block}` or the `:` branch  
inside the condition assigns again. (`test_equals_in_condition_compares`)  

### Increment  
**C**: `i++ + i++` → *undefined behaviour*  
Wax: `x=1;x++;x → 2`, `i=1;++i → 2`, `i=3;--i;i → 2`. As [wiki/equality.md](wiki/equality.md) says, `++` is immediate,  
so `i++` and `++i` are the same. (`test_increment_changes_variable`, `test_prefix_increment`)  

### Braceless call as operand  
Wax: `f := it*10; 1 + f 3 → 31`: a braceless call is a valid operand of `+ - * /` (`2 * f 3 → 60`). (`test_braceless_call_as_operand`)  

### An operator glued to brackets is a call  
**JavaScript**: `-(3).toString()` → *-(3).toString()*, the member access first  
Wax: an operator glued to the brackets after it, with nothing glued before it, is called like any `f(x)`: `#(xs).y`  
is `(#(xs)).y`, `-(3).squared` is 9, `not(x).y` likewise. Write the other reading so: `#xs.y` or `#((xs).y)`. The same  
rule reads a definition of an operator, `+(a, b) := …` <!-- user 2026-11-19 -->.  

### Braceless argument extent  
**Ruby**: `square 3 + square 3` → *square(3 + square(3))*; **Haskell**: `f 3-1` → *(f 3)-1*  
Wax: a braceless argument takes arithmetic and ranges and stops at comparisons and logic, as operand the same as at statement level:  
`f := it*10; 1 + f 3-1 → 21` <!-- was `30`, `(1 + f 3) - 1` -->, `2 * f 3-1 → 40`, `f 3-1 > 15 → true`, `y = sum 1..4 → 6`. A second braceless call inside  
the argument is an error with both readings as fix-it ([wiki/precedence.md](wiki/precedence.md) "Ambiguous mixing of function and operator"):  
`square 3 + square 3 → ambiguous braceless call …; fix: square(3) + square(3) or square(3 + square(3))`. The recursive case of  
[wiki/Bad.md](wiki/Bad.md) `fib := it<2 ? it : fib it-1 + fib it-2` <!-- was `Undefined variable: it` --> → `fix: fib(it - 1) + fib(it - 2) or  
fib(it - 1 + fib(it - 2))`; a function defined with `:=` takes an identifier argument in any position: `fac := it<2 ? 1 : it * fac it-1; fac 5 → 120`.  
`print a == b` prints the comparison: reading it as (print a) == b would compare what print gives, nothing, so that is no reading.  
(`test_braceless_argument_extent_is_consistent`, `test_braceless_call_in_argument_is_ambiguous`, `test_braceless_recursive_call_takes_identifier_argument`)  
<!-- Decision: the argument extends over arithmetic and a nested braceless call in it is a diagnostic; this is the reading of the  
wasp test suite (`3 + id 3+3` → 9, `1+2 + square 3+4` → 52) and the only one that keeps `f 3-1` the same in every position  
(alternatives: argument is one atom (Haskell, the old operand behavior, contradicts statement level); diagnostic for any operator  
after a braceless argument (rejects the solved `f 3-1`); whitespace-sensitive extent `f it - 1` vs `f it-1` ([wiki/Bad.md](wiki/Bad.md) warns  
against significant whitespace)). Not yet: multi-parameter functions at statement level keep the list form, `add 3 4 > 5` passes  
the comparison as last argument. -->  

### log vs print  
log is logarithm, use print or puts to display text  
log(x:text) := puts x⏎  Possible thanks to overload, but don't do it!  

### Hidden side effects / "pure" functions that are not  
**Every mainstream language**: a helper deep in the call tree prints, logs or phones home and nothing says so.  
Wax: `square(x) := print(x)⏎effects of square` → `IO`, found along the call chain without a word  
written, and a proof about `square` is refused: `square is not pure: IO via square → log → puts`.  
Writing `! Pure` beside the result type states the claim, and the compiler checks it: `square(x) ! Pure := print(x)` is refused,  
"square is declared ! Pure but has IO via square → print".  
Effects are inferred along the call chain  
A module without IO calls has no WASI import at all (maybe indirect, through modules) and *cannot* do IO  
<!-- [DESIGN.md → Effects as enforced capabilities](DESIGN.md#effects-as-enforced-capabilities) -->.  
(`test_hidden_side_effect_is_rejected`, <!-- tests/test_effects.rs -->)  

### Integer overflow  
**C, Java, Go, Rust --release**: `INT64_MAX + 1` → *INT64_MIN*; `x*x` for `x = 3037000500` → *-9223372036709301616*; **Java**: `Math.abs(Long.MIN_VALUE)` → *negative*  
Wax: Types Number, num, rational, exact are unbounded  
Numbers are typed with the safe types by default  
i64 [[fast]] path wraps or overflows, in fast mode we don't care!  
`2^100 → 1267650600228229401496703205376`. Wrapping is an explicit opt-out: `(2^63) as! i64 → -9223372036854775808`; `(2^63) as i64` is an error that can be caught.  
`law square(x) >= 0` now holds at runtime; `law` still turns a false property into a loud failure:  
`dec(x) := x-1⏎law dec(x) >= 0⏎dec(0) → Error('law (dec x)>=0 violated: counterexample x=0')`  
<!-- [DESIGN.md → Progressive verification](DESIGN.md#progressive-verification-law) -->.  

### Big literals  
**JS**: `100000000000000000000` → *1e+20* (a double);  
Wax: `100000000000000000000 → 100000000000000000000`, round-trips exactly.  

### Scientific notation and digit separators  
**Python/JS/Rust**: `1e3 → 1000.0`, `1_000_000 → 1000000`  
<!-- Wax before 9682281d: `1e3` → the list `1 e3`,  
`1_000_000` → the list `1 _000_000`, `.1` → parse error: silently parsed as something else. -->  
Wax: `1e3 → 1000`, an exact integer like the literal it abbreviates (`1e20 == 100000000000000000000 → true`);  
`1.5e3 → 1500`, `2E-3 → 0.002` (floats); `1_000_000 → 1000000` (`_` only between digits); `.5+1 → 1.5`, `-.5+1 → 0.5`,  
while `[.1 .2]` stays a two-element list. `2em`, `1e`, `1_` are not numbers.  
(`test_scientific_notation`, `test_scientific_notation_forms`, `test_digit_separators`, `test_leading_dot_literal`)  

### Proof model matches unbounded integers  
**A prover over a mismatched numeric type** can prove statements the runtime violates or reject statements it satisfies.  
Wax proves a law over the unbounded `int` the program runs: `law square(x) >= 0` is both true at runtime for `3037000500` and proved universally.  
Explicit `as! i64` values still wrap. Details in [[law]].  
(`test_proof_model_matches_unbounded_int`, `tests/test_law.rs`)  

### Closures capturing loop variables  
**Python, JS `var`, Go < 1.22**: `[lambda: i for i in range(3)]` → all return *2*  
Wax: free variables are read at call time (Python's late binding, [[charged]] §3). A free variable that **changes**  
after the definition must be declared `global` in the reading function; otherwise the  
change is a compile error where a later call would see it:  
`x=1;f(y):=x+y;x=5;f(1)` → error "f reads x … declare `global x` in f"; with `global x=1;f(y):=x+y;x=5;f(1) → 6`.  
A free variable that never changes needs no declaration: `x=1;f(y):=x+y;f(1) → 2`. Lists and texts work the same  
(`xs=(1 2 3);f(i):=xs#i;f(2) → 2`); mutating them after the def also needs `global`.  
A variable the compiler makes global for such a late read stays read-only to the other functions: their fresh `x = …`  
(and any `let x = …`, even beside a declared `global x`) is their own local, so a function of one used file never  
changes a same-named variable of another: `g() := op.call; op = {call: 16}; f(n) := { op = n; op }; f(5) + g() → 21`.  
A loop variable and a `let` are the function's own, never a global of that name:  
`global view = 7; cleared() := { for view in [1, 2] { }; 0 }; cleared(); view → 7`. A function changes a global another  
file declares only where it declares it `global` too; `view = 3` alone is refused, naming both readings (`let view = 3`  
for its own, `global view` to change the other file's). <!-- Decision: loop-locals. -->  
Loop variables need no declaration: a function created inside a loop captures that iteration's value, so the classic  
footgun does not apply:  
`fs = []; for i in 0..3 { fs.add(x => x + i) }; fs#1(0), fs#2(0), fs#3(0) → 0, 1, 2` (Python: 2, 2, 2);  
`x=0;r=0;i=0;while i<3 { i+=1; x=i; f(y):=x+y; x=100; r+=f(0) }; r → 6` (shared late binding without per-iteration: 300).  
(`test_closures_capture_values`, `test_closures_in_loop_capture_each_iteration`, `tests/functions/test_late_binding.rs`)  
<!-- Decision: late binding with an explicit `global`/`nonlocal` for any free variable that changes after the definition  
([[charged]] §3, revising the earlier capture-by-value D7/#33); loop variables are captured per iteration so this  
footgun stays closed. Default arguments stay evaluated per call (see Mutable default arguments below).  
(alternatives: silent late binding like Python — the loop footgun returns; snapshotting free variables with no  
`global` path — hides dependency on later state; no capture at all.) -->  

### A rule capturing the program's names  
**C macros, Lisp `defmacro`**: `#define SWAP(a, b) { int t = a; a = b; b = t; }` then `SWAP(t, x)` → *the macro's `t`  
is the caller's `t`*; a macro calling `list` breaks where the caller named a variable `list`  
Wax: a rule is hygienic. The names its template assigns are its own, and the words it calls are the library's,  
whatever the program names its variables and parameters:  
`f(first: int) := { total = 0; for x in 1 to 3 { total += x }; total + first }; f(10) → 16`, though the `for … to`  
rule counts with a name `first` of its own, and `f(map: int) := [x * 2 for x in [1, 2]]; f(3) → [2, 4]`, though the  
comprehension calls `map`. A program's function taking a type the program declares extends the word the rule calls:  
`class Bag { items: list<int> }; walked(b: Bag) := b.items; for x in Bag([4, 5]) { print x }` prints 4 and 5.  

### Mutable default arguments  
**Python**: `def f(a=[]): a.append(1); return a` → second call returns *[1, 1]*  
Wax: a default is an expression evaluated at every call that omits the argument, so each call gets a fresh value:  
`def f(a=(0 0)){ a#1 = a#1 + 1; a#1 }; f()+f() → 2` (shared default: 3). A parameter takes the kind of its default  
(list, text, float), untyped parameters stay Int. (`test_default_argument_is_fresh_per_call`)  
<!-- Decision: defaults are evaluated per call, at the call site (alternatives: evaluate once at definition, Python's choice,  
safe only once value semantics / copy-on-write lands). -->  
<!-- Still open: `a.add(1)` on a list is a no-op today (`a=();a.add(1);a` panics, `pixel.add(5)` does not grow `pixel`), see the lists tests. -->  

### A shared object written with :=  
`:=` is charged, evaluated at every use ([[assignment]]), so `generator := Random(seed: 42)` builds a new Random at  
each mention and every `generator.next()` gives the same first number. One shared value is a variable:  
`generator: Random = Random(seed: 42)` (lib/random.wax keeps its shared generator so).  

### Date guessing in data  
**Excel**: typing the gene name `SEPT2` → *2-Sep*  
Wax: `SEPT2` → symbol `SEPT2`; no date or unit guessing when reading data.  

### The Norway problem  
**YAML 1.1**: `country: NO` → *country: false*  
Wax: `wax data` / `parse_data("country: NO") → country:NO`; `answer: yes → answer:yes`; `[de gb no]` stays three symbols.  
In data only JSON's words `true`, `false`, `null` (and glyphs like `✔`, `⊥`, `ø`) are literals. (`test_norway_problem_in_data`)  
<!-- Decision: code and data differ, as in wiki Todo.md "norway-problem" solution 1 (symbol vs expression context): in code  
`yes`/`no` stay the documented boolean aliases (`wax 'country: NO' → country:0`, quote `'NO'` there); in data (the  
parse-only path) every English word except `true`/`false`/`null` is a symbol, so aliases `yes`, `no`, `on`, `none`, `pi`  
never change foreign data. (alternatives: drop `yes`/`no` everywhere (breaks the documented alias, `peq!("no",Empty)`);  
case-sensitive aliases only (still turns lowercase `no` into false); a `%w[de gb no]`-style symbol list syntax.) -->  

### Numbers that are not numbers  
**YAML, Excel, CSV importers**: `version: 1.10` → *1.1*, `zip: 01234` → *1234*  
Wax: `parse_data("version: 1.10").serialize() → version:1.10`, `zip: 01234 → zip:01234`, `0xFF` and `1_000` too:  
a number whose value prints differently keeps its source text in `Meta` (`Node::source_literal`), and serialization prints it.  
The value is still the number 1234. (`test_data_keeps_number_literals`)  
<!-- Decision: the literal stays a number with its spelling kept in `Meta` (DESIGN.md: metadata rides along, the value stays  
exact); code keeps evaluating `010` → 10 (Octal literals above). (alternatives: leading-zero / trailing-zero literals  
become text unless a numeric type is expected (breaks `010` → 10 and makes the type depend on spelling); require quoting.) -->  

### Data that executes  
**Early JS `eval(json)`, YAML `!!python/object`, pickle**: loading data runs code  
Wax: `wax data <file>` and `wax::parse_data` read `.wasp` data without evaluating it (`secret = fetch …` comes back as  
the text of the call). Evaluating foreign data goes through `wasm_emitter::eval_untrusted`, which runs with an empty  
capability set: a program resolving any host, WASI or FFI call (`puts`, `fetch`, `use m;floor`) is an error before it is  
compiled; pure code (`x:=3;x*x` → 9) runs. Plain `eval` still grants the capabilities the program's effects need  
(`tests/test_effects.rs::test_imports_follow_effects`). (`test_data_does_not_execute`)  

### Memory-safety classics: use-after-free, double free, dangling pointers  
**C, C++**: `free(p); p->x` → *undefined behaviour*  
Wax: by construction. Nodes are WASM GC structs and the surface language has no pointers, no `free`, no pointer  
arithmetic; the WASM sandbox traps any access outside linear memory, and indexing is bounds checked (next entry).  

### Index out of range / negative index  
**C**: `a[3]` on 3 elements → *undefined behaviour*; **JS**: *undefined*; **Python**: `a[-1]` wraps silently  
<!-- Wax before: `x=[1 2 3]; x[3]` → the unevaluated program text `x=[1 2 3]; x#4`; `x#0 → 1`, `x[-1] → 1`, `"ab"#5 → ''`. -->  
Wax: `x=[1 2 3]; x[3]`, `x#0`, `"ab"#3` and `x#4=0` → an error starting with 'index out of range', followed by the failed condition. Every list and text  
index is checked at runtime; the trap becomes an error value instead of the program text. `x[-1]` and `x#-1` are the last item, as in Python. <!-- Not yet: the error carries no  
source span, and `#-1` (last element, only if spelled so) is not implemented, so it is an error too. -->  
(`test_index_out_of_bounds_is_an_error`)  

### Parsing numbers from text  
**C `atoi`, PHP**: `atoi("12a")` → *12*, `(int)"abc"` → *0*  
<!-- Wax before: `int("12a") → 0`, `float("1.5x") → 0.0`, `int("123456789012345678901234567890")` → a truncated double. -->  
Wax: `int "12a"`, `float "1.5x"`, `int "" → Error('invalid number')`; only a text that is one whole number literal  
converts (`int " -12 " → -12`, `int "2.7" → 2`, big literals stay exact). <!-- Not yet: the error aborts the program  
instead of being a recoverable `Result` ([DESIGN.md → Effects](DESIGN.md#effects)), and runtime (non-literal) text is not converted at all. -->  
(`test_invalid_number_text_is_an_error`)  

### Aliasing  
**Python, JS, Java**: `a=[1]; b=a; b[0]=9; a` → *[9]*  
Wax: the same, as in Python: lists, maps and instances are shared ([[list]]). After `ws = zs; ws#2 = 8`, zs has 8 at  
#2; after `q = p; q.x = 5`, p.x is 5; a function that adds to its list parameter changes the caller's list.  
`x.copy()` copies. A function that changes its argument may say so with a name ending in `!` (`sort!(xs)`, `add!(xs, 3)`);  
the compiler checks that claim ([[function]]).  

### String + number  
**JavaScript**: `"5" + 3` → *"53"*, `"5" * 3` → *15*  
Wax: a text and a number join in either order, `"a" + 3 → "a3"`, `1 + "x" → "1x"`; a text that spells a number joins  
as a text too, `"5" + 3 → "53"`, with a warning that "5" spells a number; `int("5") + 3 → 8`.  

### Lists and arithmetic  
**Python**: `[1,2,3]*2` → *[1,2,3,1,2,3]*; **NumPy**: *[2,4,6]*; **JS**: `[1,2]+[3]` → *"1,23"*  
<!-- Wax before: `[1 2]+[3] → 5`, `[1 2 3]*2 → 6` (the list was evaluated as a statement sequence: its last item). -->  
Wax: `[1 2]+[3] → [1 2 3]` (`list_concat` copies the left cells and shares the right list, `a+b` leaves `a` unchanged);  
`[1 2 3]*2 → Error('type error: list * int: lists only concatenate with lists (+), element-wise arithmetic needs an explicit map')`,  
element-wise lifting only through a law-governed rule ([wiki/broadcasting.md](wiki/broadcasting.md)).  
`[1 2 3]+4` appends: `[1 2 3 4]`, and `xs += 4` appends in place . The  
reason it was refused, NumPy's broadcasting (add 4 to each element), has its own spelling: `[1 2 3] .+ 4` (also `.-`  
`.*` `./`). A list on the right concatenates, `[1 2 3] + [4 5]`; a one-item list, `xs += [4]`, hints that the brackets  
are not needed. <!-- Not yet implemented (card xs-item): today `[1 2 3]+4` is still the type error naming both forms. -->  
`./` glued to what follows, not to an operand before it, is a file path <!-- card play-mozart -->: `play ./mozart.mp3`,  
`xs ./2` is the list `[xs "./2"]`; divide each with a space, `xs ./ 2`, or glued to the operand, `xs./2`. In practice  
a mild footgun: values divided element-wise (number lists, vectors) rarely meet code that handles paths, so a wrong  
reading shows up at once as a type error. Paths are written as these literals, not quoted texts <!-- decision path-literals-preferred --> ([[significant-whitespace]]). A list variable plus a number  
(`pixel + 4`, the ignored `test_array_operations`) stays a type error.  
`1 -1` (a space before the sign, none after) asks list or arithmetic; unanswered it is the list `[1 -1]` with a warning,  
the subtraction is written `1 - 1`. Only after a number literal: `x -1` subtracts.  
(`test_list_plus_concatenates`, `test_list_plus_number`, `test_signed_operand_list`)  

### Compound assignment to an element  
<!-- Wax before: `a=(1 2);a#1 += 1;a#1` → compiler panic `Expected symbol in compound assignment`. -->  
Wax: `2`; `x#i op= v` is `x#i = x#i op v` with the same value semantics as `x#i = v`. (`test_compound_index_assignment`)  
`a op= b` reads `a` before `b`: when `f` appends to `x.lines` itself, `x.lines += [f(x)]` keeps only `f`'s result, not  
its append. Call `f` first into a name: `line = f(x); x.lines += [line]`.  

### `const` ignored  
<!-- Wax before: `const x=5;x=6;x → 6`. -->  
Wax: `Error('x is const, cannot assign it again: x=6 at 1:11; fix: use a new name instead of x, or declare it without const')`,  
also for `x+=1`, `x++` and element assignment `a#1=3`; the check runs before emission (`check_constants`), then `const x=v`  
lowers to `x=v`. A const is not scoped (a function  
parameter of the same name is not reassigned, so no false positives, but no shadowing rules either).  
(`test_const_is_single_assignment`)  

### Methods that should update a list  
<!-- Wax before: `pixel=(1 2);pixel.add(5);pixel → (1 2)` (the call was evaluated and dropped), `a=();a.add(1);a` → compiler panic  
`Cannot extract numeric value from ø`, `[4]#1` → trap (a one-element `[…]` was emitted as its element). -->  
Wax: `x.add(v)` (also `append`, `push`) adds to the list itself, so `pixel → (1 2 5)` and every name for that list sees  
the new item; `[4]` stays a list, and `a=();a.add(1)` gives `[1]`.  
(`test_append_method_rebinds_the_list`)  

### Data races  
**C, C++, Go, Java**: two threads incrementing a shared counter → *lost updates*  
Wax: tasks (`go f(x)`, `go { … }`) run on real threads, but each in its own instance with copies of its inputs  
([[thread]]<!-- P33 -->): two tasks never write the same variable. What tasks share must be declared `shared` (a value,  
`shared n = 0`<!-- P106 -->, or an array, `shared xs: 8 * int`<!-- P44 -->), and every write to it is atomic in the host, so  
`n += 1` from two tasks never loses an update (`test_shared_values`). Parallelism beyond that is only inferred for code  
proved pure <!-- [DESIGN.md → Cautions](DESIGN.md#cautions) -->.  

### String comparison  
**Java**: `new String("abc") == "abc"` → *false*; **Python**: `a is b` works for `256` but not `257`; **JS**: `[1,2]==[1,2]` → *false*  
<!-- Wax before: `"abc"=="abc"` → compiler panic `Cannot extract numeric value from 'abc'`; `"abc" is "abc"` unevaluated;  
`0==""` and `null==false` panicked. -->  
Wax: `"abc"=="abc" → 1`, `x="abc";x=="abc" → 1`, `"abc" is "abc" → 1`, `x=257;x is 257 → 1`, `[1 2]==[1 2] → 1`,  
`0=="" → 0`, `null==false → 0`, `3==3.0 → 1`. `==`, `!=` and `is` compare by value ([wiki/equality.md](wiki/equality.md)):  
kinds must be compatible (Int and Float are), texts byte by byte, lists and keys recursively; there is no identity operator.  
(`test_string_equality_is_by_value`, `test_is_compares_by_value`, `test_equality_across_kinds_is_structural`)  

### Unicode normalization  
**Almost every language**: `"é" == "é"` (NFC U+00E9 vs NFD e+U+0301) → *false*  
<!-- Wax before: NFC vs NFD → compiler panic. -->  
Wax: `'\u{e9}'=='e\u{301}' → 1`. Source text is normalized to NFC when parsed, so equal-looking texts and  
identifiers are equal. (`test_unicode_normalization`)  

### Duplicate keys  
**JSON (RFC 8259 leaves it open), JS, Python `json`**: `{"a":1,"a":2}` → *silently {"a":2}*  
<!-- Wax before: `{a:1 a:2}` accepted without complaint. -->  
Wax: `{a:1 a:2} → Error('duplicate key 'a'')` at parse time. Code blocks without braces may still redefine  
(`global x=5; global x=10; x → 10`). <!-- Not yet: the error has no source span. --> (`test_duplicate_keys_are_reported`)  

### Character indexing  
**C, Go**: `"héllo"[1]` → *a byte, half of `é`*  
<!-- Wax before: `'héllo'#2 → 'Ã'`. -->  
Wax: `'héllo'#2 → 'é'`, `'a👍c'#3 → 'c'`, `'héllo'#6` → an error starting with 'index out of range', followed by the failed condition. `#` on text decodes UTF-8 and  
counts code points (see Bytes vs graphemes below). (`test_character_indexing_is_unicode_safe`)  

### Bytes vs graphemes  
**Python 2, C, Go, JS**: `len("👍🏽")` → *8* bytes (Go), *4* UTF-16 units (JS), *2* codepoints (Python 3); users mean *1*  
<!-- Wax before: `size "👍🏽" → 8` (by accident: one node × 8), `#x` of a text → `1` whatever the text, `'héllo'.length` not  
evaluated, `'👍🏽'#1` → the thumb without its skin tone modifier. -->  
Wax: `#` counts code points, as [[char]] says: `#"👍🏽" → 2` (the thumb and its skin tone), `#"aβc" → 3`,  
`'héllo'#2 → 'é'`. The characters as a reader sees them are counted by name, `"👍🏽".graphemes.count → 1`, and so are  
bytes, `"👍🏽".bytes.count → 8`, `byte_size("aβc") → 4`. <!-- (`byte count of x` was dropped, decision rust-cleanup-drops) (user, P40: "size = count"; alternatives: (a) everything by code point, like  
Python 3 and Wax before, wrong for `👍🏽` and flags; (b) `size` counts bytes, as wiki/string.md first said; (c) no default unit, `#` on text a type error until the unit is named, like Swift's views). Reasons:  
[wiki/string.md](https://github.com/pannous/wasp/wiki/string) specifies "size defaults to byte length, length defaults to  
codepoint (todo: graphemes)", wiki/char.md asks for `count graphemes` and wiki/ABI.md calls "UTF-8 + iterator of grapheme  
clusters" ideal; Footguns' intent "`#` by grapheme" keeps `x#(#x)` the last visible character. -->  
A character is a one-character text, and no number: `int('7')` is 7, the number it writes, as for any text; its code  
point is `ord(c)` (`ord('a') → 97`).  
<!-- Not yet: `[]` is still `#` shifted by one, not the byte access  
wiki/indexing.md describes; typed iteration (`for byte in text`) and the wiki's `count bytes of x` phrasing; Hangul jamo,  
Indic conjuncts and Prepend marks beyond the table. -->  

### Index assignment of a multi-byte character  
<!-- Wax before: `x="ab";x#1='é';x` wrote one byte, `0xE9`, an invalid UTF-8 text. -->  
Wax: `x="ab";x#1='é';x → "éb"`, `x="héllo";x#2='e';x → "hello"`, `x="a👍🏽c";x#2='b';x → "abc"` (the whole grapheme  
is replaced), `x="ab";x#2='€';x.bytes → 4`. `text_with_char_at` encodes the code point as UTF-8 (1–4 bytes) into the copy  
it already allocates; values beyond U+10FFFF are `invalid_number`. <!-- Not yet: assigning a multi-code-point grapheme  
(`x#1='👍🏽'`), since the assigned value is lowered to one code point. --> (`test_index_assignment_of_multi_byte_character`)  

### Type annotations not enforced loudly  
**Python** (hints are not checked), **TypeScript** (`as any`): `x: int = 5; x = "five"` → *accepted*  
<!-- Wax before: `x:int=5;x="five";x` → compiler panic `Cannot extract numeric value from 'five'`; `x:int="five" → 0`; `x:float=5;x → 0`. -->  
Wax: `x:int=5;x="five";x → Error('type mismatch: x is declared int, cannot assign text 'five' at 1:9; fix: x=int('five') or declare x:text')`;  
`x:int=5⏎x=2.5` is rejected (no silent lossy conversion), `x:float=5;x → 5.0` (widening), `x:int=42;type(x) → int`.  
Declarations are checked before emission (`analyzer::diagnose`) and lowered to a typed local (`lower_declarations`).  
<!-- Not yet: only literal values are checked against the declaration; `const` (see NOT YET). --> (`test_type_annotation_is_enforced`)  

### Empty values  
**Python/JS disagree**: `[]` is falsy in Python, truthy in JS; `if ("")` / `if ({})` differ too; **C**: `if (0.5)` is true, but a truncating cast makes it false  
<!-- Wax before: `if "" {1} else {2}` and `if [] {1} else {2}` → compiler panic; `if 0.5 {1} else {2} → 2`, `if 2^32 {1} else {2} → 2` (condition truncated to i32). -->  
Wax: `if "" …`, `if [] …`, `if ø …`, `x="";if x …` → else branch; `if "0" …`, `if 0.5 …`, `if 2^32 …` → then branch. One rule  
([wiki/truthiness.md](wiki/truthiness.md)): `false`, `0`, `0.0`, `ø` and empty text/lists are falsy, everything else is truthy; it is defined  
once (`Node::is_falsy`, the `is_truthy` runtime) and used by `if`, `while`, `?:`, `and`, `or`.  
(`test_empty_condition_does_not_panic`, `test_empty_values_are_falsy`)  
<!-- Decision: keep "empty is falsy", uniformly (alternatives: (b) only `bool` is a condition, `if ""` a type error with fix-it  
`if not empty ""` (Rust, Swift, Go); (c) empty is truthy except `ø`/`false` (Ruby, Lua)). Reasons: the wiki specifies it and  
[wiki/null.md](wiki/null.md) builds optional narrowing on `if x {…}`; the Solved entry `"0" is falsy` pins `if "0"` → then branch,  
which (b) would turn into an error; DESIGN.md's "arbitrary truthiness" objection targets per-type emitter heuristics, which one  
rule defined in one place is not. The ambiguous `a and b or c` idiom is linted instead (next entry). Revisit with (b) if a  
`bool` kind is introduced (it now is, as a shallow type: Booleans count as 1/0). -->  

### `and`/`or` as ternary  
**Python, Lua**: `cond and x or y` → *y* when `x` is falsy  
Wax: `1 and 0 or 2 → 2` (well defined, as in [wiki/truthiness.md](wiki/truthiness.md)), but it prints the warning  
``warning: `1 and 0 or 2` yields 2 whenever 0 is falsy at 1:1; fix: if 1 then 0 else 2``; `if 1 then 0 else 2 → 0`.  
`analyzer::lint` returns the warnings as `Diagnostic`s. (`test_and_or_ternary_is_linted`)  

### Null  
**Java, C#, JS**: `obj.field` on null → *NullPointerException* / *TypeError at runtime*  
<!-- Wax before: `x=ø; x+1` → compiler panic. -->  
Wax: `x=ø; x+1 → Error('x may be ø (null) in x+1 at 1:6; fix: if x { x+1 }')`, likewise `x=ø; x.size`. A variable assigned `ø`  
may not be used in arithmetic or member access until checked: `if x {x+1} else {2}` is accepted (flow-sensitive narrowing,  
[wiki/null.md](wiki/null.md)), as is reassignment `x=ø; x=3; x+1`; such programs run (next entry).  
(`test_null_needs_a_check`)  

### Null: optional types  
**Java, C, Go**: every reference may be null, the type does not say so; **Swift, Kotlin**: `Int?` (solved there)  
<!-- Wax before: `x:int?=ø → Unexpected character '='`; `x=ø; if x {x+1} else {2}` → compiler panic `Cannot extract numeric value from ø`. -->  
Wax: `x=ø; if x {x+1} else {2} → 2`, `x=ø; x=3; x+1 → 4`, `x:int?=ø; if x {x+1} else {2} → 2`, `x:int?=ø; x=4; x+1 → 5`,  
`x:int?=ø; x+1 → Error('x may be ø …')`, `x:int=ø → Error('type mismatch: x is declared int, cannot assign ø at 1:1; fix: declare x:int? to allow ø')`.  
A variable declared `T?` or first bound to `ø` is held as a Node (ø until assigned) and read as a number only where the null  
check allows it. `()` is ø and ø is the empty list: `a=();a.add(1) → [1]`, `a=();a.add(1);a.add(2);a → [1 2]`.  
<!-- (`test_optional_local_runs`, `test_optional_type_declaration`, `test_empty_parens_is_the_empty_list`)  
Decision: `()` stays ø, which doubles as the empty list for list operations (append, `+` with a list) (alternatives:  
(b) `()` a distinct empty-list value ≠ ø; (c) `()` a type error outside calls). Reasons: wiki/SPECIFICATION.md "normally `()`  
is just the empty object ø", wiki/bool.md `{} == () == ø`, wiki/truthiness.md `()==false`; `parse("()") == ø` is pinned  
by tests/test_parser.rs; (b) would make `()` and `ø` two empty values with different behaviour, which the wiki rejects  
("one keyword always captures all destitute cases", wiki/null.md). Other member access on ø (`x.size`) still needs a check.  
Decision: `T?` is written as a suffix on the type name (`x:int?`), as in wiki/null.md and Swift/Kotlin (alternatives: `?x:int`  
prefix, `maybe int` keyword; wiki/optional.md lists both as sketches); a plain `T` refuses ø.  
`x!` unwraps and optional floats compute (`x:float?=0.5; x+1` is 1.5). Not yet: typed null `Person.null` (card typed-null).  
 -->  
### Swallowed errors  
**Go**: `v, _ := f()`; **Java**: `catch (Exception e) {}`; **JS**: unhandled promise rejection → *silent*  
<!-- Wax before: a value that has no number (`1+(a:2)`, `2*class P{a:int}`) → compiler panic `Cannot extract numeric value …`;  
a link or instantiation failure returned the unevaluated parsed program as if it were the result. -->  
Wax: law, effect, declared-type and null violations, invalid number text and index errors come back as `Error` values;  
`1+(a:2) → Error('cannot extract a numeric value from a:2 at 1:4')`, with the source position; a failed link or  
instantiation → `Error('could not run the program: …')`, never the parsed program. `x=0.5;x=0 → 0` (was a WASM validation  
error). (`test_compiler_failures_are_error_values`)  
<!-- Not yet: runtime traps carry no  
source span (wasm code offsets are not mapped back to source yet), `Result<T, E>` as data  
([DESIGN.md → The compiler is a query interface](DESIGN.md#the-compiler-is-a-query-interface)). -->  
### SQL and shell injection  
**Every language with string building**: `"SELECT * FROM t WHERE name='" + name + "'"` with `name = "x' OR '1'='1"` → *all rows*  
<!-- Wax before: no SQL or shell API; building a query was plain text concatenation. -->  
Wax: `name="x' OR '1'='1";q=sql "SELECT * FROM t WHERE name = $name" → q#1` is `SELECT * FROM t WHERE name = ?` and  
`q#2` is the value `x' OR '1'='1`: the literal is the query, every `$name` / `${expr}` hole is a parameter, so no value can  
change the query's shape.  
<!--  `sh "rm -f $file"` is an argument vector: with `file="a; rm -rf ~"` the hole is one argument  
(`c#3`), nothing parses it as shell. Misuse is a diagnostic with position and fix-it: `sql("…'" + name + "'")` →  
`sql takes a literal template`, a hole inside SQL quotes (`'$name'`) → `a parameter is a value`, `sh "ls | grep x"` →  
`no shell`, `sh "cp --out=$f" → a sh hole must be a whole argument`, `execute q` of plain text → `execute takes a sql template`.  
Running is a capability: `execute` (sql) and `exec` (process) are IO externals, so `effects of` shows them and a proof  
refuses them along the call chain, and `eval` grants neither: `execute sql "SELECT 1"` →  
`capability denied: execute needs the sql capability, which eval does not grant` ([DESIGN.md → Effects as enforced capabilities](DESIGN.md#effects-as-enforced-capabilities)).  
Decision: tag-prefixed templates `sql "…"` / `sh "…"` with holes as parameters, `?` placeholders, shell commands as argv  
without a shell, runners gated by the `sql` / `process` capability (alternatives: an escaping function like `quote(name)`  
(opt-in, forgotten once is enough, PHP's `mysql_real_escape_string`); typing every text with its language (`Text<Sql>`,  
heavier, and concatenation would still need rules); JS tagged templates with a user tag function (flexible, but the tag  
sees the pieces at runtime, so the capability cannot be checked statically); running `sh` through `/bin/sh -c` with quoted  
holes (keeps pipes, but one quoting bug is an injection)).  
Not yet: no host grants `sql` or `process`, so nothing actually runs a query or program; the template's language is tracked by  
the lowering pass (`src/text/injection.rs`) per variable, not by the type system; pipes and redirection have no typed form.  
(`test_sql_holes_are_parameters_not_text`, `test_sql_from_built_text_is_rejected`, `test_shell_holes_are_whole_arguments`,  
`test_running_queries_and_commands_needs_a_capability`)  
 -->  
### Dates and time zones  
**JS**: `new Date(2024, 1, 31)` → *March 2*; **Java**: `new Date().getYear()` → *124*; everyone: local time jumps at DST  
<!-- Wax before: no date/time type; `2024-01-31` parsed as the subtraction `2024-1-31 → 1992`. -->  
Intended: distinct `instant`, `date`, `local time`, `zoned time`; no implicit current zone; months are 1-based; arithmetic on calendar units is explicit about overflow (`Jan 31 + 1 month`).  

<!-- Decision: four distinct types, modelled on JS Temporal / java.time and TOML's literal rule ([Solved elsewhere → Date guessing](Solved-elsewhere.md)):  
`date` (`2024-01-31`), `local time` (`2024-01-31T10:00`, date + wall clock, no zone), `instant` (`2024-01-31T09:00Z` or  
`…T10:00+01:00`, a point on the UTC line) and `zoned time` (`2024-01-31T10:00[Europe/Berlin]`, RFC 9557).  
Literals are the RFC 3339 / RFC 9557 forms only (4-digit year, 2-digit month and day, no spaces), so `2024-01-31` is a date  
while `2024 - 1 - 31` stays arithmetic and `SEPT2` stays a symbol; `date(y,m,d)` is the constructor.  
Months are 1-based (`2024-02-29.month` → 2); invalid fields are errors, never rolled over (`date(2024,2,30)` → error, JS: March 1).  
One implicit zone, the environment's: `now` is an `instant`; its `year`/`hour` are the wall clock of the time zone the program  
runs in (TZ, the system's, the browser's; user, 2026-10-10), any other zone is spelled out (`t in "Europe/Berlin"` → zoned time).  
Types never convert implicitly: `date < local time` and `local time < instant` are errors.  
Calendar arithmetic rejects overflow by default: `2024-01-31 + 1 month` → error naming `2024-02-31`; clamping is spelled out,  
`add(2024-01-31, 1 month, overflow: clamp) → 2024-02-29` (Temporal's `overflow: "constrain"`). A nonexistent wall time in a  
DST gap is an error for literals, never a silent shift; `1 day` on a zoned time is a calendar day, `24 hours` is exact.  
`date - date` → days as Int.  
(alternatives: Temporal's default `constrain` for `+` (hides the footgun behind a quiet clamp), JS/`java.util.Date` rollover  
(the footgun itself), a single timestamp type plus zone field (Python naive/aware datetime: mixing them fails only at runtime),  
constructor-only dates with no literal (safe but verbose; the RFC 3339 form is already unambiguous data, as in TOML).)  
Wax: implemented as decided. `2024-02-29.month → 2`, `date 2024 0 1 → Error('month out of range: 0 …')`,  
`date 2024 2 30 → Error('day out of range: 2024-02-30')`, `2024-01-31 + 1 month → Error('2024-02-31 does not exist: use  
add(…, overflow: clamp) …')`, `add(2024-01-31, 1 month, overflow: clamp) == 2024-02-29` → true (Int 1, as all eval booleans), `2024-03-01 - 2024-02-01 → 29`,  
`now.hour` → the hour where the program runs, `(2024-03-31T01:30Z in "Europe/Berlin").hour → 3`,  
`2024-03-31T02:30[Europe/Berlin] → Error('… does not exist in Europe/Berlin …')`, `date < local time` and  
`local time < instant` → errors naming both kinds, `2024-01-31T10:00+01:00 == 2024-01-31T09:00Z` → true; `2024-1-31` is still `1992`.  
How: `parse_number` lexes the strict RFC 3339 / RFC 9557 form into a `TimeLiteral` data node (validated on evaluation, like  
`date(…)`), and an integer followed by a unit word (`year month week day hour minute second`, singular or plural) into a  
`Duration` (months, days, exact nanoseconds). `src/time.rs` evaluates what it can at compile time and folds the constant  
time expressions of a program that runs (`time::lower`); the calendar core is `src/time/calendar.rs`. `now` reads the clock  
when the program runs; dates, local times and instants are run-time values (prints, loops, variables, fields, comparisons).  
Planned (card run-time-dates): durations, arithmetic and zones at run time.  
Also not yet: the tz database is an embedded table of ~40 zones with today's EU/US rules only (no historical  
rules, no southern-hemisphere DST): unknown zones are errors, the full IANA database via a host import is future work.  
(`test_months_are_one_based`, `test_calendar_overflow_is_explicit`, `test_no_implicit_time_zone`,  
`test_date_and_time_types_are_distinct`, `test_date_literal_needs_strict_form`) -->  

### Exact results at the Node boundary  
`7/2+2` returns the exact `Number::Quotient(11, 2)` (prints `5.5`), `3.14+2` the float 5.14, `3.14l+2` the exact 5.14.  
Exact results stay exact at the API.  

### Variance  
**Java**: `Object[] a = new String[1]; a[0] = 1;` → *ArrayStoreException at runtime*  
Wax <!-- today -->: no generic/subtyping rules exist to be unsound. Lists without type are heterogeneous (every element is a `Node`)  
<!-- Why: DESIGN.md prefers inference with optional constraints over mandatory annotations and requires unsound or lossy  
operations to be explicit; inferred mutability is the same fact the ownership and effect analyses already compute. -->  

### Rounding mode  
**Python 3, .NET** `round(2.5)` → *2* surprises users of **JS/Excel** (`3`) and vice versa.  
Wax: `round` of an exact half may go either way: `round(2.5)` is `2` or `3`, and nothing should rely on which.  
When the half matters, say so: banker's rounding is `round_even`: `round_even 2.5 → 2`, `round_even 3.5 → 4`.  
Glyphs: `⌊x⌋` floor, `⌈x⌉` ceil, `⌊x⌉` round; `x as int` truncates toward zero.  
<!-- Not yet: rounding goes through f64 (exact rationals could round exactly). -->  
(`test_rounding_mode_is_named`)  

### Negative modulo  
**C, JS, Java, Rust**: `-7 % 3` → *-1* (truncated, sign of the dividend), **Python**: *2*, but `7 % -3` → *-2* (floored, sign of the divisor): each camp surprises the other.  
<!-- Wax before: only `%`, the truncating remainder: `-7 % 3 → -1`; then `mod` was added as the floored modulo. -->  
Wax: `%` follows mathematics, Euclidean division `a == b*q + r` with `0 ≤ r < |b|`, so the remainder is never negative:  
`-7 % 3 → 2`, `7 % -3 → 1`, `-7 % -3 → 2`, `7 % 3 → 1`, `-123456789012345678901234567890 % 1000 → 110`, `-7/2 % 3 → 5/2` `pi % 3.1 → 0.0415`  
`mod` is the same operator as %  (`-7 mod 3 → 2`);  
`rem` is the truncated remainder ⦼ under its own name (`-7 rem 3 → -1`, `7 rem -3 → 1`).  
`x %= y` is Euclidean and an integer `x /= y` is the matching quotient `(x - x % y) / y` (`x=-7; x /= 3 → -3`).  
A `%` with a negative literal or negated operand is linted: "`-7 % 3` is 2: % is Euclidean as in mathematics; C/Java/JS give -1; use `rem` for the truncated remainder".  

### Booleans count as 1/0  
**Python, C, JS**: `True + True` → *2*  
Wax: `true + true → 2`, `false * 3 → 0`, `(1<2) + 1 → 2`: in arithmetic a bool counts as 1 or 0, a literal like a  
variable. `bool` is a type of its own: `type yes → bool`, and a bool prints as `yes`/`no` (`3 > 2 → yes`);  
`true`/`false` stay accepted as input. `==` stays loose, `===` compares the type too: `0 == false → yes`,  
`0 === false → no`. A bool is no int where one is declared: `n: int = true` is refused, fix: `true as int`.  

### A formatter that rewrites what you wrote  
**Formatters** that join long expressions into one line, or pick one of two spellings by taste, leave diffs nobody asked for  
Wax: `wax format` writes one canonical form and keeps your line breaks:  
- a result type is written with `as`: `twice(x: int) as int := x * 2`; `twice(x: int): int` and `-> int` are accepted and  
  written as `as`;  
- a body on one line keeps spaces inside its braces: `class Point { x: int; y: int }`;  
- a line break after an operator stays, one tab deeper: `y = 1 +⏎	2 +⏎	3` is kept, and a line stays one line.  

<!-- NOT YET  
...  
Currently all resolved, Except for these that are "impossible" and might be solvable  

Footguns Wax still has (verified with the probes above: the Wax answer shown is today's output), or where the fix  
is designed but not implemented. Each entry names the intended resolution. Entries marked 🐞 are plain bugs, not design questions. -->  

## Events, signals and channels <!-- not yet -->  

### Removing a listener that does not exist  
**Wax (solved):** `remove h from listeners of tick` (or `remove h from tick`) where h is no handler of tick is the compile  
error "h is no named listener of tick". `listeners of tick` is the list of its handlers' places, so any handler, also an  
unnamed one, is removed by its place (`remove 2 from listeners of tick`); a removed place does nothing.  

### "The" length of a string  
There is no single right answer (bytes, UTF-16 units, codepoints, grapheme clusters), segmentation changes with Unicode versions,  
and case mapping is locale dependent (Turkish `i` ↔ `İ`).  
Wax: make the unit explicit (`byte`, `char`, `grapheme`) instead of choosing silently.  
e.g. `#(byte in text)`  
e.g. `#(text as bytes)`  
e.g. `number of chars in text`  
e.g. `number of graphemes in text`  
`"👍🏽"` is 8 bytes (Go `len`), 4 UTF-16 units (JS `.length`), 2 code points (Python `len`), 1 grapheme (Swift `.count`).  
**Wax (solved):** the unit is named when it matters. `#t`, `count t`, `length t`, `size t`, `number of t` count graphemes,  
the same unit `t#i` indexes by. Explicit units: `number of bytes in t` / `#(byte in t)` / `#(t as bytes)` /  
`t.bytes`; `number of chars in t` = `number of codepoints in t` = `t.codepoints` (`t.chars` is the list); `number of graphemes in t` = `t.graphemes`.  
`number of chars in "héllo"` → 5, `number of bytes in "héllo"` → 6, `number of codepoints in "👍🏽"` → 2,  
`number of graphemes in "👍🏽"` → 1. A `char` is a text of one code point, its number a `codepoint`; a user-perceived character is a grapheme.  
<!-- Tests: probe_footguns.rs test_number_of_{chars,graphemes,bytes,codepoints}_in_text, test_count_of_text_without_unit. -->  
Case mapping: `"i".toUpperCase()` in a Turkish locale is "İ" in Java (default locale), breaking identifiers and keyword matching.  
**Wax (decided):** case mapping is locale-independent Unicode default mapping, as JS `toUpperCase` and Rust  
`to_uppercase`: `"i".upper` → "I", `"ı".upper` → "I", `"İ".lower` → "i̇" (i + combining dot), `"straße".upper` → "STRASSE".  
<!-- Test: test_case_mapping_is_locale_independent. -->  
<!-- **Open:** locale-aware mapping (Turkish/Azeri, Lithuanian) and collation need a way to name a locale; not designed yet. -->  

### Exact real numbers  
**Richardson's theorem**: equality of real expressions built from `π`, `exp`, `sin`, … is undecidable, so `√2 * √2 == 2` cannot hold for every real computation.  
Wax: rationals are exact, algebraic numbers, π, e etc could be kept symbolic!  
see Hyperreal numbers for pragmatic extensions of Q (Also needed for law proofs )  
beyond that the result is an approximation and its type says so.  
Wax <!-- now, 2026-09-28 -->: `√2*√2 == 2`, `sqrt(8) == 2*√2`, `∛27 == 3`, `sin(π/6) == 1/2`, `cos(π) == -1`, `ℯ^(ⅈ*π) == -1`,  
`ln(ℯ) == 1`, `π > 3.14`, `π < 355/113`; `π+ℯ`, `√2+√3`, `π/2`, `2√2` print symbolically; `sin(1)` prints `≈0.8414709848078965`;  
`π as float` is 3.141592653589793. A bare `e` or `i` stays a free name; the constants are `ℯ`/`euler` and `ⅈ`.  
Constant expressions are evaluated exactly at compile time; inside functions and loops exact reals are still f64 (next: WASM GC form).  
<!-- Tests: tests/probe_footguns.rs test_square_roots_multiply_exactly … test_euler_identity. -->  
<!-- Decision --> An exact real is a sparse polynomial with rational coefficients over named generators (π, ℯ, ⅈ, √r, ∛r) in a  
normal form; ε and ω join later as generators ordered by lowest ε power.  
<!-- Decision --> By Schanuel's theorem, π and the ℯ^x of different x are algebraically independent, so equal normal  
forms ⇔ equal values. A root of a sum is decided by a gcd with its polynomial.  
<!-- Decision --> `==` compares normal forms, `<`/`>` use rational bounds refined until they decide. Function values  
(sin, cos, log) satisfy equations their normal forms do not show: `use reals` counts them equal where they agree to  
64 digits, pragmatically (`sin(1) == sin(1)` and `sin(1)² + cos(1)² == 1` are yes); `use exact_reals` has no  
function values, so every == there is decided.  
<!-- Decision --> A value that is only an approximation prints with `≈`; `as float`/`as fast` converts an exact value to f64 explicitly.  
<!-- Decision --> A sum of more than 32 unlike terms is the float's, as a root of a radicand past 10¹² is: `s = 0.0; for i in 1..10 { s = s + sqrt(i) }` stays `6 + 3√2 + √3 + √5 + √6 + √7`; the same loop to 100000 gives 21081692.74615191 in a blink instead of a sum growing a term a step (test_exact_sums).  

### Fast *and* lawful floats  
**IEEE 754**: `(0.1+0.2)+0.3 == 0.1+(0.2+0.3)` → *false*; hardware floats are not associative.  
Under floats this stays false forever; the choice is exact numbers (slower) or floats whose laws are weaker. `law` makes the chosen trade-off checkable.  
Alleviation: Have simple, memorable names for both: float (f64) and real  
Alleviation: Pick either fast or lawful float `fast x=3.3` or `x=3.3 as float` vs  `real x=3.3`  `x=3.3 as real` `exact x=3.3` `x=3.3:exact`  
`x = 3.3` fast or real, which should be the default??  
<!-- Decision (exact-default, 2026-10-10, superseding 2026-09-28's exact decimals) --> A decimal is a float; fractions of  
integers stay exact. Wax: `(0.1+0.2)+0.3 == 0.1+(0.2+0.3) → no`, with the warning "use ≈"; `(1/10+2/10)+3/10 ==  
1/10+(2/10+3/10) → yes`; `exact x = 0.1` keeps a decimal exact.  
Names: `exact` (alias `real`, strictly ℚ plus π, ℯ and roots, not all of ℝ) and `float` (aliases `fast`, `f64`, `double`).  
Spellings: `exact x=3.3`, `x:exact=3.3`, `x=3.3 as exact`; `fast x=3.3`, `x:float=3.3`, `x=3.3 as float`.  
`as` converts the whole expression to its left (`2 * 1.5 as int → 3`, with a warning offering both readings); the tight form sits  
on the literal: `1.5:int`, `0.1:float` and the C/Java/C# suffixes `0.1f`/`0.1d` (float), `0.1l` (exact).  

### Guessing intent  
`if fib 3 = 5` ([wiki/Bad.md](wiki/Bad.md)): no parser can know whether `=` means assignment, definition or comparison.  
Wax: never guess in the emitter; an ambiguity is resolved once (by the programmer or an agent) and the choice is persisted,  
keyed by content hash <!-- [DESIGN.md → Content-addressed resolutions](DESIGN.md#content-addressed-resolutions) -->. So: Really? The guess is impossible, the footgun is not.  
Wax: every syntactic ambiguity found so far is a diagnostic listing all readings as fix-its, never a silent choice:  
`3 & 4 == 4 → `ambiguous: `&` mixed with a comparison … fix: 3 & (4 == 4) or (3 & 4) == 4``;  
`p == q == r` (truth values) → `a chain of truth values reads two ways … fix: (p == q) == r or p == q and q == r`;  
`2 * 1.5 as int` → warning ``converts the whole `2*1.5` … fix: (2*1.5) as int or 2 * 1.5:int``;  
`x=1;if x=2 {3} else {4} → 4` (`=` compares in conditions); braceless calls take the whole argument consistently: `1 + f 3-1 → 1 + f(3-1)`.  
<!-- Left open: persisting a resolution (content-addressed, DESIGN.md) is designed, not implemented. -->  

### Nondeterministic NaN bits  
The WebAssembly spec allows NaN payload bits to differ between engines (and relaxed SIMD results to differ between CPUs).  
Wax: canonicalize NaNs where determinism matters, at a cost; exact numbers avoid NaN altogether.  
Solved in Wax. Every engine the compiler creates canonicalizes NaNs (`cranelift_nan_canonicalization`), so a NaN  
produced by arithmetic is always 0x7ff8000000000000 on x86 and ARM and float results are bit-identical across CPUs.  
<!-- Test: test_nan_bits_are_canonical. -->  

### Remote calls that look local  
**Fallacies of distributed computing**: the network is not reliable.  
Wax: `fetch` carries the `IO` effect, so every caller sees it may fail or block; making it infallible is impossible.  
Wax: solved. `fetch "http://127.0.0.1:9/"` → Error "fetch http://127.0.0.1:9/ failed: …"; HTTP 404 → Error "HTTP status 404";  
`x = fetch …; x + "!"` → diagnostic "x may be an error (fetch can fail)", fix `if x { x + "!" }`; errors are falsy so  
`if x {x} else {"offline"}` → "offline"; default timeout `FETCH_TIMEOUT` (10 s), `fetch URL timeout 0.5` → Error  
"timeout after 500 ms". Tests: test_failed_fetch_is_an_error_value, test_fetch_result_needs_a_check, test_fetch_times_out_loudly.  

# "Truely Impossible"  
... Really?  

Footguns no language can remove in general, because the limit is mathematical or physical. Wax's answer is to make the limit visible instead of pretending it is gone.  

### Deciding termination and exact behaviour  
**Halting problem, Rice's theorem**: no compiler can tell for every program whether it terminates, which effects it really performs or what it costs.  
Wax: effects are over-approximated (the union of everything reachable, `tests/test_effects.rs`), costs are declared in  
signatures and checked by benchmarks, never derived in general <!-- [DESIGN.md → Cautions](DESIGN.md#cautions) -->.  
Truly impossible to decide in general; Wax handles both sides without a proof assistant.  
Runtime: exact step counts on request: `use fuel` in the program or `wax fuel <steps> app.wax` count fuel  
(default 10^11 steps, `out of fuel after N steps`), which makes calls about four times slower.  
Compile time: the effect system has Koka's `Div`. Recursion that moves one parameter by a positive literal toward a guarded  
literal bound (`fib(n) := n<2 ? n : fib(n-1)+fib(n-2)`) is total; `while`, unguarded or unbounded recursion  
(`f(n) := n==0 ? 1 : n*f(n-1)` diverges for n<0) and mutual recursion are Div. Such a function still runs; a proof refuses  
it, and `effects of f` reports `Div`. Conservative: when unsure, Div.  
Deep recursion: the wax command gives a program a 512 MB stack, so `f(n) := if n == 0 then 0 else 1 + f(n - 1)` runs  
`f(1000000)` (a million frames) without overflowing.  
<!-- Tests: test_infinite_loop_runs_out_of_fuel, test_fuel_budget_can_be_raised, test_shrinking_recursion_is_total,  
test_unproven_recursion_may_diverge, test_while_loop_may_diverge, test_pure_rejects_divergence. -->  

### Function equality  
`f == g` for arbitrary functions is undecidable.  
Wax: laws state the properties that matter and are tested or proved per function.  
- **Wax:** `f == g` on named functions is decided by (1) structure up to renaming (content hash):  
  `f(x):=x+1; g(y):=y+1; f==g` → true; (2) polynomial normal form over exact numbers:  
  `f(x):=(x+1)^2; g(x):=x^2+2*x+1; f==g` → true, `x*x` vs `x+x` → false; (3) enumeration of finite (bool) domains:  
  De Morgan holds; different arity or parameter types → false. (4) Otherwise an error  
  `undecidable: f == g …`, with `they differ: counterexample x=2` when a quick property test finds one  
  (`f(x):=x%2; g(x):=x%3`). For more, state a `law` or prove it with a `theorem`.  
<!-- Tests: test_function_equality_up_to_renaming, test_polynomial_function_equality,  
  test_finite_domain_function_equality, test_undecidable_function_equality_is_an_error (tests/probe_footguns.rs). -->  

### Future civil time  
What UTC instant is `2030-03-31 02:30 Europe/Berlin`? Time zone rules change by political decision after the code is written.  
Wax: store instants for past events and zone + local time for future ones; no type can know tomorrow's politics.  
Python: `datetime(2030,3,31,2,30,tzinfo=ZoneInfo("Europe/Berlin"))` silently becomes 01:30 UTC; the repeated 02:30 in October  
silently takes `fold=0`. JavaScript Temporal: `disambiguation: 'compatible' | 'earlier' | 'later' | 'reject'`.  
Wax: a zoned time is its wall time plus zone; the offset and instant are derived under a recorded rules version.  
`2030-03-31T02:30[Europe/Berlin]` → Error "does not exist … skipped by a daylight saving transition", listing  
`01:30+01:00` (earlier) and `03:30+02:00` (later); `2030-10-27T02:30[Europe/Berlin]` → Error "occurs twice", fix-its  
`2030-10-27T02:30+02:00[Europe/Berlin] (earlier)` / `+01:00 (later)`. The choice is spelled out:  
`zoned(2030-10-27T02:30, "Europe/Berlin", disambiguation: later)`, `add(t, 1 day, disambiguation: earlier)`; reject is the default.  
Future times print the rules they were resolved with, `2030-07-01T10:00+02:00[Europe/Berlin][_tzdata=wax-2026a]` (`t.tzdata`);  
read back under rules where the offset changed, it is an Error naming both versions, with fix-its "keep the wall time" and  
"keep the instant". `+ 1 day` keeps the wall time, `+ 24 hours` the elapsed time (23 hours apart across the March switch), and  
`1 day == 24 hours` is an Error, not false.  
Still impossible: knowing tomorrow's politics. Wax only notices when the rules changed.  
<!-- Tests: test_repeated_local_time_needs_disambiguation, test_skipped_local_time_can_be_chosen_explicitly,  
test_zoned_time_records_its_rules_version, test_rule_change_is_not_silent, test_calendar_day_is_not_24_hours. -->  

### Proofs about a model  
A proof is only as good as its model of the runtime: a proof over ℤ says nothing about wrapping i64, and nothing can prove the  
compiler, the WASM engine and the hardware themselves correct from inside the program ("Reflections on Trusting Trust").  
Wax: its proofs model Wax's actual unbounded integers (see Solved); property tests and runtime assertions check the compiled program, not the model.  

### Timing side channels  
No high-level language can guarantee constant-time execution on arbitrary hardware (Spectre, cache timing); WASM engines JIT differently.  
Wax: out of scope, crypto belongs in audited host functions with the `FFI` effect.  
