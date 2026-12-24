A guiding philosophy of wax is to make sigil special chars (!@#$%^&*[}...) completely optional.  
A [[guiding principle]] of [[wax]] is to make julia like beautiful math possible.  

Keywords are just predefined [[functors]] or [[operators]] which cannot be redefined, but whose behavior can be _  
refined_ ⚠:  
Most english particles and prepositions <!-- https://github.com/pannous/Warp/blob/master/Warp/english_tokens.py --> act as  
keyword. Noteworthily [[in]] [[on]] [[of]] [[to]] [[with]] [[while]] [[it]] [[that]] [[which]]  

Otherwise they go through the exact same parsing and [[precedence]] mechanisms as custom operators and functions.  

(Only exception: the 'if' keyword is not implemented as if(condition:block then:block else:block?) functor for  
efficiency reasons and to allow syntactic sugar such as `if 1: exit`.  

[[optional]] values get denoted via [[maybe]] or '?' sigil [[keyword]].  
[[required]] values get denoted via '!' sigil [[keyword]], or by default.  

<!-- [[enum]] and [[variant]] are aliases which are only needed for interop, otherwise all node_pointer are prone  
to [[matching]] -->  

Special care should be given to the _and_ operator, which could in theory reflect much of the natural behavior:  
Set union: women and children  
Set union: they can read and write  
Set intersection: my jeans were creased and dirty  
Sequential: he turned round and walked out  
Causal: there was a flash flood and by the next morning the town was under water’  
And, there are many more usages. The technical word linguists use for the role words like "and" play is coordination.  
https://en.wikipedia.org/wiki/Coordination_(linguistics)  

https://news.ycombinator.com/item?id=25406211  

# The keywords of wax  

Three kinds of words:  

- **hard** keywords are reserved: no program may name anything with them;  
- **soft** keywords mean something, but a local variable, parameter or field may still use the word (you get a  
  "got it" note); only defining one at the top level is an error;  
- every other word below is a **contextual** word: it means something only in its spot (`by` after `sort`, `of` after  
  `effects`) and is an ordinary name everywhere else.  

Aliases are other spellings of the same word: they work, and some of them suggest the canonical word in a hint.  
Each example shows its result after →. <!-- wax's probes/keyword_examples.py runs them all; the Sublime plugin's  
scripts/update_words.py fails when a keyword of wax's sources is missing here -->  

## Hard keywords  

| word | aliases | meaning | example |  
|---|---|---|---|  
| if | | condition | `if 2 > 1 {'yes'} else {'no'}` → `"yes"` |  
| then | | the branch after a condition | `x = 2; if x > 1 then 'big' else 'small'` → `"big"` |  
| else | | the other branch; also the fallback of `try` | `r = try 1 /! 0 else 0; r` → `0` |  
| while | | loop while true | `x = 0; while x < 3 { x += 1 }; x` → `3` |  
| for | | loop over items | `s = 0; for i in 1 to 3 { s += i }; s` → `6` |  
| in | | the items of a loop, membership (yes/no) | `2 in [1, 2]` → `yes` |  
| return | | leave a function with a value | `def f(x) { return x + 1 }; f(1)` → `2` |  
| break | | leave a loop | `x = 0; loop { x += 1; if x == 4 { break } }; x` → `4` |  
| continue | | next round of a loop | `s = 0; for i in 1..4 { if i == 2 { continue }; s += i }; s` → `4` |  
| def | define, func, fun | define a function | `def f(x) { x * 2 }; f(4)` → `8`; `fun g(x) := x * 3; g(2)` → `6` |  
| class | struct | declare a type | `class Point { x: int; y: int }; Point(1, 2).y` → `2` |  
| var | | a variable | `var x = 1; x = 2; x` → `2` |  
| let | | an immutable variable (var changes) | `let y = 5; y` → `5` |  
| val | | a variable (Kotlin) | `val v = 8; v` → `8` |  
| const | constant | a value that never changes | `const z = 7; z` → `7` |  
| global | | a module-wide variable | `global n = 1; n` → `1` |  
| true | yes, ⊤, ✓, ✔, ✅, ☑ | truth | `x = ✅; x and ⊤` → `yes` |  
| false | no, ⊥, ❌, ✗ | falsehood | `not ❌` → `yes` |  
| null | nil, ø, none, nothing, void, nul, nill, nix, nada | no value | `null` |  
| use | import, require | load a module | `use math; sqrt(16)` → `4` |  
| include | | insert a file's code, `#include` too | `include ./helpers.wax` |  
| data | | quoted code, also as a pattern; no variable, parameter or loop variable may be named so | `x = data(n + 1); x == data(n + 1)` → `yes` |  

`f(x) := x * 2` defines a function without any keyword.  

## Soft keywords  

| word | aliases | meaning | example |  
|---|---|---|---|  
| emit | send; fire, trigger, signal, ask | send an event to its handlers | `n=0; on alarm {n+=1}; emit alarm; emit alarm; n` → `2` |  
| broadcast | | send an event to other programs | `broadcast {text: 'hi'} on 'room'` |  
| every | | repeat on a schedule | `on every(1000 ms) { print 'tick' }` |  
| whenever | | run each time a condition becomes true | `x=0; hits=0; whenever x>1 {hits+=1}; x=1; x=2; x=3; x=0; hits` → `1` |  
| init | constructor, initialize | a class's constructor | `class P { x=0; init(v) := { x = v * 2 } }; P(3).x` → `6` |  
| new | | make an instance (other languages' spelling) | `new Point(1, 2)` |  
| root | | the page's root element | `root.add(p{'hi'})` |  
| listeners | | the handlers of an event | `on alarm {1}; on alarm {2}; count alarm.listeners` → `2` |  
| stored | | a variable kept across runs | `stored visits default 0; visits += 1` → 1, then 2 on the next run |  
| stored … : [Class] | | a database table of a class's instances, named after the variable, or the table given with `in` | `stored people: [Person]`, `stored people: [Person] in "people_v2"` |  
| | | in a stored class, a field typed with another stored class holds that row (kept by its id); a field listing a stored class gives the rows that point back to this one, and adding a row there makes it point back: `team.players.add(bo)` is `bo.team = team` | `class Person { team: Team? }`, `class Team { players: [Person] }` |  

## Contextual words  

### Control flow  

| word | aliases | meaning | example |  
|---|---|---|---|  
| unless | | `if not` | |  
| until | | `while not` | `x = 0; until x >= 3 { x += 1 }; x` → `3` |  
| elif | elsif, elseif | else if | `x = 5; if x < 3 {'a'} elif x < 6 {'b'} else {'c'}` → `'b'` |  
| do | | `do … end` blocks | `x = 0; while x < 2 do x += 1 end; x` → `2` |  
| end | | closes `do` / `then` (Ruby, Lua) | |  
| loop | | loop forever | `x = 0; loop { x += 1; if x == 4 { break } }; x` → `4` |  
| times | | repeat n times | `3 times { print 'hi' }` |  
| switch | match, when | pick a branch by value (`when x { 1 -> … }`, Kotlin's) | `x = 2; switch x { 1: 'one' 2: 'two' default: 'many' }` → `"two"` |  
| default | `_`, other, else | the switch branch for every other value | `x = 7; match x { 1: 'one' _: 'many' }` → `"many"` |  
| try | | catch an error; a bare `try` keeps it as the value | `try { 1 /! 0 } catch { 'caught' }` → `"caught"`, `r = try 10 /! 0; r failed` → `yes` |  
| default | otherwise, failing, except, rescue | `x default y`: y when x raises or is ø (`??` replaces only ø) | `m = {}; m["a"] default 0` → `0` |  
| catch | except | handle the error of `try`; `catch e` names the raised value | `try { raise 'oops' } catch e { e }` → `"oops"` |  
| finally | | runs after try either way | |  
| raise | throw, fail, panic | make an error | `throw 'bad'` → `Error("bad")` |  
| warning | warn | report a problem and continue (an error under `use strict`; levels: [[warning]]) | `warn "careful"; 1` → `warning: careful`, then `1` |  
| assert | check | stop when false | `assert 1 + 1 == 2` |  
| test | | a soft check: every run checks it, counts it and goes on; the run ends with the summary | `test 1 + 1 == 2` → `✓ 1 test passed` |  
| expect | | `expect V C` is `test C == V` | `expect 30 10+20` → under `wax test`: `✓ 1 test passed` |  
| once | | run when a condition first becomes true | `x=0; hits=0; once x==5 {hits+=1}; for i in 1..10 { x = i }; hits` → `1` |  

#### Tests in a program  

```wax
square(x) := x * x
test square(3) == 9            // records pass or fail and goes on
test "squares" {               // a named block: a failing check or any error fails only this block
  check square(4) == 16
}
```

A program that ends in `test` lines ends with the summary as its value, the words of `wax test`: `test 1 == 2` gives  
"1 of 1 failed", all passing "✓ 1 test passed". A program ending in another value keeps it. Test blocks run only  
under `wax test`. A program that defines `test` itself keeps its word: `test(x) := x + 1; test 2` is 3.  

### Declarations  

| word | aliases | meaning | example |  
|---|---|---|---|  
| record | data | a class from its fields | `record Pair(a: int, b: int); Pair(1, 2).b` → `2` |  
| enum | | named alternatives | `enum Color { red green blue }; Color.green` → `green` |  
| trait | interface, protocol, typeclass, prototype, capability, aspect, feature | what a class promises | `trait Shape { area() }; class Square implements Shape { side: int; area() := side * side }; Square(3).area()` → `9` |  
| extends | | inherit from a class | `class Shape { name: text }; class Circle extends Shape { r: int }; Circle('c', 2).name` → `'c'` |  
| implements | | claim a trait | see trait |  
| with | | scoped resource | |  
| get, set | | accessors of a field | |  
| operator | | define an operator | `class V{x:int; operator +(o) := V(x + o.x)}; (V(1) + V(2)).x` → `3` |  
| prefix, infix, suffix | | the kind of a new operator | `suffix operator ‼ := it*2; 3‼` → `6` |  
| above, below | | the precedence of a new operator | |  
| law | conjecture, claim | a property a function promises | `square(x) := x*x; law square(-x) == square(x); square(3)` → `9` |  
| theorem | lemma, corollary | a statement that must be proved ([[proof]]) | `theorem four: 2 + 2 == 4 := refl` |  
| axiom | postulate | a statement taken as true without proof, named in every report resting on it | `axiom twin_primes: …` |  
| assume | | inside a proof, take a hypothesis as given and name its proof | `assume a: p` |  
| unproven | sorry, pending | states something wax has no proof for; other proofs may use it, and `wax verify` shows each of them as resting on it | `theorem hard(n: nat): n * n >= n := unproven` |  
| extension | | methods added to an existing type | |  

### Modifiers  

| word | aliases | meaning | example |  
|---|---|---|---|  
| public | | an untyped library word its importers may call; a typed one is visible already | `public pad(t, n) := …` in lib/text.wax |  
| export | | a wasm export the host calls back | `export timer_fired(id: int) := …` |  
| mutable | mut | may change (after a declaration word) | `var x = 1; x = 2; x` → `2` (`let mut x` works as `var x`, with a note: write var) |  
| final | | never reassigned | `final k = 3; k` → `3` |  
| static | | belongs to the class, not its instances | |  
| shared | | one value every task sees | `shared n = 0; go { n += 1 }; sleep(50 ms); n` → `1` |  
| linear | | an array in linear memory | `linear xs: 8 * float` |  
| async | | accepted, tasks need no marking | |  

Other languages' modifiers mean nothing here and are refused ("private has no meaning in wax, leave it out"):  
private, protected, internal, fileprivate, open, sealed, override, virtual, inline, extern, external,  
local, native, atomic, synchronized, transient, volatile, thread_local, constexpr.  

### Implicit names  

| word | aliases | meaning | example |  
|---|---|---|---|  
| it | | the one parameter of a function or block, a handler's event, a change handler's new value | `square := it*it; square(3)` → `9`, `level=0; on alarm {level=it.level}; emit alarm{level:3}; level` → `3` |  
| self | this | the instance in its methods | `class C { n: int = 1; double() := self.n * 2 }; C().double()` → `2` |  
| super | | the parent class | |  
| result | | the value of the statement before | `f(x) := x*x; f(3); result` → `9` |  
| event, value | | `it` inside a handler, with a note naming `it` | `level=0; on alarm {level=event.level}; emit alarm{level:3}; level` → `3` |  
| old | previous, was | the old value in a change handler | |  

### Operators as words  

| word | aliases | meaning | example |  
|---|---|---|---|  
| and | ∧ | both | `true and false` → `no` |  
| or | ∨, ?? | either; on an optional, its value unless missing ([[optional]]) | `x: int? = ø; x or 5` → `5` |  
| xor | ⊻ | exactly one | `1 xor 0` → `1` |  
| not | ¬ | negation | `not true` → `no` |  
| nand | ⊼ | not both | `true nand true` → `no` |  
| is | equals | equal, of a type, or fitting a pattern ([[pattern-matching]]) | `1 + 1 is 2` → `yes` |  
| is not | | not equal | `3 is not 4` → `yes` |  
| plus | | `+` | `3 plus 4` → `7` |  
| minus | | `-` | `9 minus 4` → `5` |  
| times | | `*` (hint: prefer `*`) | |  
| mod | modulo | remainder, sign of the divisor | `5 mod 3` → `2` |  
| rem | | remainder, sign of the dividend | `7 rem 3` → `1` |  
| div | | whole division (note: prefer `/!`) | `7 div 2` → `3` |  
| contains | has, includes | membership | `[1, 2] contains 2` → `yes` |  
| to | through | inclusive range | `list(1 to 3)` → `[1 2 3]` |  
| upto | | exclusive range (warns) | |  
| down to | | falling range | `3 down to 1` → `[3 2 1]` |  
| circa | approximately, ≈ | equal up to rounding | `0.1 + 0.2 circa 0.3` → `yes` |  
| as | | convert | `3 as text` → `"3"` |  
| interpret | | run data as code at run time | `y = data 6*7; interpret y` → `42` |  
| a, an | | type test article | `3 is an int` → `yes` |  
| empty | missing, absent, unknown, undefined | test for no value | `x = []; x is empty` → `yes` |  
| failed | | test for an error value: the no-catch way to handle errors ([[Error]]) | `r = error "neg"; if r failed then 1 else 2` → `1` |  

### Lists  

| word | aliases | meaning | example |  
|---|---|---|---|  
| where | | filter | `[1, 2, 3, 4] where it > 2` → `[3 4]` |  
| sort … by: | | sort by a key function | `["bbb", "a", "cc"].sort(by: it => it.length)` → `["a", "cc", "bbb"]` |  
| add … to | | append | `xs = [1, 2]; add 3 to xs; xs` → `[1 2 3]` |  
| all | | apply to every item | `added(a, b) := a + b; added(all [1, 2], 10)` → `[11 12]` |  
| each | for each | loop over items, `each` is the item | `s = 0; for each in [1, 2] { s = s + each }; s` → `3` |  
| for … if | | comprehension | `[x * 2 for x in 1..4 if x > 1]` → `[4 6]` |  

### Events and signals  

| word | aliases | meaning | example |  
|---|---|---|---|  
| on | | handle an event or a change | `x = 1; on change x { print 'changed' }; x = 2` |  
| set, change | changes | the variable events | |  
| before, after | | run around a function call | `log=0; save(x) := x; before save { log = 1 }; save(5); log` → `1` |  
| remove … from listeners | | drop a handler | |  
| at | | a time of day | `on every(friday at 17:00) { … }` |  
| weekday, weekend, am, pm | | schedule words | |  
| click, key, input | | page events | |  
| interrupt, exit | | system events | |  

### Tasks  

| word | aliases | meaning | example |  
|---|---|---|---|  
| go | | start a task | `f(x):=x*2; job = go({ f(3) }); await(job)` → `6` |  
| await | | wait for a task; `await all`, `await any` | see go |  
| within | | a time limit for await | `await job within 100 ms or 0` |  
| stop, pause, cancel, resume | | control a task | |  
| sleep | | wait | `sleep(50 ms)` |  

### Reflection  

| word | aliases | meaning | example |  
|---|---|---|---|  
| effects | effects of | what a function may do | `f(x) := x; effects of f` → `Pure` |  
| fields | attributes, members | the field names | `class P { x:int; y:int }; p = P(1,2); p.fields` → `["x" "y"]` |  
| methods | | the method names | `class P { x:int; sq() := x*x }; P.methods` → `["sq"]` |  
| params | parameters | a function's parameter names | `f(a:int, b:int) := a+b; f.params` → `["a" "b"]` |  
| signature | | a function's type | `f(a:int, b:int) := a+b; f.signature` → `"(a:int, b:int) -> int"` |  
| type | class | the type of a value | `class P { x:int }; p = P(1); p.type` → `P` |  
| dir | keys | the names a value or module has | `dir {a: 1, b: 2}` |  
| body, definition, doc | | a function's code and its comment | |  
| exports, functions, classes | | what a module holds | |  
| meta | `@name` | meta information on a value | |  
| ref | | a node of the same data, by its name | `x = a{ b:2 c{ parent: a } }; x.c.parent.b` → `2` |  

### Server and database  

| word | aliases | meaning | example |  
|---|---|---|---|  
| serve | server | run the program as a web server | `serve` |  
| get, post, put, delete, patch | | a route of the server | `get "/hi" { "hello" }` |  
| request, path | | the request inside a route | |  
| route, outlet | | client-side page routes | |  
| database | indexedDB | values or tables in a database | `database people = [...]` |  
| local storage, session | | where `stored` keeps a value | |  
| save | | write a table row | |  

### Modules  

| word | aliases | meaning | example |  
|---|---|---|---|  
| use | import, require | load a module, `#import` too | `use math; sqrt(16)` → `4` |  
| include | | insert a file's code | |  
| folder, package, project | | the scope of a module search | |  

### Constants  

| word | aliases | meaning | example |  
|---|---|---|---|  
| pi | π | | `pi` → `π` |  
| tau | τ | 2π | `tau` → `2π` |  
| euler | ℯ | | `euler` → `ℯ` |  
| ⅈ | | the imaginary unit | `ⅈ * ⅈ` → `-1` |  
| ε, ω | | infinitesimal, infinite | `ε` → `ε` |  
| ∞ | | infinity | |  

### Units  

Number words after a literal: `3 m + 20 cm` → `320cm`, `2 hours + 30 minutes` → `2 hours 30 minutes`.  
Time units: second, minute, hour, day, week, month, year (and plurals); others: m, cm, mm, km, g, kg, mg, ms, s, h,  
bytes, characters, codepoints (lib/units.wax has the full table).  

<!-- ## Listed but unused  

None at the moment: every word above parses. A word that a table in wax's sources lists but no pass gives a meaning  
belongs here (and on the to-do board), not in the tables above. -->  

A parameter typed `phrase` takes its argument unparsed, as text: see [[dsl]].  
