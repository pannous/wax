A **block** is unevaluated [[code]] meant to run later: an uncharged expression (vocabulary and timing: [[charged]]).  

Blocks are written  
* as statements in braces kept by `:=`: `x := {print "hi"; 1+2}` (after `=` the braces run at once)  
* with the prefix `code` or `block`: `xs = [code a+1, code a*2]`  
* as the argument of a parameter declared `block`:  
```wax
if_not(c, body: block) := if !c: body()   # `unless` itself is built in
if_not 0>1 { print "ok" }  # ok
```

A block written after a call's arguments is its last argument, so your own functions read like control flow  
(samples/functions/block_arguments.wax):  

```wax
repeats(n: int, body: block) := { for i in 1 to n { body() } }
repeats 3 { print "Hello" }
```

A parameter named `block` is a block too: `repeats(n: int, block) := …` runs it with `block()`. Any other parameter is a  
block only when declared one: running an untyped parameter is refused with the fix `body: block`. The built-in form is  
`3 times { print "Hi" }`.  

### A block runs by a call: `body()`  

A block is a function of no parameters, or of `it`, so it runs like one <!-- decision blocks-run-by-call -->:  
```wax
twice(body: block) := { body(); body() }
c = 0; twice { c += 1 }; c                # 2
square := { it * it }; square(4)          # 16: the call passes it
```
`!` is not a way to run a block (`body!` is refused with the fix `body()`); it keeps its other meanings: in place  
`xs.sort!` and unwrapping an [[optional]] `n!`; a program may overload it for its own types (a sample defines `5!`  
as factorial).  

`interpret x` runs a block fully, including nested blocks ([[full-evaluation]]).  
Control flow takes blocks: `if c {…}`, `while c {…}`, `for x in xs {…}`, `def f {…}` run their block when they decide  
to.  

A block used where a value is needed is a type error with the fix (`x()`, or `x = {…}` instead of `x := {…}`).  
A block has no declared parameters; one that uses [[it]] is a one-parameter [[closure]] (`map [1 2 3] {it*it}`).  
Unlike [[data]], a block is meant to run.  

