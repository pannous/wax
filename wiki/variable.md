A scoped variable is a key in the current [[object]] [[map]].  
There are subtle differences between [[constant]] variable declarations and [[mutating]] variable assignments.  
In the root score and constructor scopes, symbols are assumed to be newly defined:  

```
a=3
{a:3}
```
Here a is freshly created. If it exists in an outer scope  
```
{
 a:4
 b:{a:5}
}
```
these two instances of symbol 'a' exist independently side-by-side.  
they can naturally be accessed by it.a (==4) and it.b.a (==5)  

sub scopes have access to parent variables:  
<!-- ideally future IDEs offer support for different layout of those inherited properties in auto completion:  
integrate parent properties alphabetically or separate by degree of inheritance. -->  

### functions  
variables are different to [[function]]s  

<!-- The parser should differentiate between variables and functions via these heuristics:  
1. functions have braces left of `:=`: `square(n):=n*n` or  
2. functions have blocks right of the assignment `square = {it*it}` or  
3. functions use `:=` for the assignment `square:=it*it` -->  

The difference to `square=it*it` is that variables get evaluated instantly and only once, whereas  
The function `square:=it*it` is a dangling [[closure]]  

### cross-referencing from neighbor scope  
sometimes it is desirable to access variables which are not directly in the parent scope:  
```
{
 colors:{red:(1 0 0) green:(0 1 0)}
 circle:{radius:5 color:red}
}
```
color:red is unambivalent if there are no other occurrences of red, however it might be necessary to specify the exact reference via path or making it global via ID. <!-- [[todo]] Each subpath acts as a pattern for the current scope: -->  
```wax
{
 colors:{red:(1 0 0) green:(0 1 0)}
 circle:{radius:5 color: colors.red}
}
```
Here `colors.red` can be understood  
* in an object oriented way (accessing the property `red` of the variable colors)  
* as an enum colors with value red  
* as a reference path for the parent scopes  
* in an agnostic way  

A name in data that names one of its nodes is that node: `r{ left{ v: 1 }, right{ peer: left } }.right.peer.v` is 1.  

## Writing through, forcing and defaults  

A block given as an argument writes the caller's names: `n = 0; twice { n += 1 }; n` is 2. A lambda or a block kept in  
a name reads names as a function does, so writing a name outside it is refused, as below. `let x = …` makes a new local instead, and a definition's body keeps its own locals. A top-level  
variable declared `global x` is written by a plain `x = …` in any function, no `global` inside the function needed;  
any other main-level variable a function changes asks for `global`.  

`x!` unwraps an optional (`x: int? = 5; x! * 2` is 10); a plain value is itself, and a block runs only by a call,  
`x()` (`x!` of a block is refused with that fix). After a method  
`!` changes the receiver in place: `xs.sort!`. `def f(n, i=2) := n + i` takes `i = 2` as a default parameter; `use kotlin` also takes `=` there,  
and `fun` for `def`.  
`p. b` reads as `p.b`. `twice` and `thrice` are prelude words over a block or a value: `twice "ab"` is "abab".  

## Inside functions  

- `n = 1; f() := { n = 2 }` is refused, naming `let n = …` (f's own n) and `global n = …` (main's).  
- `let n = 2` inside a function hides main's n; `global n = 2` changes it.  
- `x = 1, 2` makes x the list [1, 2].  
- `x = ø; x += 3` refuses: "ø has no +: start the sum at 0 (x = 0)".  
