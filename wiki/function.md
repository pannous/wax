Functions can be defined in the following natural ways:  
```
def square(n: number) { n*n }
to square a number: return it * it
square(n):=n*n
square:=it*it
```
<!-- parked: the C-style typed parameter, `square(number n)=n*n` -->  
The parser should differentiate between [[variable]]s and functions via these heuristics:  
1. functions have braces left of `:=`: `square(n) := n*n` (`use julia` also takes `square(n) = n*n`) or  
2. functions have blocks right of `:=`: `square := {it*it}` or  
3. functions use `:=` for the assignment `square:=it*it`, `it` the parameter  

The difference to `square=it*it` is that variables get evaluated instantly and only once, whereas  
The function `square:=it*it` is a dangling [[closure]]  

An argument reaches right while it still fits the parameter's type: `sqrt 4 + 5` is `sqrt(9)`, while `count xs > 3` is  
`count(xs) > 3`, as a comparison's yes or no is no list. A `word` parameter's argument ends at the next blank ([[dsl]]).  
`wax format` writes out a grouping the type decided: `count(xs) > 3`. With an untyped parameter both readings can fit;  
such a call is refused, naming them: `sq(x) := x * x; sq 2 == 4` → "sq 2 == 4 reads two ways: sq(2) == 4 or  
sq(2 == 4)".  

## Untyped and `any` parameters  
Two ways to leave a parameter open, with different meanings:  
- `f(x)`, **untyped**: "work it out for me". The compiler infers x's type from the body and the calls, and builds a  
  fitting version: `f(x) := x * 2` is a numeric function for `f(3)` and a text repeat for `f("ab")`.  
- `f(x: any)`: "I take everything, decided at run time". One dynamic version for every value; x is held boxed, as a  
  [[node]] (`f(x: any)` is `f(x: node)`), and nothing is inferred.  
```wax
f(x) := x * 2; f(3)                                         // 6
f(x) := x * 2; f("ab")                                      // "abab"
describe(x: any) := type(x); [describe(3), describe([1])]   // [class nat, class list of int]
```
One untyped function called with different types in the same program gets one version per kind.  
`type(x)` is a value's type as a value (`type(sqrt)` too).  

For clashes between libraries both count as untyped: neither says what the function is about, so overloading can't  
keep two modules' versions apart. A library word without a parameter type or a return type is private to its module  
unless marked `export`.  

## Partial application  

A `_` leaves an argument open and makes a new function:  

```wax
add(a, b) := a + b
inc := add(1, _)
inc 5   // 6
```

Each `_` is a parameter, in order: `sub(_, 1, _)` is `(a, b) => sub(a, 1, b)`.  

Without the hole, `inc := add 1` is an error that names the fix: "add needs 2 arguments, inc := add 1 leaves some  
out … fix: inc := add(1, _)". `twice := double_it` names a  
function under a second name, as `twice = &double_it` does.  

## Methods  

A function taking a class as its first argument is a method of that class. There is no separate method syntax to learn:  
`x.f(a)` is just another way to write `f(x, a)`.  
```
class Deck { cards:int }
sort(d:Deck) := "shuffled " + d.cards + " cards"
sort(Deck(52))      # shuffled 52 cards
Deck(3).sort()      # the same call
```

As `f x` is `f(x)`, a method call needs no parentheses either: `xs.insert 4` is `xs.insert(4)`.  

A definition for a class adds a method to the function, it never replaces it: `sort` still sorts lists.  
```
[3, 1, 2].sort()    # [1 2 3]
```

A method written inside the class body is the same thing, with `self` and the fields at hand:  
```
class Deck { cards:int; take(k) := cards - k }
Deck(5).take(2) == take(Deck(5), 2)
```

In a method a bare field name reads and writes the field, in the class body as outside; `let` makes a local of that  
name instead, which hides the field from there on:  
```
class Deck { cards:int }
deal(self: Deck) := { cards = cards - 1; let cards = 99; cards }
d = Deck(5); deal(d) + d.cards   # 99 + 4
```

The most specific method wins: a class's own method beats its parent's, a typed one beats an untyped definition.  
```
class Animal { name }
class Dog extends Animal {}
speak(a:Animal) := a.name + " makes a sound"
speak(d:Dog) := d.name + " barks"
for pet in [Animal("Kitty"), Dog("Rex")] { print speak(pet) }   # decided at run time
```

A refinement is no run-time choice: an `int` argument takes the `int` definition whatever its value, and a refinement's  
definition is called where the argument already has that type. A class, above, is still decided at run time.  
```wax
type digit = int where it < 10
kind(n: int) := "int"
kind(n: digit) := "digit"
int_kind(n: int) := kind(n)
[int_kind(3), kind(3 as digit)]   # ["int", "digit"]
```

Every typed argument takes part, not only the first (multiple dispatch, as in Julia):  
```wax
class Ship{}; class Rock{}
collide(a:Ship, b:Rock) := "crash"
collide(a:Ship, b:Ship) := "bump"
collide(Ship(), Rock())   # crash
```

When no method fits, or two fit equally well, the error says which methods there are and what to define:  
```text
area(circle(1))   # area has no method for circle; methods: area(square), area(rect); fix: define area(s:circle) := …
meet(Dog(), Dog()) # meet(Dog, Dog) is ambiguous: meet(Dog, Animal) and meet(Animal, Dog) fit equally well
```

A method named like a field keeps both: `b.size` reads the field, `b.size()` and `size(b)` call the method, and the  
definition warns about the double meaning.  

The standard functions of lists, maps and texts (`unique`, `take`, `merge`, `words`…) need no `use`, called either way.  
See [[polymorphism]] and samples/types/dispatch.wax.  

## Answering or changing  

Ideally a function either returns a value or changes its arguments, not both. A changing function that could be mistaken for an answering one ends in ! by convention, and returns nothing: sort!(xs: list) := …  

This is a convention, not enforced.  

## Calling and passing functions  

- `def f(x) { x * 2 }` defines with a body;  
- without definition a block can be given as argument: `g 2 {print "ok"}` calls `g(n: int, block)` see [[charged]] [[lambda]]  
- A glued `(` calls a function value: `(x => x * 2)(5)` is 10, Which can be omitted for properly named functions: max 2 3 == 3  
- `function add` and `&add` without arguments refer to a function without calling it; in a list or text it shows as its name, `f.name`  
  is its name, `type(sqrt)` its signature.  
  <!-- A function is a value wherever a call of it with the wanted arguments would  
  be: `is_long(value: any)` serves where `(text) -> bool` is wanted, `twice(x: float)` where `(int) -> float` is.  
  `[1.7, 2.2].map(floor)` passes a builtin; *not yet*: `g: (float) -> int = floor`. A bare `g := floor` is refused:  
  nothing says which floor. -->  
- A function given to another may leave out its parameters with a default, as in a call: `f(x, y = 2) := x * y; [1, 2].map(f)` is [2, 4].  
- `x | f | g` pipes  `2.0 | square | sqrt` is 2    while `|` and `&` of two whole numbers combine bits (`5 | 3` is 7).  
<!-- - , as `x |> f |> g` -->  
<!-- - (`2.0 | square | sqrt` is 2; *not yet* from an int, `2 | square | sqrt`),  -->  
- Named arguments may come in any order, `f(b: 1, a: 5)`  
<!-- - (*not yet* spaced, `f b: 1 a: 5`);  -->  
- A parameter may be named by a preposition: `move(piece, from, to)` is called `move(1, from: 2, to: 3)`.  
- `infix operator ⊕ := left + right` declares an operator (see [[operator]]).  
### (Internal) Specifics  
- Minus binds weaker than a call: `-f x` is `-(f x)`, so `1 + -floor(2.5)` is -1.  
- A phrase is a function called with named arguments: `give(v, to) := v + to; give 2 to: 40` is 42.  
<!-- wdym Is phrase an internal word for that?  -->  
- Arguments need no commas, `f 1 2`; a list written alone where no definition takes one argument gives its items as  
  the arguments: `no_comma(a, b) := a + b; no_comma (1, 2)` is 3, `no_comma [1, 2]` is 3  
- `f() as int := 3` reports its result as int (`f(): int := 3` and `f() -> int := 3` read the same; `wax format` writes `as`).  
  <!-- parked: a C-style typed parameter `f(double x)`, with the result form `f(type x) as type := …` -->  
- A name with several definitions used as a value is its overload set: `[1, 2].map(quoted)` dispatches each call. A  
  bare name of an overloaded function with a nullary variant calls that variant (`f() := 3; f(x) := x; f + 1` is 4).  
- Beside `f(g: function)`, a function-type parameter `f(g: (int, int) -> any)` is more specific and wins.  
- A function type is written as its signature prints: `(float) -> float`, `(int, int) -> int`, and `float -> float` for one  
  parameter. `=>` belongs to lambdas and rules, never to a type.  
- Variants told apart only by result type need a place that tells: `half(x) := x /! 2; half(x) as float := x / 2`, then  
  `y: float = half 7` is 3.5, while a bare `half 7` is refused, naming the variants and the explicit form. An expected  
  type comes only from a declared variable, a typed parameter, a declared result or `as`; arithmetic gives none.  
- A call no definition takes is refused naming its arguments' types and the definitions nearest them, one on a line,  
  at most three: those of the call's count first, then those taking the most of its arguments. Beside  
  `fit(t: text, n: int)` and `fit(n: int, m: int)`, `fit("a", "b")` says `no fit takes (text, text)` and names  
  `fit(t: text, n: int)` first.  
- A program overloads a library word only for a type it defines, as a parameter or as the result: `round(x) := 0` or  
  `round(x: float) := 0` is refused where it is declared, naming the library's round; `round(s: Ship) := …` adds a  
  method, and so does `√(n: int): Real` where the program defines Real. `round_to(2.345, 2)` is 2.35.  
- A program may not replace a word the language already has: `refl(): int := 3` and `True := 0` are refused, naming  
  the word; choose another name. A new overload for the program's own type is fine: `show(p: Point) := …`.  
