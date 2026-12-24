# Pattern matching  

Pattern matching goes beyond [[matching]] by type name: a case key describes the shape of the data, and the names in  
it take the parts. For keys made of values, ranges and types see [[switch]].  

A name in a pattern that nothing around defines takes the part; a constant (`MAP := "map"`) or an enum case compares.  
A name that is a variable around the match reads two ways, compare or take, so it is refused, naming both:  
`match n { pace => … }` with `pace = 5` asks for `x if x == pace` or another name.  

## Lists  

A list pattern fits a list of that length; a name takes the item at its place, a value must be equal:  

```wax
match ["", "x", ""] { ["", middle, ""] => middle + "!"; _ => "never mind" }   // x!
```

Patterns nest, `_` takes any item without naming it:  

```wax
match [1, [2, [3]]] { [outer, [middle, [inner]]] => outer + middle + inner; _ => 0 }   // 6
```

A rest `...rest` (or `*rest`) takes the items the other names leave:  

```wax
total(xs): int := match xs { [] => 0; [first, ...rest] => first + total(rest) }
total [1, 2, 3]   // 6
```

Items after the rest count from the end, a bare `..` takes the rest unnamed:  

```wax
match [1, 2, 3] { [.., last] => last }  // 3
```

## Tuples  

A tuple pattern fits a tuple of its length:  

```wax
match (1, 2) { (1, t) => t; _ => 0 }   // 2
match (3, 4) { (a, b) => a + b }       // 7
```

## Maps  

A map pattern names only the fields it needs; the others are ignored, at any depth:  

```wax
response = {status: 200, data: {user: {name: "Ann"}}}
match response { {status: 200, data: {user: {name}}} => name; _ => "?" }   // Ann
```

`{name}` binds the field to its own name, `{name: n}` to `n`, `{name: "Ann"}` requires that value.  
A unit word stays the unit: `{host: h}` compares host with the hour and warns; bind with `{host: $h}` or another name.  

## Texts  

Pieces and holes joined by `+` cut a text; a hole's type converts its part, and a part that isn't one doesn't match:  

```wax
match "/users/7" { "/users/" + id: int => id + 1000; _ => 0 }   // 1007
"v12" is "v" + n                                                // yes, n is "12"
```

The class words digit(s), letter(s), hex, space and word are hole types here only: `"0x" + h: hex`.  

A range fits the numbers in it: `13..20` includes 13 but excludes 20, `13 to 19` includes both ends, and `65..` has  
no upper bound:  

```wax
match 19 { 13..20 => "teen"; _ => "other" }   // teen
match 20 { 13..20 => "teen"; _ => "other" }   // other
```

## Instances and enum cases  

Of an instance, `..` leaves the other fields out:  

```wax
class Point{x:int; y:int}
p = Point(3, 4)
match p { Point{x, ..} => x }  // 3
```

A declared class's name before braces matches an instance of it and names its fields; the same braces after the name  
build one. A capitalised word there must name a class, so a misspelt class is refused; a small word is a tag, free data:  

```wax
class Circle{r: int}
area(s) := match s { Circle{r} => r * r; _ => 0 }
area(Circle(3))   // 9
```

An [[enum]] case with values gives them to its names:  

```wax
enum Shape { Circle(r), Dot }
area(s) := match s { Circle(r) => r * r; Dot => 0 }
area(Circle(2))   // 4
```

## Every case  

A match on an enum or a sealed set of classes must name every case, or end with a catch-all:  

```wax
enum Shape { Circle(r), Dot }
area(s: Shape) := match s { Circle(r) => r * r }
```

This is the compile error "match on Shape misses Dot", and its fix adds the missing arm or `other: …`. A subject of  
unknown type keeps the run-time error "no case for …".  

## is  

`is` tests one pattern outside a match. With names, it binds them for the `then` branch:  

```wax
xs = [1, 2]
xs is [_, 2]                      // yes
if xs is [a, b] then b else 0     // 2
```

Map patterns work the same: `if x is {age} then age else 0`.  

## The whole value  

Inside an arm the subject's name still means the whole value, and the word `value` means it for any subject:  

```wax
xs = [1, 2]
match xs { [a, b] => xs.length }                   // 2
match [4, 5, 6] { [a, ...rest] => value.length }   // 3
```

A bare name as an arm takes the value when its body uses it, and `match name = …` names a computed subject:  

```wax
match "bob" { "alice" => "hi Al"; name => "hi " + name }   // hi bob
match all = [4, 5] { [a, b] => all.length }                // 2
```

In nested matches `value` is the innermost one's; a program variable named `value` wins.  

## Named patterns  

The keyword `pattern` names a pattern, for `is`, `where` and arms; a name in it binds in the arm:  

```wax
pattern Pair = [_, _]
pattern Tagged = ["tag", $label, ..]
[1, 2] is Pair                                          // yes
match ["tag", "red", 1] { Tagged => label; _ => "none" } // red
```

Without the keyword, `Pair = [_, _]` is a plain list, and `x is Pair` then asks for `pattern Pair = …`.  

## Named patterns as types  

A named pattern's holes are its parts: the pattern builds a value of them, binds them by place in an arm, and a  
parameter of its type reads them by name. In the body a hole is written `$name`, typed `$name: Type`, the rest  
`$name...`; any other word stands for itself (pattern.md "holes"):  

```wax
pattern Pair = [$a: int, $b: int]
Pair(3, 4)                                   // [3, 4]
match [5, 6] { Pair(x, y) => x + y }         // 11
area(r: Pair) := r.a * r.b                   // reads the parts by name
```

The body may be code, or a node case:  

```wax
pattern Choice = (choose $condition: Node $then: Node $else: Node)
Choice(parse("ready"), parse("1"), parse("2"))   // (choose ready 1 2)
pattern Definition = Key($head, Op.Define, $body)
match parse("g := 1") { Definition(h, b) => b } // 1
```

A pattern with an open part (`_`, a rest `..`) builds nothing.  

An enum's case may stand inside another's: with `enum Tree { leaf, node(left: Tree, right: Tree) }`,  
`match t { node(leaf, r) => 1; node(l, r) => 2; leaf => 0 }` takes the first arm where the left child is a leaf.  

## Conditions inside  

Inside a pattern, a comparison, a range, a type or alternatives with `|` stand for a part:  

```wax
pattern Adult = {age: >= 18}
{age: 20} is Adult                                                    // yes
match {age: 30} { {age: 18..65} => "working age"; _ => "?" }          // working age
match [3, "b"] { [int, x] => x; _ => "no" }                           // b
match {code: 302} { {code: 301 | 302} => "moved"; _ => "other" }      // moved
```

## Schemas  

A named map pattern of types is a schema; a field written `name?:` may be missing:  

```wax
pattern Config = {port: int, host: text, debug?: bool}
json('{"port": 8080, "host": "localhost"}') is Config   // yes
{port: "80", host: "x"} is Config                       // no
{port: 80, host: "x", debug: 3} is Config               // no
```

`is` tests strictly; `as` converts field by field where `as` converts, or fails naming the field:  

```wax
{port: "80", host: "x"} as Config      // {port:80 host:"x"}
{port: "abc", host: "x"} as Config     // error: port of Config takes an int, got "abc"
```

## At any depth: find  

`find` matches a pattern at every depth of maps, pairs and lists and gives the list of what it bound:  

```wax
page = {top: {logo: {type: "image", src: "logo.png"}}, body: [{type: "text"}, {type: "image", src: "cat.jpg"}]}
page find {type: "image", src}         // ["logo.png" "cat.jpg"]
[[1, 2], [3, [1, 5]]] find [1, x]      // [2 5]
```

## Code  

In a `data(…)` pattern, `$name` is a hole that takes the code at its place; a hole used twice must match equal code:  

```wax
simplify(code) := match code { data($a + 0) => a; data($a * 1) => a; _ => code }
simplify(data(n * 1))                                          // n
match data(g(y, y)) { data($f($x, $x)) => "twice"; _ => "no" }  // twice
```

A rule set is a value: `rules { … }` rewrites at any depth, children first, each node by its first fitting rule until none fits; one that never settles stops with an error naming the rule that keeps firing:  

```wax
simplify = rules { data($a * 1) => a; data($a + 0) => a }
simplify(data(y * 1 * 1 + k * 1))                              // data(y + k)
```

Outside a pattern, `data(…)` with holes is a template: `$a` splices the code bound to `a`, `$(expr)` splices a computed  
value, and `$xs...` takes, then splices, the remaining items. Holes match in arm keys and right of `is` or `==`:  

```wax
swap(c) := match c { data($a - $b) => data($b - $a); _ => c }
swap(data(x - 1))                                               // data(1 - x)
drop_first(c) := match c { data($f($first, $rest...)) => data($f($rest...)); _ => c }
drop_first(data(g(1, 2, 3)))                                    // data(g(2, 3))
field = data width
data(m.pop($(text(field))))                                     // data(m.pop("width"))
```

So `x == data($a + 1)` tests the shape of x. To compare with a template instead, put it on the left or in a variable:  
`a = 3; data($a + 1) == data(3 + 1)` is yes.  

## In parameters  

A parameter can be a pattern; its names take the parts of the argument:  

```wax
add_pair([a, b]) := a + b
add_pair [3, 4]           // 7
first_of([a, ...rest]) := a
class Point{x:int; y:int}
total(Point{x, y}) := x + y
total(Point(2, 5))        // 7
```

A map pattern takes the fields it names: `greet({name}) := "hi " + name`. An argument of another shape is the error  
"no case for …".  

## Clauses  

A function written as several definitions whose parameters are patterns tries them in order; the first that matches  
answers:  

```wax
fib(0) := 0
fib(1) := 1
fib(n): int := fib(n - 1) + fib(n - 2)
fib 10                    // 55
mul(0, y) := 0
mul(x, y) := x * y
```

A plain name takes any value. Overloads by parameter type are different shapes and stay allowed, see [[overloading]].  
