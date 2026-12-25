A type says which values a place may hold. In wax a type is itself a value: `int`, `list<text>` and `vector(int, 3)`  
are written, passed and computed like any other value, and two types are the same type when they compute to the  
same: `vector(int, 2 + 1)` and `vector(int, 3)` are one type.  

See [[class]] [[protocol]] for custom types and [[dependent]] types for subtypes like `type even = number where it%2==0`  

Types are never required. A script without a single type works, and precision is added a step at a time where it  
helps: plain types, then [[subtype]]s by a condition, types that depend on values, and [[law]] with [[proof]]s.  

# Writing a type  

A type follows a name after a colon, or comes before it:  

```wax
i: int = 7
int j = 7
int k := 7
fib(n: int): int := if n < 2 then n else fib(n - 1) + fib(n - 2)
```

A parameter with a big name is of that type, `heavy(Parcel) := parcel.weight > 10`. A small name like `number` gives a  
function that calls itself its result type ([[matching]] by type name):  

```wax
fibonacci number := if number < 2 then number else fibonacci(number - 1) + fibonacci(number - 2)
```

A parameter without a type and a parameter of type `any` are not the same: `f(x)` asks the compiler to find the type  
at each call and make a fitting version, `f(x: any)` takes every value as a [[node]] and looks at it when the program  
runs. See [[function]] "Untyped and `any` parameters".  

A name can be given a value of another type; from there on it holds that type, and where an if or a loop joins two  
types, their union. A type guessed from the first value grows when a loop or a list needs it: after  
`xs = [1, 2]; xs.add(1.5)`, `xs` is a list of floats, and after `xs.add("a")` a list of any. A written type never  
grows: after `ys: list<int> = [1]`, `ys.add(1.5)` is refused. A name declared with `let`, `const` or a written type  
keeps that type:  

```wax
x = 1
x = "a"              // fine: x is a text from here on
y: int = 1
y = "a"              // refused: y is declared an int; write y: int or text
z: int or text = 1
z = "a"              // fine
```

# Naming a type  

`type` names a type. The name is the same type under another name ([[alias]]):  

```wax
type Long = int
3 is Long            // yes
Long == int          // yes: the same type
```

With `where` it names a [[depend]] [[subtype]], the values of a type that meet a condition:  

```wax
type char = text where #it == 1
type positive = int where it > 0
```

# The type of a value  

`type of` gives a value's type, and `is` tests it; for a [[subtype]], `is` tests its condition:  

```wax
type of 3            // int
type of [1, 2]       // list<int>
type of "a"          // text
3 is int             // yes
```

A type is a value, so it has a type too: `type of int` is `Type`. See [[universe]].  

A type word in a value position is that type: it is shown, compared and passed like any value.  

```wax
show(int)        // int
int == int       // yes
```

# Lists, maps and other types with arguments  

A type can take other types: `list<int>`, `map<text, int>`. `list of int` and `ints` say the same as `list<int>`.  

A list whose items differ holds their union: `[1, "a"]` is a `list<int or text>`. `any` holds every value.  

# Dependent Types  
Types that depend on values  

A type can also take values. `vector(T, n)` is the type of the lists of `n` items of type `T`:  

```wax
type vector(T, n: nat) = list<T> where #it == n
type position(xs: list<T>) = nat where 1 <= it and it <= #xs
type index(xs: list<T>) = nat where it < #xs
type matrix(m: nat, n: nat) = vector(vector(number, n), m)
```

A one-letter name that nothing defines, like `T`, `n` or `m`, is an argument the compiler finds from the others:  

```wax
dot(a: vector(number, n), b: vector(number, n)): number := sum(a .* b)
dot([1, 2, 3], [4, 5, 6])          // 32
dot([1, 2, 3], [4, 5])             // refused: dot takes two vectors of one length
append(a: vector(T, m), b: vector(T, n)): vector(T, m + n) := a + b
at(xs: list<T>, p: position(xs)): T := xs#p    // the type of p names the argument before it
```

A longer name that nothing defines is refused where it stands as a type, as it is where it stands as a value: `k: foo := 3` and the `optional` of `k: optional(int) := 3` say that nothing defines them.  

`char[3]` `3·char` and `3 * char` are spellings of `vector(char, 3)`.  

A quantity's unit is an argument of its type in the same way, so `3m + 2s` is refused when the program is compiled.  

A type may depend only on values the program computes without acting: `vector(int, read_number())` is refused.  

A type's condition has no effects. A function may keep a private cache: a global that only this function reads and  
writes counts as no effect, because no one else can see it.  

A function may compute a type too: after `sized(T: Type, n: nat): Type := list<T> where #it == n`, `sized(nat, 2)` is a  
type.  

# Classes and enums  

A [[class]] is a type with fields; an [[enum]] is a type with cases. Both can take arguments:  

```wax
class Point { x: int; y: int }
class Pair<A, B> { first: A; second: B }
enum Shape { Dot(size: int), Circle(radius: float), Square(side: float) }
enum Tree { leaf(value: int), branch(children: list<Tree>) }
```

Two enums may name each other, with no keyword:  

```wax
enum Expression { number(n: int), block(body: list<Statement>) }
enum Statement { show(e: Expression), assign(name: text, e: Expression) }
```

A function over an enum takes it apart with `match` and recursion; see [[pattern-matching]].  

# Optional values and unions  

`T?` holds a `T` or ø, nothing else. `A or B` (also `A | B`) holds a value of either type and refuses others:  

```wax
s: int or text = 3     // fine, as is "three"
p: int | text = [1]    // refused: a list is no int or text
```

Unions work for variables, fields, parameters and results, and with classes: `s: Circle or Square`. `x is (int or  
text)` tests one.  
A field that every class of a union has with the same type is read directly: `t.at.hour` for `t: Wall or Zoned`.  

A call on a union picks, for each value, the definition that takes it:  

```wax
describe(n: int) := "number"
describe(t: text) := "text"
s: int or text = 3
describe(s)            // "number"
```

The way from `any` to a type is always a check when the program runs:  

```wax
x: any = [1, "a"]
n: int = x#1           // checked when the program runs
```

A field holds ø only when its type says so with `?`. A class whose field needs its own class can never be built:  

```wax
class Tree { left: Tree?; v: int }   // left may be ø
class Node { next: Node; v: int }    // refused: next can never be filled; fix: next: Node?
```

# Functions  

A function has a type too: `(int) -> text` takes an int and gives a text. The result type may name the argument:  
`(n: nat) -> vector(int, n)` gives a list of exactly `n` ints. The [[effect]] a function may have are part of its  
type: `(text) -> unit ! IO`.  

```wax
apply(g: (n: nat) -> vector(int, n), m: nat): vector(int, m) := g(m)
#apply(g, 3)           // 3, for every such g
```

An instance with a `call` method is called like a function:  

```wax
class Adder { k: int; call(x) := x + k }
a = Adder(1)
a(2)                   // 3
```
# Return Types  
```
automatic():=7    # inferred: int
given() : float := 7     # also coerced into float
nada() := print "ø"     # inferred `empty` or `ø` can be ommited
endless() : never := loop{}    # for one that never returns (used mostly internally)
```

# Proved or checked  

A type with a condition puts an obligation on each value that fills it: the index is in range, the divisor is not  
zero, the text has one character, the two lengths agree. For each one the compiler does the first of these that  
works:  

1. it computes it: `"a"` is a char because `#"a" == 1` is yes; a condition that is no is refused at once;  
2. it finds it among the facts it knows there: the parameter's own condition, the condition of the `if` or `match`  
   arm around it, a proved [[law|laws]];  
3. it proves it;  
4. it checks it when the program runs, if the condition can be decided: a failed check raises an error that names the  
   condition, and the function has the effect Fail;  
5. it refuses, naming the condition and how to fix it: state it as a parameter's condition, or test it with `if`.  

A loop's bounds are facts too: in `for i in 1 to #xs { … xs#i … }` and in `for i in 0 ..< #xs { … xs[i] … }` the index is  
in range, and in `for i in 1 to #xs - 1` so is `xs#(i + 1)`, so no check is left. A fact about a list ends when the  
list changes: after `n = #xs; xs.pop()`, `xs#n` is checked when the program runs again.  

The obligations left to the run are printed only in debug mode, each with its line and its code, so a program's  
assurance rises without touching its source:  

```text
line 2:5: #line == 1 is checked when the program runs: line as char
```

A proof, and `wax verify --strict` for a whole program, refuse every obligation that is not proved.  

# Foreign type names and generic letters  

`use kotlin` brings Kotlin's `Int` for int; a program's own `class Int` shadows it. A declared alias wins over the  
one-letter reading: after `type T = int`, `f(x: T)` takes ints.  

`int[]` and `[int]` are other spellings of `list of int`, for any item type. `int[3]` is another spelling of `3 * int`, and  
`int[2][3]` is two rows of three, as in C. A field marked `optional` is one  
marked `?`, and `required` marks a plain field: `phone optional` is `phone?`.  

See also: [[subtype]] · [[proposition]] · [[proof]] · [[quotient]] · [[universe]] · [[class]] · protocol [[trait]] · [[enum]] · [[alias]]  
See [[dependent]] types for subtypes like `type even = number where it%2==0`  


<!-- todo: multi-type  
def replaceAll (s old new_ : String) : String :=  
  s.replace old new_  
 -->  

# Dependent types  

[[Dependent]] types are similar to subtypes, with a criterion.  

type positive = number where it > 0  

It's like a compile-time guarantee, an assertion, or, in mathematical language, a [[proof]].  

Dependent types can be declared as a type  
```
type positive = number where it > 0
def root(n: positive) := √n
```
Or ad hoc, as parameter:  
```
def root(n: number where it > 0) := √n
```
<!-- todo: also as type value?  
positive : type = number where it > 0  
-->  

<!-- todo: overload some (all?) operators to act on types similar to broadcasting?? -->  
<!-- type positive = number > 0 -->  

## Propositions  
A [[proposition]] __is__ a type, and a proof of it is a value of that type. A true proposition is a type that has values, and a false one is a type with none.  

This is why it > 0 acts both as a proposition "filter" and a type constructor  
type positive = number where it > 0  

## Value Types  
```wax
zeros(n: nat): n * int := (n * int)()
law doubled(n: nat): n + n == 2 * n
law some_sum: exists n: nat where n + n == 4 := Exists.witness(2, refl)
class Sized { n: nat; items: n * int }
Sized(3, zeros(3))
```

For Letters ≈ template types, see [[dependent]] types  

### Units  
[[Unit]]s A quantity's unit is an argument of its type in the same way, so 3m + 2s is refused when compiling (wiki/type.md).  

See core/bindings.wax  