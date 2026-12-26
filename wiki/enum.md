<!-- [[enum]]s aka [[variant]]s are aliases which are only needed for interop, otherwise all node_pointer are prone  
to [[matching]] -->  

# enum  

An enum, short for enumeration, is a list of similar concepts, which can then just be used as symbols (Instead of text, which is prone to typos):  
```wax
enum Weekday { Monday, Tuesday, Wednesday, Thursday, Friday }
```

An enum names its cases. Each case is its own value, of the enum's type:  
```wax
enum Coin { Penny, Nickel, Dime }
Coin.Dime      // Dime
Dime is Coin   // yes
```

`Coin::Dime` names the case too.  


## Cases and numbers  

A case is not an int. It becomes one only when you ask, and you say how to count:  

```wax
Coin.Dime as index      // 2, counting from 0, as C does
Coin.Dime as position   // 3, counting from 1, as # does
```

An index and a position are the two kinds of [[indexing]] counts: `xs[Coin.Dime as index]` and  
`xs#(Coin.Dime as position)` find the same item. For C, a plain `as int` gives the index.  

The other way round, an int is an index:  

```wax
2 as Coin   // Dime
Coin(2)     // Dime
9 as Coin   // error: 9 is no Coin case
```

An int is never a case on its own. Calling `f(c: Coin)` with `f(1)` is a type error, and its fix offers  
`f(1 as Coin)`.  

The name of an enum in a loop stands for its cases:  

```wax
for coin in Coin { print coin }   // every case, in the order they are written
```

`#Coin` is how many there are, and `Coin.map(…)` makes a list from them.  

## Cases with spellings  

A case can carry a text, its raw value as in Swift or TypeScript. It converts to that text and back, and  
equals it. A case is spelled by its name already; a spelling is for a text that differs.  

```wax
enum Level { Error, Warning = "warn", Hint }
Level.Warning as text      // "warn"
"warn" as Level            // Warning
Level.Warning == "warn"    // yes
Level.Error as text        // "Error": a case without a spelling is spelled by its name
label: text = Level.Warning   // "warn": where a text is wanted, a case is its text
```

Where a text is wanted, a case stands as its text without `as text`: a spelled case is its spelling, any other its name.  

A case can carry a number instead, as in Swift: `as int` gives it and `as Coin` takes it back; a case without one  
counts on from the case before it (the first from 0). `as index` and `as position` still count the cases.  

```wax
enum Coin { Penny = 1, Nickel = 5, Dime = 10 }
Coin.Dime as int      // 10
5 as Coin             // Nickel
```

## Matching  

A match on an enum must name every case, or end with `other`:  

```wax
cents(c: Coin) := match c { Penny: 1; Nickel: 5; Dime: 10 }
```

Leaving out `Dime` is the compile error "match on Coin misses Dime".  

## Cases with values  

When one case carries values, the enum is a tagged union, see [[variant]]: `enum Shape { Circle(r), Dot }`.  

## Arguments and result types  

What is written after an enum's name is the same in every case; what differs from case to case stands in the result  
type, after a colon, and each case says its own:  

```wax
enum Stack<T> { empty, item(first: T, rest: Stack<T>) }                  // T is the same in every case
enum Even: nat -> Prop { zero: Even(0), step(e: Even(n)): Even(n + 2) }  // the number differs by case
enum Equal(a: T): T -> Prop { refl: Equal(a, a) }                        // a is the same, the second place differs
```

A case without fields, like `Stack.empty`, says nothing of T by itself: like an empty list `[]`, it is a `Stack` of  
the T its use gives.  
```wax
bottom = Stack.empty
top(Stack.item(5, bottom))       // 5: bottom is a Stack<int>
```

A case's result may name a letter no field gives, as `here: Anywhere(n)` does. The letter is found where the case is  
used: from its arguments, else from the type wanted there. Where neither says, the use is refused, never the enum:  
```wax
enum Anywhere: nat -> Prop { here: Anywhere(n) }
r: Anywhere(0) := Anywhere.here       // n is 0, from the type wanted
s = Anywhere.here                     // error: here cannot tell which n it means
```

A letter a case uses at two places has one type: in `enum Twice: nat -> Prop { both(e: Even(n), f: n -> n): Twice(n) }`  
n is a number in `Even(n)` and a type in `n -> n`, so the enum is refused, naming the case `both`.  

`Even` and `Equal` are [[proposition]]s. An enum of equality's shape, one case saying a value equals itself, is wax's equality, whatever its name: its laws are equations, proved by the rules of [[proposition]] equality.  

A value of an enum shows as its case and its fields, `text(Stack.item(4, Stack.empty))` is `item(4, empty)`, and two  
values are equal when their cases and fields are. A case is also named through its type: `nat.zero`,  
`nat.successor(nat.zero)`.  
A pattern may name it that way too: `Kind.Bound(i)` matches like `Bound(i)`. In a match on an enum a case's name always  
means the case, even where a class or a function has the same name.  

## The recursor  

Every enum, and every type with cases like `nat`'s `zero` and `successor`, has a recursor: `nat.recursor` for `nat`, the one function that every `match` and every recursion over the  
enum is made of. It takes what to give for each case, and the value. For a case that holds a value of the enum  
itself, it also hands over the result for that value:  

```wax
double(n: nat): nat := nat.recursor(0, (k, double_k) => double_k + 2, n)
double(3)                                     // 6
```

This is the same function as `match n { zero => 0; successor(k) => double(k) + 2 }`. A program rarely calls a recursor  
itself, but it can; a [[proof]] by induction is a call of one.  

## Patterns by inverse  

Any function with an inverse can act like an enum case in a pattern.  

A function may have an inverse, a plain function named with `⁻¹` after it that gives ø where the value is no result of  
the function. A pattern that names the function fits where its inverse gives a value, and its names hold what the  
inverse gives. `nat`'s `zero` and `successor` are such functions:  

```wax
successor(k: nat): nat := k + 1
successor⁻¹(n: nat): nat? := if n > 0 then n - 1

double(n: nat): nat := match n { zero => 0; successor(k) => double(k) + 2 }
double(3)                                     // 6
```

💡 For an ordinary enum the inverse comes for free, because the value stores which case it is and its fields, so "undoing" the constructor just means reading them back.  

Any function with an inverse can be a pattern:  

```wax
twice(k: int): int := 2 * k
twice⁻¹(n: int): int? := if n % 2 == 0 then n ÷ 2

half(n: int): int := match n { twice(k) => k; _ => 0 }
half(10)                                      // 5
half(7)                                       // 0
```

A bare name in a pattern that is also a value of the subject's type, like `zero`, is that value; a name that could be  
either that value or a new name is refused, naming both readings.  

<!-- hidden, an interop note that contradicts numbered cases above:  
On hold: written values, C's `enum Coin { Penny = 1, Dime = 10 }`. WebAssembly's WIT enums carry no values,  
so a case is known by its name and its place only; an FFI that needs C's numbers works around it.  

A plain case is its own value: `Coin.Dime as int` is its position (2), `2 as Coin` is Dime. A spelled case  
`enum W { A = "a·b", B }` reads `W.A as text` "a·b"; an unspelled case is spelled by its name (`W.B as text` "B").  
-->  

A bare case name means the case where nothing else of that name is around, or where its enum is expected. Beside a  
class of the same name, the bare name is the class:  

```wax
class Box { n: int }
enum Kind { Box, Other }
Box(3)          // the class
k: Kind = Box   // the case: a Kind is expected
Kind.Box        // the case
Other           // the case: nothing else is named Other
```
