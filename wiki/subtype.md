A subtype is a type whose values are some of the values of another type. `where` names them by a condition:  

```wax
type char = text where #it == 1
type positive = int where it > 0
type adult = person where it.age >= 18
```

A yes/no function before a type keeps only the values it says yes to: `even int` is `int where even(it)`, and `adult Person` is every person for whom `adult` is yes.  

The sized whole numbers are subtypes of `int` the same way: `i32` is an `int where` the value fits in 32 bits.  

A char is a text of length 1: every char is a text, and a text is a char when its length is 1. `it` is the value the  
condition speaks of.  

# Filling a subtype  

A value fills a subtype place when its condition holds. The compiler sees that it holds by computing it, by what it  
knows at that place, or by checking it when the program runs ([[type]] "Proved or checked"):  

```wax
c: char = "a"                      // fine: #"a" == 1
d: char = "ab"                     // refused: "ab" is no char, #"ab" == 1 does not hold
line = read_line()
if #line == 1 { e: char = line }   // fine: inside the if, the condition is known
f = line as char                   // checked when the program runs
```

A parameter that is a proof of the condition fills it too: `f(n: nat, h: n == 1) := only_one(n)` (see [[proof]]).  
A definition whose condition does not hold of the argument is passed over: of `pick(n: nat where it == 1)` and  
`pick(n: nat)`, `pick(2)` is the second.  

A parameter may carry the condition itself, and then it is known inside the function:  

```wax
initial(name: text where #it > 0): char := name#1     // fine: name has a first character
initial("Ada")                                        // "A"
initial("")                                           // refused: #"" > 0 does not hold
```

`is` asks whether a value meets the condition:  

```wax
"a" is char          // yes
"ab" is char         // no
3 is i32             // yes
3_000_000_000 is i32 // no
```

# Using a subtype as its type  

A value of a subtype is a value of its type, at no cost: a char is stored as its text, and every text word takes it:  

```wax
shout(t: text) := t.upper + "!"
c: char = "a"
shout(c)             // "A!"
c + "b"              // "ab", a text
```

Two chars are equal exactly when their texts are.  

A type can say what its failure means: `type age = int where it >= 0 else "an age is never negative"`. A value that  
fails raises an error that starts with that text, then names the condition and where the value was wanted: `an age is  
never negative: it >= 0 fails, wanted at …`. Each type reports its own text, also when another type has the same  
condition.  

# A subtype that takes a value  

A type can take a value: `type position(of) = int where 1 <= it and it <= #of`; `i: position(xs)` is a number that  
indexes xs.  

```wax
first(xs: list, i: position(xs)) := xs#i
first([5, 6, 7], 2)  // 6
```

A type's condition reads the names where the type is declared, and a parameter's condition reads the arguments before  
it in the call, never a name where the call sits:  

```wax
LIMIT = 100
type Big = int where it > LIMIT
kept(LIMIT: int, x: Big): int := x       // Big still means it > 100
kept(1000, 500)                           // 500: a Big, since 500 > 100 (not 500 > 1000)
below(n: int, m: int where it < n): int := m    // n is the argument given first
```

A block parameter's condition reads the arguments before it too, so a block is given only items its list holds, and  
inside it each item is known to be in that list:  

```wax
each(xs: list<T>, f: (x: T where x in xs) -> U): list<U> := xs.map(f)
each([1, 2, 3], x => x * 2)  // inside the block, x in [1, 2, 3] holds
```

An argument that types after it read is evaluated once.  

# Lists of a subtype  

A list of a subtype fits where a list of its type is wanted, as long as the function that receives it only reads it.  
The list is shared, not copied:  

```wax
type positive = int where it > 0
total(xs: list<int>): int := xs.sum
ps: list<positive> = [1, 2]
total(ps)            // 3
ys: list<int> = ps   // shares ps, as a call's argument does
```

A function that changes the list it receives refuses a list of a subtype, because it could put an illegal item into it (in example above: -1 for positive); the same holds for a name given the list, `ys.add(-1)` above. A list that cannot be followed, one stored away or handed to a  
function value, counts as changed. Write `ps as list<int>`, which copies the list, and the copy may change freely.  
An item added to a list of a subtype is checked by its condition: `ps.add(3)` adds the 3, `ps.add(-1)` is refused.  
`ys as list<positive>` checks every item and copies. A list<int> given where a list<positive> is wanted, with no  
`as`, is refused, and the fix-it names `ys as list<positive>`; a single int given where a positive is wanted is  
checked where it is given.  
<!-- DONE (branch fix-as-list) can as list also CAST? e.g. ys as list<float> ?? -->  
A list written out in place fits either way: `[1, 2]` is a list<positive> or a list<int>, as the place wants. The same holds for every subtype and every class: a list<Cat> fits where a list<Animal> is read, and `cats as list<Animal>` copies it for a function that changes it. You can't put a dog into a cat list in some general animal modification function.  

A list held under a condition is changed only through a copy, `xs as list<int>`, as adding or taking off an item could  
break the condition. An item may still be set where the condition reads only the count:  

```wax
v: 2 * int = [1, 2]
v#1 = 9                 // still two items
longer = v as list<int>
longer.add(3)           // v keeps its two
```

# A new type from an old one  

`type Color < int` makes a new type whose values are ints. A Color converts to an int wherever an int is wanted, and  
Color may have words of its own, its printing too:  

```wax
type Color < int
text(c: Color): text := "color " + (c as int)
"" + (5 as Color)    // "color 5"
(5 as Color) + 1     // 6, a plain int
3 is Color           // no, only (3 as Color) is
```

A function written `f(n: T) where T is int` takes an int or any type made from int, and keeps the type: a Color stays a Color in it.  

`<` with a condition makes a new type of the values that meet it:  

```wax
type Port < int where 0 <= it and it < 65536
p = 8080 as Port
```

An int given where a Port is wanted becomes one, in a call as at a name or a field, and its condition is checked:  
`open(80)` of `open(p: Port)`. A definition that takes the int as it is comes first, and a call that could make it a  
Port or a float is refused.  

# Types that take values  

A subtype may depend on values, which makes types like these:  

```wax
type vector(T, n: nat) = list<T> where #it == n
type position(xs: list<T>) = nat where 1 <= it and it <= #xs
type index(xs: list<T>) = nat where it < #xs
```

`[1, 2, 3]` is a `vector(int, 3)`, and neither `xs#p` with a `p` of type `position(xs)` nor `xs[i]` with an `i` of type `index(xs)` needs a check when the program runs.  
See [[type]] "Types that depend on values".  

A type may hold a subtype of itself, a sized list of its own values:  

```wax
class Quad { parts: vector(Quad, 4) }
enum Tree { leaf, node(children: vector(Tree, 2)) }
```

The condition holds of every value inside it too: `node([leaf, leaf])` is a `Tree`, and `node([leaf])` is refused  
where a `Tree` is wanted, since `#it == 2` does not hold of its children.  

See also: [[type]] · [[alias]] · [[char]] · [[proposition]] · [[proof]]  
