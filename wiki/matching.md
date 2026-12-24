Wax has different types of matching  

### type matching  

see [[type inference]]  

### Match by type name:  

Merge the concept of type and variable (name) in simple functions:  

```wax
class contact{name:text; image:text}
to assign a photo to a contact: contact.image = photo
c = contact "Ann" ""
assign "me.png" to c
c.image   // me.png
```

Here both photo and contact act as matching types and as variable identifiers. What sounds pretty complicated is very  
obvious in code (see above).  

Fibonacci in Wax is  

```wax
fibonacci number := if number < 2 then number else fibonacci(number - 1) + fibonacci(number - 2)
fibonacci 10   // 55
```

Note how [[number]] simulataneously acts as [[variable]] name, [[type]] name and hint for the return type. This [[invention]] is called [[matching]] by  
type name. Note how the unique [[argument]] `number` can be accessed via `it` keyword and brackets are optional  

[Auto typed](type-inference) fibonacci in Wax is  

```wax
fib := if it<2 : it else fib(it-1) + fib(it-2)
fib 10   // 55
```

### The rule  

A phrase head splits into parameters at its prepositions (`to of from with in into at by for on`). In each part the  
last word names the parameter and the words before it are its type:  

```wax
to plus number a to number b: a+b
plus 1.5 2     // 3.5
```

- A big name is a type, and the small name is the variable: `heavy(Parcel) := parcel.weight > 10` takes a Parcel.  
  The small name is known only where it doesn't clash: in `distance(Point, Point)` it could be either, so give them  
  names: `distance(a: Point, b: Point)`.  
- A small name is just a name and takes any value (`to measure a parcel: parcel+1`). Only where a function calls itself  
  and names no result type, a small name that is also a type gives it: `fibonacci number := …` returns a number.  
- In a name of several words the last one is the variable (`to call a phone number: number+1`), unless the  
  words name a declared class (`class full name {…}`).  
- A lone type word is also `it`: `to foo of int: it + it; foo 3` is 6.  

- An article (`a an the`) followed by a type word is an article: `to square a number: …` names the parameter  
  `number`, not `a`. Standing alone it is a name: `to join a to b: a+b`.  
- A type's name after the article is the parameter's type, so each class can have its own: after `to kill a Person: person.name;  
  to kill a Dog: 2`, `kill Dog()` is 2, and `person` is the Person given. Small names are just names: after `to kill a person: 1; to kill a dog: 2`  
  the call `kill 3` is refused, since both fit; big names, as in `to kill a Person`, tell them apart.  

## switch pattern matching  

To match a [[list]] of items against criteria, we could adopt the beautiful [[Rust]] syntax:  

[[https://doc.rust-lang.org/std/keyword.match.html]]  

```rust
fn value_in_cents(coin: Coin) -> u8 {
    match coin {
        Coin::Penny => 1,
        Coin::Nickel => 5,
        Coin::Dime => 10,
        Coin::Quarter => 25,
    }
}
```

In wax:  

```wax
enum Coin { Penny, Nickel, Dime, Quarter }
to get value of coin in cents:
    match coin {
        Penny : 1
        Nickel : 5
        Dime : 10
        Quarter : 25
    }
cents = get value of Dime in cents
cents   // 10
```

`switch` is a synonym of `match`. Keys made of values, alternatives, ranges and types: [[switch]]; lists, tuples, maps  
and enum cases with values: [[pattern-matching]].  


Other pattern matching implementations:  
[C#](https://www.thomasclaudiushuber.com/2021/02/25/c-9-0-pattern-matching-in-switch-expressions/)  
[ugly java](https://docs.oracle.com/en/java/javase/17/language/pattern-matching-switch-expressions-and-statements.html)  
[swift](https://www.swiftbysundell.com/articles/pattern-matching-in-swift/)  
[grain](https://grain-lang.org/docs/guide/pattern_matching)  
[rust](https://doc.rust-lang.org/book/ch18-00-patterns.html)  


<!-- # variant matching  
[[enum]]s aka [[variant]]s are aliases which are only needed for interop, otherwise all node_pointer are prone  
to [[matching]] -->  
