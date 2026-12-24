The class keyword marks definition of a [[type]]:  

```
class Contact {
 name: text
 email: Email?
 phone: text?
 address: Address
}
```

A field can be written as its type alone and is named after it, as a parameter is: `Email` is  
`email: Email`, `Email?` an optional one.  

```wax
class Email { at: text }
class Order { id: int, Email }     // email: Email
```

An instance built by position reads by position too, its fields in the order the class declares them:  

```wax
class Point { x: int; y: int }
p = Point(2, 3)
p#1   // 2, as p.x
```
## Names of several words  

A class name may be several words; together they are one name, written with a hyphen when printed:  

```wax
class full name { given:text; family:text }
ann = full name{given:"Ann", family:"Lee"}
type of ann     // full-name
ann.family      // "Lee"
```

The spaced words name the class wherever it is used, also as a parameter type (`to greet a full name: …`).  

## Defaults, receivers and inheritance  

- A field given a value declares its default and takes its type from it: `class Animal { name: "?" }` is  
  `name: text = "?"`. A plain `pi = 3` in a class body is a per-instance default; shared members need `static`.  
  A name can also be given to a class from outside: after `A.tally := 7`, `A.tally` is 7, and no other class or value  
  has a `tally`.  
- Inside a method, bare field names read and write the receiver: `inc() := { c = c + 1 }`, and `k.inc()` updates k.  
- A body definition without parentheses is a getter: `double := v * 2` is read as `box.double`.  
- `init` is the constructor; `class B extends A` (or `class B < A`) inherits A's fields; a class names each field once,  
  so B declaring a field A already has is refused.  
- An object shows as its constructor form, `Point{x: 1, y: 2}`.  

## A class as a parameter or variable type  

A place typed by a class, a parameter `f(d: Length)` or a variable `d: Length = v`, takes:  
- a value of the class or of a class extending it: `class C extends A {}; f(a: A) := a.x; f(C(4))` is 4; so a  
  `list<C>` passes where a `list<A>` is wanted, and a write through that parameter that would put an A that is no C  
  into the caller's list is refused;  
- for a class extending none, also an instance or map with all its fields: `f({x: 3})`;  
- what a conversion to the class makes: with `use units`, `f(5)` for `f(d: Length)` is 5m.  

Anything else is refused: `f takes a Length, not 5s (a Time)`.  
