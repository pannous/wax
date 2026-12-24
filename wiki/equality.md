# equality  

Two values are equal if their types are [[compatible]] and every field, or item, is equal. Equality descends into  
children and is value focussed: `{x: {y: 3.0}} == {x: {y: 3}}` is yes, since an int equals a float of the same value.  

## Types and functions  

`==` between types is exact, `is` is the subtype test: `type(2) == type(3)` and `type(0) is number` are true,  
`type(0) == number` is false. A value never equals a type: `3 == int` is refused; `is` asks whether a value is of a type. Nor is a type a  
text: `type(x) == "int"` is refused; compare with the type word, `type(x) == int`.  

`f == g` between two functions says they give equal results for every argument. The compiler decides it: with a  
proof it is yes, with a counterexample no, and where it finds neither the comparison is refused. So are function  
values known only when the program runs.  

```wax
make(n) := (x => x + n)
make(1) == make(1)   // yes: both compute the same function
make(1) == make(2)   // no: any argument is a counterexample
```

## The four comparisons  

From loosest to strictest; each one that holds makes every looser one hold too.  

| written | asks | who answers |  
|---|---|---|  
| `a ~ b` | (roughly)similar | the class: `similar(other)` |  
| `a ≈ b` | circa/approximately | the class: `approximately(other)`; numbers within rounding |  
| `a == b` | equal/same | the class: its own `==`; without one, equal field by field, lists item by item |  
| `a === b` | strict | the compiler: field by field, no conversion, no class's own `==` |  

Furthermore, our proof system uses  
Equal(T,a,a) enum as the atom for reflexivity (2+2==4 => 4==4)  
Equivalence ≃ and  
Isomorphism ≅  

`==` is the soft comparison: it compares values, not types, so `3 == 3.0` is yes, and a class decides  
what equal means for it. A class that defines only one of `similar` and `approximately` uses it for both `~` and `≈`.  

`===` is the strict test the compiler derives for a type, field by field: nothing is converted before it, so  
`3 === 3.0` is no, and a class's own `==` takes no part in it. It compares values, never the identity of  
two objects: `a = [1]; b = [1]; a === b` is yes. It is refused on a quotient and on functions.  

# is  
`is` combines different aspects of equality/compatibility into one question:  
• a is of a derived type 'isa'  
🌀3 is number  
yes  
🌀3 is int  
yes  
🌀3 is float  
yes  
🌀3 is i32  
yes  
🌀3_000_000_000 is i32  
no  
• a is 'equal':  
🌀3 is 3  
yes  
• a has the property: a function from a's type to bool is called on it, `x is even` is `even(x)`.  
A subtype's test is its condition, so `n is positive` asks `n > 0`  
either way. A word that names both a value and such a function is refused, naming the two readings.  
`is a` and `is an` ask the type only: `x is a number`, `n is a positive`.  
🌀4 is even  
yes  

<!-- todo Coercion.md -->  

```wax
class Point { x: int; y: int }
Point(1, 2) == Point(1, 2)     // yes: field by field
[1, 2] == [1, 2]               // yes: item by item
3 == 3.0                       // yes
3 === 3.0                      // no
```
<!-- DONE  (wax-architect-review, 2026-11-18) what `===` asks is stated two ways:  
     notes/decisions.md:136 (P207): same value and same kind of thing, `1 === 1.0` yes (both numbers), `≡` spells it,  
     "identity, if ever needed, gets its own word". The user, 2026-11-18: `===` is the identity.  
     They differ here: a = [1]; b = [1]; a === b   (same kind and value: yes; identity: no). -->  
