A quotient makes values equal that a relation joins. 1/2 and 2/4 are two different pairs of numbers, but the same  
rational number; a quotient type says so once, and from then on `==` treats them as one value. A type is a quotient  
only where `quotient(…)` is written.  

```wax
class fraction { top: int; bottom: int where it != 0 }
same_value(a: fraction, b: fraction) := a.top * b.bottom == b.top * a.bottom
type rational = quotient(fraction, same_value)

half: rational = fraction(1, 2)
half == fraction(2, 4)        // yes: they are equal, not merely alike
```

`quotient(T, relation)` is the type of the values of T, where two values the relation joins are equal.  
`quotient.of(a)` makes the value of the quotient from a value of T; a value of T converts to it on its own, as in  
`half` above.  

# Functions out of a quotient  

Since 1/2 and 2/4 are one value, a function of a rational must give one answer for both. `lift` makes a function of  
the quotient from a function of T, with the proof that it gives equal results for values the relation joins:  

```wax
sign(q: rational): int := q.lift(f => sign(f.top * f.bottom))     // fine: 1/2 and 2/4 have one sign
top(q: rational): int := q.lift(f => f.top)                       // refused: top gives 1 for 1/2 and 2 for 2/4
```

The compiler looks for that proof as for any condition ([[type]] "Proved or checked"). It cannot be checked when the  
program runs, so without it the function is refused.  

`lift` of a value made by `quotient.of(a)` is the function applied to `a`:  

```wax
law lift_of(a: fraction): quotient.of(a).lift(f => sign(f.top * f.bottom)) == sign(a.top * a.bottom) := refl
```

When the program runs, a rational is stored as a fraction and `lift` is a plain call.  

# Quotients in the library  

- `rational` is the quotient of fractions by equal value.  
- `set<T>` is the quotient of lists by holding the same items: `set([1, 2, 2]) == set([2, 1])` is yes.  
- `i64` is the quotient of the whole numbers by their difference being a multiple of 2^64: the 64-bit integers that  
  wrap around.  

# Equal functions  

Two functions that give equal results for every argument are equal. This follows from quotients and is a law of the  
prelude, `function_extensionality`:  

```wax
add_one(n: int) := n + 1
one_more(n: int) := 1 + n
law same: add_one == one_more := function_extensionality(n => add_commutes(n, 1))
axioms of function_extensionality     // [quotient_sound]
```

`quotient_sound` is the one axiom of quotients: values the relation joins give equal quotient values, so  
`law joined(a: fraction, b: fraction, h: same_value(a, b)): quotient.of(a) == quotient.of(b)` rests on `[quotient_sound]`.  

See also: [[type]] · [[proof]] · [[equality]] · [[subtype]]  
