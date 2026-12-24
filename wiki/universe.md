A type is a value, so it has a type too. The types of types are the universes.  

```wax
type of 3            // int
type of int          // Type
type of Type         // Type(1)
type of (1 == 1)     // Prop
type of Prop         // Type
```

- `Prop` is the universe of [[proposition]]s: `1 == 1`, `x > 0`, `A and B`.  
- `Type` is the universe of data types: `int`, `text`, `list<int>`, every [[class]] and [[enum]].  
- `Type(1)` holds the types whose values are types, such as `Type` itself; `Type(2)` holds `Type(1)`, and so on.  

There is no type of all types: `Type` is no `Type`, it is a `Type(1)`. A universe that held itself would let a program  
prove anything.  

# Levels  

`Sort(u)` names any universe by its level `u`: `Prop` is `Sort(0)`, `Type` is `Sort(1)`, and `Type(u)` is  
`Sort(u + 1)`. A level is a whole number, `u + 1`, or `max(u, v)`, the larger of two levels.  

A function type lives in the larger universe of its parts:  

```wax
type of ((n: int) -> text)          // Type
type of ((A: Type) -> A)            // Type(1): it speaks of every type
type of ((A: Prop) -> A)            // Prop: a statement about all propositions is a proposition
type of ((n: int) -> Type)          // Type(1): it returns a type
class Spot { x: int }
type of ((p: Spot) -> int)          // Type: a record in, data out
```

The third line is what makes propositions special: a proposition may speak of all propositions and still be one.  

# Levels do not include each other  

`int` is a `Type`, and never a `Type(1)`:  

```wax
box(T: Type(1)) := T
box(int)                            // refused: int is a Type, and box takes a Type(1)
```

# One definition at every level  

What should serve at several levels is written once. `T` stands for a type of any level, found at each use:  

```wax
identity(a: T): T := a
identity(3)                         // 3
identity(int)                       // int
identity(Type)                      // Type
```

A program rarely writes a level. A one-letter level name that nothing defines, like `u` or `v`, is found by the  
compiler as `T` is:  

```wax
pair_type(A: Type(u), B: Type(v)): Type(max(u, v)) := Pair<A, B>
pair_type(int, text)                // Pair<int, text>
pair_type(int, Type)                // Pair<int, Type>, a Type(1)
```

A letter like `T` stands for a type of any level, Prop included; written out, identity is  

```wax
identity(T: Sort(u), a: T): T := a
```

A level can also be written, in square brackets glued to the name, with the found arguments after it:  

```wax
identity[1](int, 3)                 // 3: int is a Sort(1)
identity[2](Type, int)              // int: Type is a Sort(2)
type of identity[1]                 // (T: Type) -> T -> T
```

On a definition with levels the brackets give the level. Brackets glued to a list's name read its item, so  
`fs[1](3)` calls that item ([[lambda]]).  

A definition's level names are the ones its own signature uses, in the order they first appear.  

`list`, `map`, `Pair` and every class or enum with type arguments are defined once for every level in the same way.  

See also: [[type]] · [[proposition]] · [[proof]]  
