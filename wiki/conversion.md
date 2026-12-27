# Conversion  

A value gets to another type in exactly four ways. Each has one spelling and one rule.  

| way | spelling | who writes it | may it fail? |  
|---|---|---|---|  
| it [[fits]] | nothing | the compiler | only for an `any`, loudly, at that place |  
| it is repacked | nothing | the compiler | no |  
| it is made into one | `T(x)` or `x as T`; lossy: `x cast T` | you | yes, loudly |  
| it is tested | `if x`, `x is empty` | you | no |  

## 1. Fitting: automatic, and never changes the value  

`exact`, `int` and `float` implement the protocol `number` ([[number]]).  

A value stands where a type is wanted, without anything written, only when nothing is lost or reinterpreted:  

```wax
n: number = 3          // an int is a number
m: int? = 3            // a T is a T?
a: any = "hi"          // everything is an any
xs: list<int> = []     // an empty list is a list of what is wanted
x: int = a             // an any is checked here: error, a holds a text, x wants an int
```

Nothing else is automatic. A text is never read as a number, a number never becomes a text, a fraction never loses  
its fraction, and a value is never turned into yes or no (a condition *tests* it, see 4):  

```text
# fails on purpose
age: int = "40"        // error: this gives a text, age holds an int: write int("40")
```

This holds for every typed place alike: a variable, a parameter, a result, a field in a construction, an item.  

## 2. Repacking: automatic, the same value in another form  

The value stays what it is; only how it is held changes. Nothing is written and nothing can fail.  

### boxed  
**Plain and boxed.** A number, a yes/no or a character is held plainly where its type is known and in a box where  
it is not (`any`, `number`, `T?`, an item of a bare `list`). It goes in and out of its box by itself:  

```wax
n = 3                  // plain
a: any = n             // boxed
xs: list = [1, "a"]    // 1 is boxed
m: int = xs#1          // checked, then plain again
```

**Between implementations of a protocol.** A type that implements a protocol ([[trait]]) stands where the protocol  
is wanted, and one implementation is repacked into another where a particular one is declared:  

```wax
size(xs: list) := #xs
size [1, 2, 3]         // a list<int> where a list is wanted
size 1 to 3            // a range is a list of its numbers
r: any = 1 to 3        // an any holding a range holds that list: r is list<int> is yes, r as list<int> is [1, 2, 3]
bytes: list<byte> = [1, 2, 3]   // the same items, held as bytes
```

**A case as its text.** A case of an enum given where a text is wanted is its text, its spelling or else its name:  
`label: text = Level.Warning` is "warn".  

**Atoms as code.** A plain atom given where a [[node]] is wanted is its case: the same value, held as code.  

```wax
n: Node = 'a'          // Text("a")
x: Node = if c then "a" else Symbol("b")   // Text("a") or Symbol("b")
```

Repacking never reads, rounds or reinterprets: `[1, 2, 3]` held as bytes has the items 1, 2, 3; a text held as its  
characters has those characters. What does not hold the same value is not repacked but made (3).  

A repacked list is a new list, and the compiler says so where a function changes its parameter.  

<!-- internals:  
### implementations  
Protocol implementations are different types, and the conversion is a library constructor.  

### Layouts  
Layouts of one class are the same type, and only the compiler knows the fields and their offsets, so the compiler has to derive the copy field by field. That is the same kind of derived code as equality by parts.  

The compiler juggles between linear memory classes and boxed node classes and WebAssembly garbage collection struct class instances.  
-->  

⚠️ Automatic repackaging loses identity, and so-called by-reference might yield unexpected results.  
<!-- See notes/primitive.md and Footguns.md how the compiler can alleviate this.   -->  

## 3. Making: `T(x)`, the type called as a function  

`T(x)` makes a T from x. It is an ordinary function with one definition per kind of x, so a class adds its own.  

`x as T` is the same call, written after the value, except that a value that is a T already stays itself: an `any`  
holding a T is that T, checked when the program runs. The built-in ones behave as in Python: a float made into an int  
is cut toward zero.  

A value that does not fit the wanted type fails with an error that can be caught. `x cast T` forces it, by the one  
lossy rule the wanted type declares: an int or byte wraps, a colour channel or sound sample stops at its limit, a map  
made into a class drops the fields it does not know. A type without such a rule (an enum, a value read from a text)  
refuses `cast`. The compiler refuses a conversion it already knows will not fit.  

A type declares its rule as the function `cast` that gives it:  
`cast(n: int) as Channel := Channel(min(max(n, 0), 255))`.  

```wax
int 2.7                // 2
2.7 as int             // 2
300 as byte            // error: too big for a byte
300 cast byte          // 44
text 3                 // "3"
list 1 to 3            // [1, 2, 3]
celsius(f: fahrenheit) := celsius((f.degrees - 32) * 5 / 9)
```

**Made from a text, a value is read from it.** This is one rule for every type, bool included:  

```wax
int "40"               // 40
float "2.5"            // 2.5
bool "no"              // no
bool "0"               // no
int "forty"            // error: "forty" writes no int
```

**Made from a map, an instance is built field by field**, each field made into its type. This is where data from  
outside (JSON, a form, a command line) is converted, in one visible place; a key that is no field is an error,  
`unknown field extra`:  

```wax
class person { name: text; age: int }
person({name: "Ann", age: "40"}).age      // 40
```

## 4. Testing  

a condition asks "is there something", it converts nothing  

See  [[match]] branches and [[pattern]] matching.  
```
match x:
    bool(val) => "got a bool $val"
```

`if x`, `while x`, `and`, `or` and `not` test [[truthiness]]: no, 0, ø and everything empty are taken as no.  
A test is not a `bool(x)` conversion but answered by an internal function checking truthiness.  
<!-- DONE Give the correct function name and the link to the file But only in the comment we don't put implementation details here  
     The function is `truthy(x): bool`, one definition per type, in wax/types/prelude.wax (lines 113-117: int, float,  
     text, list, T?). The typing stage writes `if x` as `if truthy(x)` for every x that is no bool:  
     wax/core/analyze/conditions.wax (TRUTHY, line 72). -->  

```wax
if "0" then 1 else 2   // 1: the text is not empty
bool "0"               // no: the text is read
bool []                // no: for every value but a text, bool(x) is its test
```

## declared type via `as`  
`as` does not mean conversion when used declaratively (on the left hand side):  
- `person as text = "Joe"` declares, as `person: text = "Joe"` does (`:` is canonical, `wax fix` writes it).  
- A function's result type keeps `as`  `fib(i: int) as int := …`.  
<!-- - There it declares; it converts nothing. in its head, before `:=`: -->  
<!-- TODO - An enum case's number is a property: `Coin.Dime.position`, not `Coin.Dime as position`. -->  
- Polymorphic return type selection:  
- `hi() as int` needs no rule of its own: `as int` wants an int from its value, and a word with several results  
  gives the one that is wanted.  

Built-in types convert as calls: `hex(255)` is 0xff, `byte(65)` 0x41, `decimal(1/6)` 0.16̅.  
