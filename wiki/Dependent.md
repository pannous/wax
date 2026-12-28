<!-- Segments intentionally copied from type for acceptable redundancy  -->  
<!-- type.md Gives the summary. This one gives some theoretical feedback for newcomers  -->  
<!-- todo clean up a bit -->  

# Dependent types  

Dependent [[type]]s in wax are similar to subtypes, with a criterion.  

`type positive = number where it > 0  `  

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

Under the Curry–Howard correspondence, universal quantification and dependent function types are the same  
construction: a parameter whose type or condition the result names. A statement as the result makes the function a  
proof of "for every x"; a data type makes it a function whose result type depends on its argument.  

| Lean | wax |  
|---|---|  
| `{ x : Int // x > 0 }` | `type positive = int where it > 0`, or the parameter `n: int where it > 0` |  
| `∀ x : A, P x` | `law name(x: A): P(x)`, or `for x: A` on the line before `P(x)` |  
| `(x : A) → B x` | `f(x: A): B(x)`, a result type that names a parameter | Π-binder implicit  
| `∃ x : A, P x` | `exists x: A where P(x)` |  
| `Σ x : A, B x` | a class whose field's type names an earlier field |  

```wax
zeros(n: nat): n * int := (n * int)()
law doubled(n: nat): n + n == 2 * n
law some_sum: exists n: nat where n + n == 4 := Exists.witness(2, refl)
class Sized { n: nat; items: n * int }
Sized(3, zeros(3))
```

### Subtypes carry no proof part  
A value of a subtype is the value alone. Lean pairs it with its proof, `⟨5, by decide⟩`; wax proves the condition where  
the value is given, by computing it or by what it knows there; `x as positive` checks it when the program runs  
([[subtype]] "Filling a subtype"):  
```wax
type positive = int where it > 0
five: positive = 5          // 5 > 0 computes to yes
```
To hand it a proof yourself, take the proof as a parameter:  
```wax
f(n: nat, h: n > 0): nat := n
law one_positive: 1 > 0
f(1, one_positive)          // 1
```

## Letters  
Elegant templates without the template keyword.  
A one-letter name that nothing defines, like T, n or m, is the template parameter, and the compiler works out its value from the arguments at each call:  
```
first(xs: list<T>): T := xs#1
append(a: vector(T, m), b: vector(T, n)): vector(T, m + n) := a + b
```
T is called a `letter`: a type the compiler works out at each call from the arguments. first([1, 2]) gives T = int, so the result is an int.  

Unlike c++ templates, if the body is wrong for some T, the definition itself is refused, not some call far away.  
Letters can be values as well as types.  

<!-- The goal. A generic function's type becomes an ordinary kernel Π type, the same (x : A) → B x construction:  
first : Π (T: Type) → list<T> → T  
   -->  

### Values  
Letters can be values as well as types  
```
type vector(T, n: nat) = list<T> where #it == n

dot(a: vector(number, n), b: vector(number, n)): number := sum(a .* b)
dot([1, 2, 3], [4, 5, 6])     // OK n is 3, from both arguments
dot([1, 2, 3], [4, 5])        // refused when compiling: n can't be 3 and 2
```

Result types that compute. append(a: vector(T, m), b: vector(T, n)): vector(T, m + n)  

Indexes that need no check.  
```
type position(xs: list<T>) = nat where 1 <= it and it <= #xs
at(xs: list<T>, p: position(xs)): T := xs#p
```
The letter isn't a number but a whole list, xs. position(xs) means "a number from 1 to #xs", so xs#p can't go out of range and needs no run-time check.  

### Units  
[[Unit]]s A quantity's unit is an argument of its type in the same way, so 3m + 2s is refused when compiling (wiki/type.md).  

See core/bindings.wax  

Π is essentially the type-level counterpart of λ  
λ(x:A). t(x)    Function construction  
Π(x:A). B(x)  Function type construction  

```
fun (x : A) => t x     -- value, untyped return
     (x : A) →  B x     -- type, return type depends on argument value/type x: A !

(fun (x : A) => t x) : ((x : A) → B x) # Legal but unconventional lean 
```
Usually, these are combined in one statement  
def f (x : A) : B x := t x  


def duplicate (α : Type) (x : α) : α × α := (x, x)  LEAN explicit  

duplicate Nat 3  
duplicate Bool true  

implicit type parameter  
def duplicate {α : Type} (x : α) : α × α := (x, x)  
duplicate 3  
duplicate true  

def duplicate(x : α) : α × α := (x, x)  WAX/ Lean 4 implicit: use Letters!  
Mathlib and many projects switch that off. A typo becomes a silent new variable: a misspelled Nta in a signature turns into a fresh type parameter instead of an error. Wax avoids that. Only a one-letter name that nothing defines is a letter.  

If one really wants the explicit type, it can be given just as a parameter:  
theorem turned(T: Type, a: T, b: T, h: Equal(T, a, b)): Equal(T, b, a) := …  

The explicit form earns its place where the arguments can't fix the letter.  
• The letter appears only in the result: eg.  parse (as json)  
• The function computes with the type itself.  
• T is a proposition (T: Prop), a type at a higher universe level (T: Type(1), wiki/universe.md), or one meeting a condition, you write the binder.  


Alternative terminology  
Name	Emphasis  
Π-binder	Type-theoretical terminology  
Dependent product	Mathematical interpretation  
Dependent function type	Computational interpretation  
Dependent arrow	Syntactic interpretation  
Universal binder	Logical interpretation  
Universal quantifier	Propositional interpretation  
Function-type binder	Descriptive terminology  
Parameter binder	Programming-language terminology  

The three fundamental binders are:  
Binder	Construction  
λ	Function  
Π	Function type  
Σ	Dependent pair type  

For a programming language, dependent function type is probably the clearest name for Π-types, and type binder or parameter binder for the corresponding syntactic construction, although those latter terms are more general.  