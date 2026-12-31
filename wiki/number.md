# number  

`number` is a protocol with several implementations:  
`int`: the whole numbers, unbounded and exact;  
`exact/real`, the precise compromise for 'computable reals', fractions and decimals , unbounded; pragmatic real ≠ Real = ℝ !  
`float` exact float 𝔽, float64 or float32 (GPU) automatic.  
and the machine words `i32` and `i64`, which wrap.  

A parameter typed `number` takes any of them.  

It encapsulates [[integer]] = [[bignum]] ≈ [[natural]] (int where it>=0)  [[float]]  [[real]] [[rational]] and [[complex]] numbers  

as well as primitive types [[bool]], [[byte]] (unsigned int8), i32 and i64 (always signed), [[hex]] [[binary]] (views of int)  
<!-- internal: [[leb128]] and [[smart pointers]] : [[int28]] and [[int60]] -->  

The internal number types are mostly isolated from the user facing `number` [[type]], which handles automatic casting,  
up and downgrading between all different kinds of numbers: integers, reals, rational and complex numbers. Developers can unknowingly accept an int8 and return a bignum pointer if their calculation grows out of hand. Unless they really want  
all they need is number as parameter or variable type. Or no type at all if they rely on [[type inference]]  

Number is usually the only type users should care about:  
`fibonacci number n := if n < 2 then 0 else fibonacci(n - 1) + fibonacci n - 2`  

One can even omit the number type if one wants to let the auto-[[type]] compiler figure the signatures out  
`fib := if it<2 : 0 else fib(it-1) + fib it - 2`  

Only in specific situations, when accessing other APIs or system calls, should specific types become relevant.  

If developers interact with different types, the integration (casting) should be made seamless by the compiler.  

# Decimals and fractions  
Reals are uncomputable. Therefore, we need to have a workaround:  
The algebraic closure of ℚ(π,e) is now a proved, executable Field in Lean lean4/hyper/Hyper/  as well as in wax under lib/reals.wax They type `real` is a somewhat imprecise shorthand for this type, which should better be called `exact`. For pure ℚ we have types `Rat alias rational, fraction and decimal`. These are cheap subtypes with the property of being printed either as rational 0.3̅, fraction 1/3 or decimals like 0.123 marked, so is not printed as 123/1000.  

rational(nominator:int,denominator:int) fractional quotient divisions  
decimal(digits:int,shift:int)  // 0.301 == (301, shift:1)  
lib/exact.wax: exact fractions with no bounds or rounding.  
lib/reals.wax: every real a program names: a field closed under roots of any degree and ℯ to any real power,  
lib/hyperreal.wax: the hyperreals ε and ω, built on top of reals.wax later  

A decimal is the exact number it writes: `.1 + .2 == .3` is yes, and `.1 + .2` prints 0.3.  
A [[float]] (f64, fast but rounded) is used where one is asked for or met:  

```wax
.1 + .2 == .3          // yes
x: float = 0.1         // a float, because the name says so
mouse_x * 0.5          // a float, because mouse_x is one
sin(0.5)               // a float: sin takes and gives floats
speeds: list<float> = [0.5, 1.5]   // floats
```

A root is exact too: `√2 * √2 == 2` is yes and `print √2` shows √2. It becomes a float where one is asked for or met.  

Divisions of integers stay exact: `1/3 + 1/3` is `2/3`, `1/10 + 2/10 == 3/10` is true.  
Unless explicitly lossfully assigned to a float. `float f=1/3`  

The compiler turns such a decimal into its float once, so a loop over pixels or samples is as fast as with floats alone.  

Floats come from `sin` and the other transcendental functions, `sqrt`, fractional powers, host values (mouse,  
time, audio), `as float` and e-notation (`1.5e-7`). An exact number meeting a float gives a float; compare floats with `≈`.  

An exact number never rounds, so its digits can grow: `x *= 0.99` a thousand times has two thousand digits. A loop  
that multiplies for long starts from a float: `x: float = 1.0`.  

A decimal literal is a call of `decimal(digits, places)`: `0.301` is `decimal(301, 3)`. A module that defines `decimal`  
decides what decimals are in the files that use it.  

`use exact` (also `use reals`) switches the whole program to exact numbers, everywhere, inside functions and loops  
too. A decimal literal is then exact, π, ℯ and roots of non-squares are exact [[real]]s that print as written, and  
only host values, `as float` and e-notation give floats:  

```wax
use exact
.1 + .2 == .3        // yes
type(π)              // real
π + ℯ                // π + ℯ
1 / (3 + π)          // 1/(3 + π)
```

`1.0 / 0.0` raises `divide by zero`; with floats, `(1.0 as float) / 0.0`, it is ∞.  
A name that starts at a decimal and is given a float later holds floats from the start: `sum = 0.0`, then `sum += mouse_x`.  
A class field given a decimal is exact: `class Ball { x = 0.5 }`. To store floats in it, declare it: `x: float = 0.5`.  


A repeating decimal is written with an overline on its period (U+0305 after each repeating digit) and is the exact  
ratio: `0.3̅ * 3` is 1, and `1/3 as decimal` writes `0.3̅`. `0.(3)` is no repeating decimal.  

The numerator and denominator of an exact number are in lowest terms; an integer has denominator 1.  
These `is!` examples check the result of each expression:  

```wax
is! '0.3̅ * 3' 1
is! '(1/3) as decimal' '0.3̅'
is! 'numerator(6/8)' 3
is! 'denominator(-1/3)' 3
```

# Number methods  

`x.word` is `word(x)`, with or without parentheses: `x.round`, `x.floor()`, `x.ceil`, `x.abs`, `x.sqrt`, `x.cbrt`  
work like `round(x)` and `sqrt x`, on a literal too: `16.sqrt` is 4. A field of that name wins: `{round: 7}.round` is 7.  

# Upcasting  

Upcasting always works and downcasting may give a warning.  

<!-- int28 supports automatic upgrading to int60 in case of overflows.  


JavaScript Numbers are doubles, that is, 64-bit floating-point values. Such a value can contain any 32-bit integer with  
full precision, but not all 64-bit ones. WebAssembly, on the other hand, has full support for 64-bit integers, the i64  
type.  
https://v8.dev/features/wasm-bigint  
For connecting the two we now have the wasm BigInt [supported](wasm) in mayor browsers:  
JavaScript BigInts can be read or written from WebAssembly memory using the BigInt proposal's BigInt64Array or  
BigUint64Array In this way javascript BigInts are supported by all common desktop [[wasm]] browsers.  

(unsigned) int16 (previously known as ‘word’) might be added for DOS legacy later.  

Internally numbers are always assigned to the smallest type for efficiency: i32*i32=>i64 without overflow check. -->  


### implicit multiplication  
as in [[julia]] and [[math]], a number next to an object means multiplication:  
```text
# x stands for any variable
3x == 3*x
```
we have a problem with [[significant whitespace]] though:  
```text
# x stands for any variable
3 x == [3 x]
```
as defined by commaless [[list]] semantics  

so spaced, `3 x` stays the list; only a unit multiplies when spaced (`5 m` is 5m, unless a variable is named m).  

since the first case is unambivalent it works out of the box and is especially useful for [[unit]]s:  
```
3km+10m == 3010 meters
```

A number times a type is an [[array]] of that many items: `3⋅int` is the type of lists of three ints, `40⋅byte` forty bytes.  
The multiplication dot keeps it one word, where `3 int` would be the list `[3, int]`:  
```wax
f(xs: 3⋅int) := #xs
f([1, 2, 3])   // 3
```

<!-- ### plate numbers  

Special user types such as `phone number` and `License plate number` should be of no conflict to the built-in abstract type.  

this would be hard to achieve and currently the easiest workaround is to drop the number word in those cases or hyphen it -->  

# Whole numbers, rounding and division  

A whole numeral is an `int` of any size: `type(3)` is int, and so is `type(2^65)`.  
An `int` is a whole number, unbounded and exact, and never overflows:  
`xs = [2^62]; xs#1 * 4` is 2^64.  
An int is checked for growth only where it might grow: a count, an index, a position and a loop counter over them  
always fit the machine word and run as one. `wax fast` builds every int as a wrapping word; wax builds itself that way.  
`nat` is `int where it >= 0`, and a numeral is a nat only where a nat is wanted.  
A numeral is read at the type its place wants where every definition that fits wants the same type there;  
otherwise it is an int: `half(x: float) := x / 2` makes `half(3)` 1.5, `abs(0 - 3)` subtracts ints, and `1.5 + 2`  
adds floats. The same holds for numbers of several kinds in one list: with `xs = [1, 2.5]`, `xs#1 + 0.5` is 1.5, while  
two ints stay exact. A difference is an int: `0 - 3` is -3, and `#xs - 1` is -1 for an empty list. `i32` and `i64` are the  
machine words, written where wrapping is wanted: they wrap as the machine does, `(2^63 - 1 as i64) + 1` is  
-2^63. A word and an int convert exactly where they meet. Where a word is wanted, the whole sum is worked out in  
words: with `a = 2^62` and `b = 2^62`, `x: i64 = a + b` is -2^63, while `a + b` on its own is 2^63. `÷` and `%` are Euclidean on every whole-number type: the remainder is never negative, `(-7 as i64) % 3 == 2`.  
<!--  
Technical details not meant for the user-facing spec.  
A machine word stays one wherever it goes, through a local, a field, a result or a loop, and a numeral beside it is that word's: `through_local(n: i64) := { x = n; x * 4 }` gives 0 for 2^62. A machine word with a plain int gives an exact int: `mixed(a: i64, b: int) := a * b` gives 18446744073709551616 for `mixed(2^62, 4)`. `x: float` rounds as the machine does. A sum of ints past 64 bits is still an int, so a condition on it is still checked when the program runs (`f(x: int where it > 0)` called with `2^63 + 1`); a sum of words is a word, so `f(a: i64, b: i64): i64 := a + b` leaves nothing to check. A literal that does not fit its declared type is refused  
while compiling: `x: i64 = 2^70`. -->  
A power of exact numbers stays exact; <!-- the float power runs only for floats.  -->  
`number` keeps an exact value, only `float` converts.  
An element-wise operator applies to a plain number too (`3 .* 3` is 9).  

`round` rounds halves away from zero (`round(2.5)` is 3), `⌊x⌋` floors, `⌈x⌉` ceils and `x as int` truncates toward  
zero (`-2.7 as int` is -2). `x /= y` is exactly `x = x / y`. A fraction reaching a declared int is an  
error (`x: int = 7; x /= 2`): declare number, truncate with `as int`, or divide whole with `x ÷= 2`, which gives 3.  

Exact numbers raise divide by zero, which `try` catches (`try 1 / 0 else 7` is 7); computed floats give ∞ and NaN as  
IEEE says. Infix `%` is the remainder; after `use spoken`, `10%` is 1/10 and `50 % of 200` is 100. English number words are  
numbers where nothing of that name is bound: `one plus two` is 3. `x ↑ n` is the power of a whole n and `x ↓ b` the log base b.  

# Uncertain values  

`x ± r` is a worst-case interval <!-- lib/uncertain.wax -->: `(5 ± 1) + (2 ± 1)` is 7.0 ± 2.0. It shows only the digits its  
spread justifies, two significant digits of the ± part: `(6.0m ± 0.3m) * (2.0m ± 0.2m)` is 12.0 ± 1.9m², never  
13.860000000000001. A comparison of two ± values answers only when it is certain.  

A glyph number `3½`, `2¾`, `½`, `-1¼` is one numeral shown as a decimal (3.5, 2.75, 0.5, -1.25). An exact quotient  
whose decimal never ends shows its period overlined, `x: real = 2; x / 3` is 0.6̅; terminating quotients stay plain  
decimals.  
