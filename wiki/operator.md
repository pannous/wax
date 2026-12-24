# operators  

An operator is just a function with a special syntax: It can sit right in between two elements, in front of or behind one:  

Functions expect their arguments on the right hand side  
Prefix operators expect their arguments on the right-hand side `-x, ++x, !x, ½x`  without space!  
Infix operators expect their arguments on both side: `x+y` `x*y` ...  
Suffix operators expect their arguments on the left-hand side e.g. ²=square `x²`  
Circumfix operators such as (...) {...} "..." ‖-5‖  surrounding data are currently built in only.  

<!-- N-ary operators are currently not supported ( x = 5 % 7) -->  
  <!-- todo: because they can be rewritten x%7==5 ? ) -->  
General N-ary operators are currently not supported ( e.g. mathematical equals-with-respect-to x == y % z  todo:  
because they can be rewritten x%z==y%z ? ) -->  
Special hardwired ternary operators: array#position=value, list[index]=value, data[pattern]=value, condition?then:else  

The first cases can be handled via [[reference]]s  

UTF symbols and their english aliases are almost completely identical when parsing and evaluating 1 + 2 == 1 plus 2 == 1  
add 2  

# custom operators  
```
infix operator ⊕ := left + right
operator ⊗ has precedence above *
```
The last statement influences the order in which the operator is applied, for [[precedence]] see below  

# operator overload  
All operators and functions can be defined "overloaded" for custom types, but not changed for existing types  

`+(male:Person, female:Person) := "married!"`  

<!-- goals: Operators follow an alias hierarchy, so a & b will try to invoke `et, and, add` and may even fallback to `plus combine concat`, or let the compiler suggest such fallbacks if the functions are not implemented on the object. (see aliases.wasp) -->  

# Builtin Operators  

In principle, almost any Unicode sign can be used as an operator.  
However, some are predefined by the language.  

List of builtin operators and their variants:  
<!-- planned: the words that do not work yet: et, subtract, mul,  
multiply, equal, more, bigger, less, smaller, to-the, `^|` (card operator-word-aliases); increase, decrease, divide … by  
(card mutation-phrases); nr and the ordinals 1st 2nd … (card ordinal-index-words). -->  

et &  
and && ⋀ ∧  
or || ⋁ ∨  
xor ^| ⊻  
not ! ¬  // !x only bound!  todo ! IO Effects in Lean don't need exclamation points. Why do we?  
add +  
plus +  
minus subtract sub -  
times mul * × ⋅ multiply  
divide /  
floor-divide /! ÷ div  
mod modulo %  
be :=  // definitional  
<!-- * equals =   todo: only definitional? unified view possible? -->  
has ∋  
has no ∌  
in ∈ : is in  
not in ∉ : is not in  
is ⋸   // "can-be / could-be / 3 is 3.0     3 is int   3 is float  3 is real  2 is even   'a' is char   'a' is text     similar subtype property proposition  
similar ~ ~~ : looser  
approximately circa ≈ ⋍  
equal equals ≟ == ≡ ﹦  
identic identical  === ≡   // ≢ ⧥  ⚠️ ≡  
equivalent congruent ⩧  
<!-- : numbers within 1e-9 relative (`tolerance`) or 1e-12 absolute near zero (`sin(π) ≈ 0`), texts ignoring case and accents -->  
<!-- A bool is ≈ anything of the same truthiness (`yes ≈ 2`, `no ≈ ""`). Lists, `{…}` objects and instances are ≈ when  
  they have the same shape and their entries are ≈ one by one, nested too, objects in any order:  
  `{x:1 y:2} ≈ {y:2.0000000001 x:1}`. Any other two values compare with `==`. -->  
<!-- , numbers within 1% (`rough_tolerance`), texts also ignoring surrounding whitespace and punctuation: `"Hello!" ~ "hello"`. -->  
<!-- A class's `approximately` or `similar` method, if it defines only one, serves both -->  
more > bigger higher greater  
less smaller <  
exp / to the power ^ ↑ : `9^½ is 3;  2↑3 is 8`;  
<!-- ↑ takes a whole exponent (`2↑0.5` is refused, naming ^) todo why? just overload?? -->  
log to a base ↓ ⌟ : `8↓2` is 3, log base 2 of 8; `b⌞x` puts the base first.  
  `log(1000, 10)` is exactly 3 (bases 10 and 2 use log10 and log2); `log([1 100], 10)` is `[0 2]`  
  ↑ and ↓ are typed infix operators of numbers (lib/prelude.wax); another type overloads them beside the numbers:  
  `infix operator ↑(v: V, n: int) := V(v.x * n)`  
square_root √ sqrt  
increase ++  
increase … by  +=  
decrease --  
decrease … by  -=  
divide … by  /=  
to … / … be :=  
to-the ^  
be :=  
is := or == or instance isA  
glue colon :    // pairing operator for maps and types {a:1} x:int=7  
then colon :   // in if statements  `if x>0: print x`  todo: general block opener! if just takes pair  
as colon :      // in type pair statements, parameters, return type  
element colon : ∈   // a:nat == a∈ℕ   in type statements ^^  
in ∈   //  "a" in "abc"   "a" ∈ "abc"  
then pipe |  
of in @ ∋ 𓏲 ο ω o'  
dot . ‘s ’s  // property / field access x.y get(x,y) and x.y=z set(x,y,z)  
dì . の 的   // same as dot, vs french de ≈ of  
that / with / which / filter / index []  # todo allow Prop as pattern in ·[·] !  
position nr 1st 2nd 3rd 4th nth _th ·#·  
count length size #·  
xor ⊻ ^|  
nand ¬& ⊼ : not (a and b)  
is not : not (a is b), `3 is not 4` is true  
to ... …       // range including end  
upto .. ..<     // range excluding end  
to function   // definition at line start  
Λ λ lambda  // anonymous function definition anywhere (also special syntax => {it*it} )  

### Caution: ^ in [[Wax]] is power “to the”, xor is ^| ⊻  

### Right associative operators  

Most operators group from the left: `8 - 4 - 2` is `(8 - 4) - 2`. These group from the right:  

```wax
2^3^2          // 512, 2^(3^2), as in mathematics
a = b = 3      // a = (b = 3), also :=
a ?? b ?? c    // a ?? (b ?? c)
x ? y : z ? w : v
int -> int -> int   // int -> (int -> int)
b of a of x    // b of (a of x), the reverse of x.a.b
```

`of` reads like English: “the length of the names of the people” is length of (names of (people)), while the  
possessive reads the other way round, as `.` does: “the people's names' length”. English lets a describing *of* attach  
further left (“the Prince of Wales of 1900”, “a picture of the president of great value”); in wax such a fixed name is  
one identifier and a description is a field or filter, and `(a of b) of c` groups from the left explicitly.  
`in` chains the same way after a selector word (chars, characters, letters, words, lines, keys, values):  
`length of characters in "hello"` is 5. Elsewhere `x in xs` stays membership.  
A plural field reads the field of every item of a list: `names of people` and `people.names` give each person's name.  

## Broadcasting  

A function that takes one item also takes a list, and gives the list of its results ([[broadcasting]]):  
`square [1 2 3]` is `[1 4 9]`. An operator does not. Write a dot before it to use it on each item:  
`[1, 2, 3] ./ 2` is `[0.5 1 1.5]`. Without the dot an operator has its own meaning for lists: `+` appends an item and concatenates a list, `[1 2 3] + 4` is `[1 2 3 4]` ([[list]]), and  
`==` compares whole lists. `*` on a list reads two ways, multiply each item or repeat the list, so `[1, 2] * 2` is  
refused, naming both.  

A map broadcasts over its values: `square {a: 1, b: 2}` is `{a: 1, b: 4}`.  

So wherever an item fits, a list of such items fits too.  

### Dotted Operators  
The dotted operators `.+ .- .* ./ .^` work item by item.  
The dot syntax is available automatically for all existing and new operators  

### [[each]]  
`each` keyword `a .÷ b = a each it ÷ b`  

### Operators in no order  

Two operators that stand in no order with each other take the one reading whose types fit, without a warning:  
`type of 7 ÷ 2` is `type of (7 ÷ 2)`, since no `÷` takes a type. Only where both readings fit is the mix refused,  
naming both: `square of 3 + 1` asks for `(square of 3) + 1` or `square of (3 + 1)`. `wax format` writes the brackets of  
the reading it took.  

A function written with its arguments after a blank is an operator by another name, and the same holds for it  
([[precedence]]): it takes the whole expression after it, `square 3 * 3` is `square(9)`, and where only the shorter  
reading fits, the shorter: with `area(s: Shape)`, `area circle * 2` is `area(circle) * 2`, since no `*` takes a shape. A  
second braceless call inside the argument is refused, naming both readings: `square 3 + square 3` asks for  
`square(3) + square(3)` or `square(3 + square(3))` ([[Footguns]]).  

### & and |  

Of two whole numbers, `&` and `|` combine the bits; of truth values they are the logical and and or:  

```wax
12 & 10       // 8
12 | 10       // 14
yes & no      // no, with the hint "prefer and over &"
12 and 10     // 10
```

`and`, `or`, `&&` and `||` stay logical on numbers. As an `if` or `while` condition the bits warn, since `if 8 & 4`  
is false: write `8 and 4` for the logical and, or `(8 & 4) != 0` for the bits. In a match arm `|` separates  
alternatives, and between a value and a function it is the [[pipe]].  

Keywords that resolve to operators depending on context:  

```text
is in of to from sub super
```

`=` assigns like `:=`; inside a condition it compares like `==` ([[assignment]]).  

Operators are usually [[pure]] meaning that they are side effects free and do not use global information.  

Operators can be self modifying, such as `++` and `+=`.  
<!-- C++ sample: `cout << "Hello" << " " << "world!" << endl;` -->  

## control flow keywords  
if then else otherwise  
once when times  
try catch except  
while until unless  
 
## Infix operators  
Infix operators in Wax (as in Julia) are simply functions that can be used with an alternative syntax.  

A word can be an infix operator too, its operands named as a function's parameters:  
```wax
infix operator divides(d:int, n:int) := n % d == 0
3 divides 12    // yes
5 divides 12    // no
```
`divides(3, 12)` is the call form. `operator divides(d:int, n:int) := …` without a kind is the same infix operator.  
Without parameters the operands are `left` and `right`: `infix operator times := left * right`. A declared operator  
binds like `+` from its declaration on, in its file and in the files that use it. `infix divides(d, n) := …` works too, with a note naming  
`infix operator divides`.  

A free Unicode symbol nothing defines is a name too, so a program can give it a meaning, here "if and only if":  
```wax
infix operator ⇔(a: bool, b: bool) := a == b
(1 > 0) ⇔ (2 > 0)    // yes
```
Used undefined, it says how: `operator ⇔ is not defined (define it with infix operator ⇔(a, b) := …)`.  

Every Unicode symbol that is not a letter is an operator symbol. ℕ ℝ ⅈ ∞ ∅ € count as letters: `∞x` is a name.  

A symbol glued to a word can be declared as one operator:  
```wax
infix operator ⊕s(a: int, b: int) := a * 10 + b
1⊕s 2    // 12
```
Outside a quote ’ is such a symbol, so `’s` can be declared; inside a quote it stays text: `"it’s"`.  

## Operator overloading  

The behavior of operators can be documented or changed by declaring either the symbol or the name  
`to add a tree to an image: paint tree on image`  
`tree + image := paint tree on image`  

A built-in operator is overloaded by its operands' kinds, chosen at compile time:  
```wax
infix operator *(a: text, b: text) := 7              // "a" * "b" is 7; 2 * 3 stays 6
infix operator |(a: type, b: type) := a | b          // text | int stays the union
```
A parameter's type is a kind: `function` (also a library word of one value), `type`, `text`, `list`, `map`, `int`,  
`number`, `symbol`, or `any`. The most specific overload that fits applies (fewer `any` first); one whose body is the  
operator itself keeps the built-in where its kinds fit; where none fits, the built-in stays. The overload is spliced  
in where the operator stands, so it costs nothing at run time. An operand of a class (`+(a: Vec, b: Vec)`) makes it  
the class's method instead. The pipe (`3 | inc` is `inc(3)`) and composition are written this way.  

All Operators automatically receive a self modifying variant:  
`x ⊛= b` is always a shorthand for `x = x ⊛ b` for all custom operators (⊛ here being a wildcard placeholder).  

Introducing a new operator changes the lexical specification of the language, which changes the lexical analysis. The  
arity and precedence of the operator is then part of the phrase syntax of the language, which changes the phrase-level  
analysis. For example, adding an operator @ requires lexing and tokenizing this character, and the phrase structure (  
syntax tree) depends on the arity and precedence of this operator.  

Functions group externally: square 1 + 2 == square(1 + 2) VS √4+5=√(4)+5 Operators group tighter than functions  

```
prefix operator ⁻ := it*-1
suffix operator ⁰ := 1
suffix operator ³ := it*it*it
```

A circumfix operator is a glyph pair bracketing a whole expression like parentheses; it applies its function to what it  
encloses. lib/math.wax declares the math ones, a program declares its own the same way:  

```
circumfix operator ‖ ‖ := abs     // ‖-5‖+1 is 6
circumfix operator ⌊ ⌋ := floor   // ⌊3.7⌋ is 3
circumfix operator ⌈ ⌉ := ceil    // ⌈3.2⌉ is 4
circumfix operator ⟦ ⟧ := round   // ⟦2.6⟧ is 3
```

Note that suffix operators correspond to (prefix) functions:  

```text
# x stands for any variable
x² = square x 
```

<!-- See k programming language  
https://estradajke.github.io/k9-simples/k9/index.html  
https://news.ycombinator.com/item?id=28493283 -->  

# superscript signs bind higher! `x²⁺³ == x⁵`  

Wasp has two [[range]] [[operator]]s ,  
including the end: 1 to 4 == 1 2 3 4 == 1...4 == 1…4  
excluding the end: 1 upto 4 == 1 2 3 == 1..4 == 1..<4 (note the two dots, not three)  

