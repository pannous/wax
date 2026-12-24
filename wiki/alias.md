# alias  

Aliases are an important mechanism in Wax to norm synonyms.  

The idea is that developers don't need to memorize specific variants (length, size, count) but are directed to the standard (correct/main) form. The normed synonym is handled at an early system level, similar to how in python the '+' operator resolves to the method 'add' on objects.  

# cross resolution  
If an object defines any synonym (e.g. one of length, size, count), this property can be accessed via all forms of its aliases. <!-- todo? A compiler warning may be emitted suggesting to use the 'main' form. -->  

# ambiguous resolution  

If an object defines multiple synonymous properties (e.g. length, size, count) these can still be used individually. A compiler warning may be emitted, warning  
developers that they are overloading aliases.  

# adding aliases  

aliases can be added at compile time and runtime via keyword `alias` :  
`alias length => count` (the new name points to its meaning) or `alias count <= length` (the same, canonical word first).  
The arrow says which word is the standard form; plain `alias length = count` is refused with that fix, and `wax fix`  
rewrites it.  

# aliasing internal keywords  

internal keywords can have aliases too, similar to c's `#define`, but they need to be quoted as [[symbol]] :  

`alias typedef => :alias`  

# type aliases  

`type Long = int` names a type, the same type under another name;  `is` tests types:  

```wax
type Long = int
x = 3
x is Long       // yes
"a" is Long     // no
30 is Long      // yes
```

# subtypes  
`type Color < int` declares a subtype:  

a Color is an int (every int word, operator and int parameter takes it), an  
int becomes a Color by `as`: `0xFF0000 as Color ≈ red`  
or where a Color is declared: `a:Color = 0xFF0000`  
and Color may add or override words. Its own text is the one a Color prints by only where that text is called directly, as a template calls it:  

<!-- planned: `3 years is Age` (card age-type-duration) -->  
```wax
type Color < int
text(c: Color): text := "color " + (c as int)
"${5 as Color}"     // "color 5"
(5 as Color) + 1    // 6, a plain int
3 is Color          // yes
type Age < duration
3 years is Age      // yes
```

A list type too, a plural type word or a type phrase:  

```wax
type Bytes = list of byte
len(b: Bytes) := #b
len [0x00, 0x61, 0x73, 0x6D]        // 4
```

An alias is only another name. When the values are something of their own, say wasm code that prints and checks  
itself, declare a subtype: `type Code < list of byte` <!-- planned: card subtype-of-phrase -->.  

# aliases.wasp  

# [[operator]]s  
operator alias are important for unicode :  
The following shall be mapped early to minus early in parsing (done: `5 – 3` is 2):  
```text
0x2010  8208    HYPHEN  ‐
0x2011  8209    NON-BREAKING HYPHEN ‑
0x2012  8210    FIGURE DASH ‒
0x2013  8211    EN DASH –
0x2014  8212    EM DASH —
0x2015  8213    HORIZONTAL BAR  ―
```
etc  
range  

The whole [[Uniscript]] table is quite large, but can be loaded once per compile, also for other automatic aliases of English words and Unicode  
<!-- TODO ^^ -->  

# aliases in wasm  

To express aliases inside wast/wasm use the `_alias_` naming convention prefix:  

```wasm
	(export "log10"        (func $log10))
  (export "_alias_log₁₀" (func $log10))
  (export "_alias_₁₀⌞"   (func $log10))
  (export "_alias_10⌞"   (func $log10))
```

Wax takes care of the semantics.  

<!-- ⚠️ Todo: does wasp have access to the (func $log10) name? otherwise this convention is dependent on previous declaration of `(export "log10" (func $log10))`.  

Ugly workaround: `(export "_alias_log₁₀__log10")`  
 -->  
<!-- # Todo how to norm? -->  

<!-- Todo check It works, even on these keywords: -->  
```
alias trust => :unproven
alias believe => :unproven
```