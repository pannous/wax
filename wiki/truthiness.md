# Truthiness in Wax  
Wax stays close to python truthiness:  

[[Falsey]] values are treated as no by `if`, `while` and `and`/`or`:  

```wax
if '' then "truthy" else "falsy"     // "falsy"
if 0.0 then "truthy" else "falsy"    // "falsy"
if [] then "truthy" else "falsy"     // "falsy"
if [0] then "truthy" else "falsy"    // "truthy"
```

Falsy are no, 0 and 0.0, the empty text `''`, ø (nil, an unset reference), the empty groups `()`, `{}`, `[]`, an  
empty set or byte list, and an object without fields like `cat{}` (an edge case: as soon as it has fields it is  
truthy, unless its class defines `empty`).  
[[Error]]s are falsy but should be tested differently. Everything else is truthy, including `{x:1}`, `[1]`, `{x:0}` and `[0]`.  

Falsy is not equal: 0, `''` and `[]` are falsy, yet none of them is the [[bool]] `false`.  
<!-- TODO -->  

A "truthy" value will satisfy the check performed by if or while statements. We use "truthy" and "falsy" to  
differentiate from the bool values True and False.  

# Empty vs Falsy  
We can distinguish between a missing [[optional]] value and a value which is zero  
count: int? = 0  
The difference can be read as unknown or known but zero (Temperature etc).  
```
🌀count == 0
yes
🌀count == ø
no
# same:
🌀count is 0
yes
🌀count is ø  # “is it missing?”
no
```
<!-- TODO: 🌀count is missing  
yes  should be no!?-->  


`and` and `or` give one of their operands, never a bare yes/no: `a or b` is a when a is truthy, else b; `a and b` is b  
when a is truthy, else a. So `7 and "hi"` is "hi", `0 or 5` is 5, and `or` gives a default:  
`ø or 3` is 3, `name or "anonymous"` the name unless it is empty. A condition reads the result's truthiness, so  
`if 0 or 5` is taken.  
With a yes or no as one part, `and` and `or` give a yes or no: `xs and xs#1 > 0`.  

This allows general natural usage of logic for ternary conditional operators:  
`a and b or c` is similar to  
`if a then b else c`  
`or`/`else` ARE NOT IDENTICAL:  
`if 1 then 0 else 2 == 0`  
`1 and 0 or 2 == 2`  !!!  

If statements could thus be realized without any special internal logic. Only because we want to capture all different  
ways of writing if expression is some special handling necessary.  
<!-- Search [testIf](https://github.com/pannous/wasp/search?q=testIf) function to see all variants. -->  



A non-empty list is truthy whatever it holds, `[ø]` too. `[].count` is 0, and so is the size of a missing value  
(`x = ø; x.size`). `is empty` covers `""`, `[]`, `{}` and ø alike.  
