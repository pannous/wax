# Nullable Types and Typed Null.  

null, nil, ø is a [[falsey]] keyword / constant, which can be avoided with [[optional]] [[typing]]  

Vulgarly, [[unknown]] is a well defined null,  
whereas [[undefined]] is an ill defined null.  

## Nullable Types  

All types can be expressed to be [[optional]], that is their values are allowed to be [[missing]] [[empty]] or in old terms: [[null]].  

The optionality is part of the variables (and parameters). It is written with its own [[sigil]], `?` after the type:  

```
class contact {
 name: text
 email: text?
 phone: text?
}
```

It makes the code more readable and behave like [[swift]], [[kotlin]]  
and [dart](https://medium.com/dartlang/why-nullable-types-7dd93c28c87a); avoiding the overly verbose Optional<>, Some<>, Maybe … syntax of [[rust]] and haskell.  

## Typed Null  

It is important that (except in unsafe code) null is a keyword, not an object.  

<!-- So `Person? may_be_missing = null;` is just syntactic sugar for `Person? may_be_missing = Person.null`. -->  

In English we say John is a missing person, not John is a missing.  

Instead of the [[swift]]y `if let x_found=maybe_x {}` syntax, Wax uses `if truthy {}` control flow analysis:  

Conversely to test if an [[optional]] value `may_be_missing` is empty, check with  
```text
# sketch: alternative absence tests
if may_be_missing empty {}
if may_be_missing absent {}
if may_be_missing missing {}
if may_be_missing unknown {}
if may_be_missing undefined {}
if not may_be_missing {} 
```

## Errors  
Optional types can also hold an [[error]]  
String? possibly_email=some_func()  
check via  
`if may_be_missing failed {}`  


!!! there is never any need to check for combinations of these keywords:  
if may_be_missing unknown or may_be_missing undefined {}  

Instead, they are either synonymous or strict sub concepts, in any case one keyword always captures all destitute cases.  

The [[empty]] keyword really checks missing or empty.  
<!-- Todo: It is redundant to the [[truthiness]] check `if not may_be_missing {}` -->  

<!-- In addition to the swift-like optionality operator '?'  
`cat{name:string?}` Wax has a [[required]] operator '!'  
`cat{name:string!}` which is different to the default  
`cat{name:string}` in the sense that … <<todo>>  

null types / typed nulls can be represented via [[smart pointers]]. -->  

<!--  
TODO: Only specify these edge cases if they are really important somewhere  
ø is absence; an empty value is a value of its own kind.  
`[] == ø`, `"" == ø` and `{} == ø` are yes,  
but `([] === ø ) == no` etc  [] =!= ø means they are not identical. So very similar but distinguishable  

and `x is ø` asks only whether x is missing (`[] is ø` is no).  
Test emptiness loosely, with `is empty`, `if no x` or `if not x`, never by  
comparing with ø, `[]` or `""`; "has items" is a plain `if x`. `{}` written in code is an empty map and prints `{}`,  
never ø, and the keys of an empty map are the empty list: `{}.keys` is `[]`. `∅` is ø written another way (a got-it  
note says "I meant: ø").  
 -->  


<!-- ø ≈ empty as singleton class, type(ø) == empty or "class empty"  
[[null]] non-existent, typed or untyped ≈ nil, ø -->  