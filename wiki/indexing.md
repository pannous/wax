# indexing  

Wax offers  
* zero based indexing (a b c)[1] == b, type index  
* one based indexing {a b c}#2 == b, type position  

`#` with a blank before it and none after counts: `letters = "abc"; n = #letters` is 3. Glued on both sides it  
indexes: `letters#1` is "a".  

# index or position?  

wax has [[polymorphism]] for its [[return]] type, so what we want/need can decide what we give/get:  
position p = find "b" in: "abc"  // 2  
index i = find "b" in: "abc"  // 1  

If we don't specify the type here, we get an ambiguity error  

An index (from 0) and a position (from 1) are both ints, and wax tracks which one a value is. `xs.index_of(x)`  
gives a position, 0 where x is not in it. `argmax(xs)` and `argmin(xs)` give an index. `xs.insert(v, at: i)` takes an index. A variable  
can be declared either one: `p: position`, `i: index`. When one meets the other's brackets it is converted, so  
`xs = [10 20 30]; xs[xs.index_of(20)]` is 20. Arithmetic keeps the kind: `xs[xs.index_of(10) + 1]` is 20, the  
next item. The difference of two positions is a plain count. Adding two positions, or two indexes, is an error.  

A negative index or position counts from the end, as in Python: `xs#-1` and `xs[-1]` are both the last item, `xs#-2`  
and `xs[-2]` the one before it. 0 is the one number that is no position: `xs#0` is an error.  

For `xs = [10 20 30]`:  

| | index `xs[i]` | position `xs#p` |  
|---|---|---|  
| counts from | 0 | 1 |  
| first item | `xs[0]` is 10 | `xs#1` is 10 |  
| last item | `xs[2]`, `xs[-1]`: 30 | `xs#3`, `xs#-1`: 30 |  
| 0 | the first item | an error, no position |  

A text says what it counts: `t.find(part)` is a position in characters (from 1, like `t#p`),  
`t.byte_index_of(part)` an offset in bytes (from 0). A bare `t.index_of(part)` counts as find does, with a warning.  
A declared count holds the value counted its way: for `t = "abc"`, `i: index = t.find("b")` is 1. The unit is part of  
the type: for `t = "a👍🏽b"`, `byte index b = t.find("b")` is 9 and `byte position` 10; giving a byte count to a  
character count, or back, is an error. `offset` is another word for index.  

A range takes a slice: `xs#(2 to 3)` and `xs#(2…3)` are positions 2 through 3, `xs[1:3]` indexes 1 up to 3 as in  
Python; both give `[20 30]` for `[10 20 30 40]`. It works on a list of objects too: `people#(11…20)` is a page of  
ten.  
* map field object accessors:  


* `{a:1, b:2}["a"] == 1`  
* `{a:1, b:2}.a == 1`  
* `a of {a: 1, b: 2} == 1`, as `of` reads a field ([[possessive]])  

# Direct access  

Bracket indexing is as a general rule close to metal:  
"abc"[1]='B' manipultates the byte sequence blindly,  
whereas  
"abc"#2="β" sets the [[character]] unicode safely.  

<!-- open questions:  
The bracket version allows complex expressions, whereas `'#' 'in' and 'of'` [bind](precedence) tightly, so  

`1 + 1 in {1:2} == 1 + {1:2}['1'] == 1+2`  
TODO: REALLY ?  
`1 + 1 in {1:3} == (1+1) in {1:3} == false`  
Solution: compiler error: mixing indexing and [[expression]]s needs [[grouping]]  

`{a:1 b:2}[a]` is related to [[pattern]] [[matching]] and [[evaluation]]  
`{a:1 b:2}(a)`  
-->  
