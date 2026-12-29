# List  
A list is an ordered set with potential duplicates and elements reachable via index or position.  
A list can contain items of [[any]] kind, or a specific [[type]] or of different [[subtype]]s.  

`(1 2 3) {1 2 3} [1 2 3]` all denote a list of (positive) (natural) numbers with 3 elements.  
`{a:1 b:2 c:3} [a:1 b:2 c:3] (a:1 b:2 c:3)` all denote a [[map]] with 3 elements, which is a special list of [[pair]]s.  
<!-- not yet without commas: `{a:1, b:2, c:3}` works -->.  

The fundamental data type of lisp is a list,  
The fundamental data type of wasp is a node:  

A [[node]] can express different forms of [[data]], it can contain [[value]]s or a list of other nodes, which might be [[key]]  
-[[value]]-[[pair]]s, naturally forming [[map]]s which can be evaluated as [[block]]s.  

lists can have different grouping symbols:  
separators ',' ';' '\n' '\t' ' ' '|' and  
enclosures '()' '[]' '{}' potentially all unicode braces.  

These different enclosures have slightly different semantics:  
* () [[group]]s are used for [[tuples]] [[argument]]  
* {} [[object]]s are used for [[blocks]] / [[code]] [[closure]]s  
* [] [[pattern]]s are used for [[matching]] and [[indexing]]  

All can be used for grouping in the sense of operator execution order and isolation 2 * { 2 + 3 } == 10  

Without special context, all combinations of enclosures and groupings are identical denotations for lists:  
```text
a={1 2 3}
b=[x,y,z]
c=("u";"v";"w")
d=1,2,3  # look mom, no more brackets!
e=(1;2;3)
f={
 x=1  # newline + indentation as separator
 y=2
 z=3
}// functions as lists of statements/expression separated by '\n' are still a kind of list
```

As such, cvs and tsv files are valid native [[data]] in wasp.  
Lists with different enclosures and groupings can be nested to form  
higher order [[array]]s, [[map]]s, [matrices](matrix), [[tensor]]s etc:  
`m=(1 2; 3 4)` <!-- TODO not yet!!  -->  

<!-- [[Todo]]: Different separators have different bindings: While 1,2,3 binds as one expression, 1;2;3 yields the last element as return value. ?  General ambiguity of last element versus whole thing. Todo last element only in function block context!!  -->  

### broadcasting  

Any function which can work on an item in a list can also be applied to a whole list without special syntax!  
All functions automatically consume lists via so called auto [[broadcasting]] <!-- not yet: a list given to a function of a number -->:  
```wasp
square:=it*it
square([1 2 3]) == [1 4 9]
```

`square [1 2 3] == [1 4 9]` reads two ways for an untyped parameter <!-- decision refuse-never-guess -->: the compiler asks for the parentheses, do you want to square The first list, or do you want to square the result of the comparison ('false')?  Without [[typing]] the square function, the compiler wouldn't know.  

<!-- TODO: SOLVABLE? Bare `square 1 2 3` still errors (arity); broadcasting needs a list argument — see [[broadcasting]]. -->  

### concatenation  
lists have outer and element wise operators:  
```text
x={1 2}
x x = (1 2; 1 2) // outer concatenation / juxtaposition 
x + x = (1 2 1 2)  // list concatenation
x .+ x = (2 4)  // element wise addition
```
💡 Remember (1 2; 1 2) == [[1, 2], [1, 2]] Lists are defined by their grouping, not by their brackets and separators  

### Slices  

`xs[1 .. 4]` is the sublist of of items from 1 [[upto]] 4  
<!-- internal: , sharing them with `xs`: a slice costs no copy, however long the list.  -->  
A write to either one shows in that one alone: setting, adding or popping an item of a slice leaves the list it  
is cut from as it was, and a write to that list leaves its slices.  
```wax
items = [1, 2, 3, 4, 5]
middle = items[1 .. 4]   # [2, 3, 4]
middle#1 = 20            # middle is [20, 3, 4], items stays [1, 2, 3, 4, 5]
```

### Appending  
`+` and `+=` append an item that is no list; a list is concatenated. `t = []` starts a list:  
```wax
xs = [1 2 3]
xs + 4      // [1 2 3 4]
xs += [5 6] // xs grows in place: [1 2 3 5 6]
t = []
t += "a"    // ["a"]
```
`t = ø; t += "a"` fails: start a text with `t = ""`, a list with `t = []`.  



The following is typical data with implicit lists in [[wasp]]:  
```wasp
v=[1,2,3]
m=(1 2 3, 4 5 6)
t=(1 2, 3 4; 5 6, 7 8)
```

Spaced values are a list: `v=1 2 3` is `[1 2 3]`, and so is a line of its own like `1+1 2+2`.  
A space before a glued sign starts a new item there too: `v = 5 -2` is the list `[5, -2]`; `5 - 2` and `5-2` subtract.  
Unbracketed `v=1,2,3` asks whether it is a list or separate statements; use `v=[1,2,3]`.  

Because space, comma, semicolon and Newline have decreasing [[binding]], they can be used to form arrays, matrices,  
tensors of three, four or higher dimension.  

The fundamental data type of lisp is a list,  
The fundamental data type of wasp is a [[node]]  
which contains a list of other node_pointer, a [[value]] and or a 'next' node which might form  [[key]]-[[value]]  
-[[pair]]s, naturally forming [[map]]s which can be evaluated as [[block]]s:  
```
{a b:c d{e f g}}
```

When space, comma, semicolon or newline are used purely unmixed inside list brackets or in data, their usage is equivalent, all forming the same list:`[1 2 3] == [1,2,3] == [1;2;3]`.  
`;` and newline bind loosest. A block literal is a value: `{1;2;3}`, `(1;2;3)` and `[1;2;3]` all keep every item and evaluate to the list `1 2 3`, `{a:1⏎b:2}` stays an object with both keys. Running a block (the program root, a function body, an `if`/`while` branch) evaluates its items in order and yields the last one: the program `1;2;3` evaluates to `3`, `'hello';(1 2 3 4);10` evaluates to `10`, `f:={1;2;3};f()` evaluates to `3`. Space and comma bind tighter and always form value lists; `(1 2, 3 4; 5 6, 7 8)` is a tensor.  
In context however their semantics vary (as seen above in case of the tensor, or ubiquitously in programming code blocks).  

Inside a list without commas, a space before a glued sign starts a new item, whatever stands before it:  

```wax
a = 5
[a -1]   // [5 -1]
[a - 1]  // [4]
```

`[a-1]` and `[a - 1]` subtract; outside brackets `x -1` is the list `[x, -1]` too.  


<!-- Todo: maybe add compiler warning for [] lists:   -->  
<!-- "patterns [] have special semantics in wasp and should be avoided as lists. Use () for lists instead" -->  

# Tuples  
A tuple is a [[list]] with fixed length and fixed size.  
A named tuple is a map with fixed keys, length and size.  

`(1 2)` is a list; format prints it back as `(1 2)` <!-- open: whether the value prints `(1 2)` or `[1, 2]` -->. It adds like any list:  
`(1 2 3) + (4 5 6)` is `(1 2 3 4 5 6)`, element-wise is `.+`.  

Unlike in some other languages, tuples in Wax can be both mutable and immutable (constant final).  

To be safe Wax has explicit element wise operations .+ etc  

Todo: can the ++ operator be overloaded for tuple concatenation ? Conflicts with element wise increase  

# Arrays and Vectors  
In wax a list holds any elements, numbers unboxed, so there is no separate vector type: a list of ints is `ints`  
or `list of int`.  

The list words are there without `use`, as a method or a function alike: `[3 1 1 2].unique()` and  
`unique([3 1 1 2])` are both `[3 1 2]`.  

Arrays are lists of fixed type and fixed length: see [[array]].  

```
x: 10 * int
y: 20 * char
z: persons
```

Note that in Wax, a [[char]] is a text of one unicode character; its number is its [[codepoint]]  

Internal note: Wax arrays are allocated in wasm linear memory, thus on 'heap' so to speak.  

## Spread  

A spread splices a list into a list literal, written `...xs` as in JavaScript or `*xs` as in Python:  

```wax
xs = [1 2]
[...xs, 4]    // [1 2 4]
[0, *xs]      // [0 1 2]
```

## Python's words  

`a = []` and `b = {}` start empty, and Python's list and dict words work as aliases: `xs.pop(i)`, `xs.clear()`,  
`xs.extend(ys)`, `reversed(xs)`, `tuple(xs)`, `m.pop(k)`, `m.update(n)`, `m.setdefault(k, d)`,  
`m.items()`, `dict.fromkeys(ks, v)` after `use python` <!-- not yet, waiting for a pair type -->. `xs.index(x)` counts from 0 as in Python; wax's own `xs.index_of(x)` is the position, from 1.  

# Typed lists  
Lists of objects are denoted by semantic plural 's'.  

Equivalent syntax <!-- planned: `list of numbers`; dropped: `number[] x`, `x = number[]` -->:  
```wax
numbers x  // Wax style
x : [number]  // Swift style
x: numbers
x: list of number
x is list of number
x is list of numbers
x: number list  // English order, as [number]
```

# Counted lists  
Multiply a number with the type to get fixed-sized initialized arrays:  
```
my_data:   10·byte
my_vector: 10·float32
```

# Dependent types  
Wax uses [[dependent]] type [[theory]], Meaning subtypes can be defined with specific constraints:  
```type list_pair < list where it.count==2```
<!-- todo? -->

[[danger]] : 
`numbers x,y,z` means x,y,z are each of type number (not each a list)!

# vector
A vector is a list with a fixed length, expressed via [[dependent]] type:
```type vector<t:Type, n:int> = n*t ```

A dot product is `dot(x, y)`.  

[[gpu]] types like vec2f are expressed in wasp transparently: [1,2] can be used as vec2f on the CPU and GPU in shader kernels directly: the compiler will take care of 'fitting' the correct type.  

<!-- internals:  
### Internal representation  
Typed arrays have Node kind `Type::arrays` and any Node [[type]].  

Untyped arrays and typed vectors are represented via Node kind:  
```cpp
enum Type {
    // each class can be made into a typed list / vector int => int[] :
    classe, // as Java class,  primitive int vs Node(kind==int) == boxed IntegerType.
    vectors, // any[] vs Node[]  list of type class!  e.g.  numbers xs => xs.type=number(type=vectors)
    arrays, // Node[] vs any[]  untyped array of Nodes. Unlike vector the node is NOT a class!
}
```
-->  

# List initialization  

`[]` is empty, not missing: `[] is empty` is yes, `[] == ø` is no.  

## Growing, filtering, sharing  

- `size`, `count` and `#` count items (`len(x)` works, with the hint `#x`); bytes are `byte_size`.  
- A list does not grow past its end: `xs[5] = 2` on a one-item list throws a catchable `index out of range`.  
- `xs + item` and `xs += 3` append an item that is no list; a list on the right concatenates, `[1, 2] + [4]`.  
  `.+` adds element-wise.  
- Spaced values are a list: `xs = 1 2 3` has three items.  
- `xs where it > 1` filters; `xs.pop()` gives the last item.  
- Lists and maps are shared like instances: after `n = m; n.a = 2`, m.a is 2; `x.copy()` and `clone(x)` copy deeply,  
  the lists and maps inside included: after `b = copy(a)` for `a = [[1]]`, `b[0][0] = 9` leaves a as [[1]].  
- A list of numbers' Euclidean length is `norm(v)`; `length` stays the count.  
- A range holds only its ends; `1 to 4`  
  includes 4, `1..4` does not (see [[range]]).  
- `2 in xs` is yes or no; `count(2 in xs)` is refused with the did-you-mean `xs.count(2)`.  
- `xs.all(x => x in t)`: every item of xs is in t.  
- `xs.add(2)` appends; round brackets are a plain list too: `a = (1, 2, 3); a#1 = 9` gives [9, 2, 3].  
