Iteration is often implicit since all functions are automatically [[broadcast]]ed on [[list]]s and pair values:  

```wasp
to square number := number * number
square [1 2 3] == [1 4 9]

square [a:1 b:2 c:3] == [a:1 b:4 c:9]
```

The [[all]] keyword takes a [[block]] on the left or right making it a [[functor]] similar to [[map]]:  
`delete all files`  
`all files {delete it}`  
`all processes start` // here start is un[[charged]] code, identical to  
`all processes {it.start}`  

[[math]]ematical signature:  

```text
 all :: block `all` iteratable  | `all` iteratable block
 each :: action `each` iteratable  | `each` iteratable action 
```

Todo: what if the block retuns an iteratable? [[Ambiguity]]?  

Again [[broadcasting]] should make the `all` keyword superfluous in many situations. The print walks `print characters in "hello"` and `print all characters in "hello"` were dropped <!-- decision rust-cleanup-drops -->; the loop says it:  

```wax
for c in "hello": print c
```

Other Iteration see [[for]] keyword:  

```
for 1..10 : print it 
for each char in text: print char
for x in [foe1, friend1, foe2, friend2] where it is friend: print x 
```

Interesting: [[string]] Iteration Interesting: (structurally) [[matching]] for [[condition]]  

Here we see overlap with the `that` keyword <!-- not yet in wax — worked in the python [[Wax]] implementation -->:  

```text
nums=[1,2,3,4]
print nums that are even
```

The keywords, functions or functors `each` `any`  and `all` are reserved. On lists, `each` / `all` as `for`-like forms run<!-- today; English set filters do not yet -->:  

```wasp
each [1,2,3]: print it
all [1,2,3]: print it
```

<!-- not yet: `all numbers > 2` as a filtered iteration (card all-filter-iteration) -->  
```text
all numbers > 2: print it
```

The last example may seem difficult, but it is just the `>` operator acting on the whole set via [[broadcasting]]  

[[Question]] when and why would `for` `for each` `for any` and `for all` ever differ?  

open [[questions]]  
