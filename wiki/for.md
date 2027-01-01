# for  

The keyword `for` denotes [[iteration]] over [[list]]s or [[iterator]]s  

One common example would be to iterate over number [[range]]s:  

```
for 1..10 : print it // excluding 10
for 1...10 : print it // including 10
for 1 to 10 : print it // including 10
for 1 upto 10 : print it // excluding 10
```

# for … in  

While the [[in]] operator may return lists compatible with `for`, it may also return other objects. In this case `in`  
binds with `for` to iterate over all such items:  

``` 
3 in [1,2,3,4] // yes; the position comes from [1,2,3,4].index_of(3) == 3
for x in [1,2,3,4] : print x // different situation
```

Same with `of` `from`  

`use ruby` brings Ruby's loop: `for x in 0..3 do print x end` is `for x in 0..3 { print x }`.  

# for … in … where  

`where` after the list takes only the items its condition holds for, `it` or the loop's own name the item; a loop variable named like a  
[[type]] is a name like any other and takes every item:  

```wax
class friend{name:text}
class foe{name:text}
for x in [foe("Ann"), friend("Bob"), foe("Cy"), friend("Di")] where it is friend: print x.name   // Bob, Di
```

<!-- hidden, speculative loop filters by condition or pattern:  

# for [[LAMBDA]] [[CONDITION]] in …  

```
for (it>2) in [1,2,3,4] : print it 
```

# for [[PATTERN]] in …  

```
for (even number) in [1,2,3,4] : print it 
```
-->  

<!-- Runs today (wax) -->  

The end of a range is read once, before the first round, as in Python: `n = 3; for i in 0..n { n = 10 }` runs three  
rounds.  

A loop without a name calls its item `it`: `for xs: print it`.  
Each item prints with `for name in text: print name` <!-- decision rust-cleanup-drops: the shorter `print name in text` was dropped -->:  

```wasp
for letter in ["a", "b"]: print letter
```

```wasp
for c in "hey": print c
```
