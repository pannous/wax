# range  

Wasp has two [[range]] [[operator]]s ,  
including the end: 1 to 4 == 1 2 3 4 == 1...4 == 1…4  
excluding the end: 1 upto 4 == 1 2 3 == 1..4 == 1..<4 (note the two dots, not three)  


```text
# a program and its output
print 1…5
1…5

for i in 1…5
    print i
1 2 3 4 5
```

see [[iteration]] and [[for]] loops:  

```
for 1..10 : print it // excluding 10
for 1...10 : print it // including 10
for 1 to 10 : print it // including 10
for 1 upto 10 : print it // excluding 10
```

A range is a value of its own, a `Range`, that never changes and shows as written: `1..5` shows `1..5`. `for`, `map`,  
`sum` and indexing walk it (`sum(1..5)` is 10, as `..` stops before its end); `list(1..5)` makes the list  
[1, 2, 3, 4].  
