# each  

The each keyword is a short operator similar to the [[for]] [[loop]] , where it sits between the iterable and the action / block  

[2, 4, 6] each it ÷ b == [1, 2, 3]  

It is the English long form for dotted [[operator]]s  

`a .÷ b = a each it ÷ b`  


Used as a function, `each` maps: `each [1, 2, 3] {it * 10}` is [10, 20, 30], as are `[1, 2, 3].each {it * 10}`  
and `each([1, 2, 3], x => x * 10)`. As a statement it loops: `each [1, 2] {print it}`.  

<!-- TODO: Clean this up conceptually, and then bring the language to the correct spec ^^  -->  