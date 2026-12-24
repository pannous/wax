[[key]]-[[value]] pairs are a fundamental building block of the Wax language:  
`hello:world` is an [[object]] with name hello and value world (both unspecified symbols)  

builtin [[data]] and [[block]]s are [[map]]s of key pairs.  

In fact any map is just a [[list]] of pairs and  
any list of pairs is a [[map]].  

Since it is the fundamental building block of wax there is no special [[type]] 'map'  

[[group]]s of pairs are named [[tuple]]s :  
`(a:1 b:2 c:3)`  

⚠️ `a:b != (a b)`  
There is a fundamental difference between key-pairs and true pairs = 2-[[tuple]]s!  
In key-pairs the key is always a symbol, in true pairs it can be any object.  

<!-- In the node representation, the key is just the name string of the key node, unless the key also has children, in  
which case the child is the key. This is useful for complex matching (sketch: `switch x: x > 1 : …`) -->  

<!-- ⚠️ `a:{x:1} != a{x:1}` keyNodes are different to node_pointer with values -->  

<!-- Todo: we need a better name for 'key': holder vessel couple slot duo twain duplet construct piece record -->  

<!-- arbitrary keys ARE possible in builtin data by using the next/children field of node_pointer -->  
