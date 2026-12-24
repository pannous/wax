[[Types]] and [[classes]] are the same  
[[schema]]s are adhoc types orthogonal to data.  

The idea is to push the [[optional]]ity of fields to specific use cases:  

Fields can be made required in function declarations via `with` [[keyword]] or nested [[schemas]]:  

Now the function `age` is applicable to all classes and sub-classes of `car` _provided they have a year property_!  


The [[scheme]] of the type can be adhoc and deep within function declarations:  
```arrival time of package{destination{address{zip or street}}} = calculate distance to zip …```
To avoid redundancy, the type scheme leafs act as local symbols, so in the above example 'zip' is available to the block.

The [[untyped]] variant would just be
```arrival time of package is calculate distance to its zip```
Relying on deep [[accessor]] [[indexing]]  

### [[struct]]s and named tuples  
structs are instances of classes without the [[header]] in memory.  
Or put the other way round: classes are thin meta wrappers around structs.  
While the type information for struct instances is only available at compile time, the [[header]] of [[class]] [[instances]] is part of the data in memory.  

Compare with NamedTuple(x: Int32, y: String) in ruby and record in C#  

### TODO  
Connect with typed [[data]] DSL and patterns, and pattern matching  