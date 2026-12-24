# reference  

A reference is an abstract handle to an object.  

# references in [[Wax]]  

see [[Variable]]s for now  

# reference in wasp  

Wasp as data language can represent cyclic graphs through references independent of the consuming programming language (  
like [[Wax]]).  

A node can refer back to an enclosing node by its plain name; in words `ref a` (a variable or function you name `ref`  
wins). A reference stays a name, so a cyclic graph prints without looping, and a path follows it:  

```
x = a{
	b: 2
	c{ parent: a }
}
x.c.parent.b   # 2
```

<!-- open: Variables are referenceIndices to values.  
peter=person#2  

One needs to distinguish between changing the reference and changing the value of the reference.  
(In c this is achieved via *x=7 or int &y=… y=8).  

In Wax this might be achieved with special keywords `reference` or `value` or `inout`: -->  

As in swift, reference is the standard modus operandi, only when attributes are charged will a true copy occur :  
Swift doesn't copy until there's a mutation or the possibility of mutation.  

<!-- Internal usage:  

Special hardwired ternary operators: array#position=value, list[index]=value, data[pattern]=value, condition?then:else  
The first cases can be handled via [[reference]]s -->  

b = a for lists and instances: shared, a copy is written copy(a)  

# copy  
every object has copy(), deep by default, or copy(shallow: true)  

also see [[conversion]] how the compiler needs to take extra care to preserve identity through automatic repackaging  