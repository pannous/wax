arguments are parameters to [[function]]s and [[closure]]s  

In Wax they can be symbolic and subject to structural [[matching]]  

<!-- parked: structural parameters with optional fields  
They take the same semantics of [[optional]], [[required]], [[constant]] and [[mutable]] as other [[variable]]s:  

```
to call person{name?, phone text, email?, mutable status} do
  telephone.dial person.phone
  person.status = called
```

unused optional fields can be omitted. Fields which are required in the callers object can be optional in the callees  
parameter and vice versa:  
an object of the following class can still be passed to the above call function:  

```
class person{
name, 
phone?
}
```

since the name is always provided it is OK to fill the optional name? parameter of the call function however it is  
required to fill the phone parameter to call the function:  

```
person john:{name:"Jonathan" phone:"899-573-5842"}
call john// ok
call person {name:"Dick"} //  compile error: missing argument field phone
```
-->  

default values are allowed on all parameters, quantities too: `f(t = 1s) := t * 2; f()` is 2s.  

Wax seeks to encourage point-free (“argument-less”) tacit programming, especially by automatic [[broadcasting]] but also by (inverse) function [[composition]] via [[and]] & [[pipe]].  

## Named arguments <!-- wax, decision P37 -->  

A call may name its arguments, in any order:  

```wasp
f(a, b) := a - b
f(b=1, a=10)
```

A missing argument stays an error: a local variable of the same name is not taken implicitly (see [[gap-filling]]).  

A parameter typed `phrase` takes its argument unparsed, as text: see [[dsl]].  
