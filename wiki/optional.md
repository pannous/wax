optional [[types]] and [[schemes]]  

To avoid null errors Wax offers the swift way  
<!-- parked: the date type -->  
```text
# one field per line, written different ways
class car{
 name: text    // required: a missing field is an error
 name: text!   // required, said explicitly
 year: date?   // optional
}
```

Semantically optional types (should) always belong to variables or parameters: It makes sense that someone is maybe a person, but less so to say that someone is a "maybe-person".  

Fields can be made required in function declarations via `with` [[keyword]] or nested [[schemas]]:  

<!-- sketches of schemes in function heads:  
The [[scheme]] of the type can be adhoc and deep within function declarations:  
```arrival time of package{destination{address{zip or street}}} = calculate distance to zip …```
To avoid redundancy, the type scheme leafs act as local symbols, so in the above example 'zip' is available to the block.

The [[untyped]] variant would just be
```arrival time of package is calculate distance to its zip```
Relying on deep [[accessor]] [[indexing]]  

make optionally as `unknown` default but enable way to specify the requirement of fields:  
```text
# sketch
to get movie time of user with name and zip:...
to place order for user with last name and address:...
```
Julia style  
```text
# sketch
movie-time (user:{name, address: zip} ) = ...
```

Nested optionality thanks to Rick Hickey from closure  

These required attributes can also be inferred from the compiler:  
```movie-time(user)=print its name + its zip
peter{last-name=fox zip=1234}
movie-time(peter) // compiler warning/error: movie time requires peter to have a name
// extra: did you mean lastname?
```
-->  

Related: Nullable Types and Typed [[Null]].  

[[Error]]s and exceptions in Wax are tightly linked with the concept of optionality in variables:  

The function `parse string as int?` either returns an int or a type "missing int" / typed error `!int`.  
All missing / error types/value have an associated (?todo) type format error or number to large etc  

The result can be handled positively:  
` if result { print "we have a number ${result}" }`  
` if no result { print "parse did not return a number" }`  
` if result failed { print "we have an error ${result}" }`  or  
` if result failed { print "we have an error ${result.error}" }`  

After a check, wax knows the value is there: in the body of `if n != ø { … }` and of `while n != ø { … }` you use `n`  
directly. That lasts until `n` gets a new value: `while n != ø { print n.value; n = n.next }`  
` on error { print "we have an error ${error}" }`  

Just like in swift [[optional]]s can be unwrapped with tailing `!` which throws if the variables value is missing or erroneous. A [[block]] is not run by `!` but by a call, `x()` ([[charged]]).  

Note that `no result` is [[true]] both for missing and erroneous objects, which might be sufficient for most control flow, otherwise one can distinguish  with `result == 0` == `result null` `result missing` `result empty` and  `result failed`  

## A value unless missing  

`a or b` is `a` when it holds a value, else `b`, and `b` runs only then:  

```wax
name = given or "anonymous"
file = opened(path) or return ø
n = parsed(t) or raise "not a number: ${t}"
```

Only a missing value takes the right side: `0`, `""` and `[]` are values. On `bool`s, `or` is the logical or. On a  
`bool?` both readings fit, so it is refused, naming them: `flag ?? no` or `(flag ?? no) or other`. `??` is another  
word for it, which `wax format` writes as `or` wherever `or` reads only one way; `default` also replaces an  
error ([[keyword]]).  

`person.address.city or "unknown"` is `"unknown"` when the person has no address, or the address no city.  

See [[monad]] for abstract extension and [[pipe]] for simple syntax.  

## Optional results  

A function that can answer ø declares it with `?`. A plain result type that can answer ø gets a warning, and its  
result is read as optional:  

```wax
def half(x: int) as int { if x < 0 { return ø }; x / 2 }
// warning: half can answer ø; declare `: int?`   (the fix adds the ?)
half -1    // ø
```

A body can answer ø through a bare `return`, a last value that is ø, an `if` without `else`, a loop, a branch of a  
choice that can, or a call of a function that can.  

