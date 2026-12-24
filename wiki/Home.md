# Wax : WebAssembly Axioms  

**Wax** is a new formal notation for both data and code.  

«Data is Code and Code is Data»  

```wax
axiom contact.age > 0
contact{ name: James  age: 33 }
law contact.age + 1 = 34  
```

«Types are proofs»  

[[axiom]]s and [[law]]s are enforced and verified, theorems are proven or trusted by [certificate](https://github.com/pannous/wax/wiki/certificate).  


# Examples  

Hello World is just  
`"Hello World"`  

The deep formal reason why this is a valid program is that the last object in a [[block]] is its [[return]] value and the last [[result]] in the root block of the main file is printed.  

Fibonacci in Wax is  

```
fibonacci number := if number<2 then 1 else fibonacci(number - 1) + fibonacci(number - 2)
law fibonacci number > fibonacci number - 1 by induction
```

Note how [[number]] simultaneously acts as [[variable]] name, [[type]] name and hint for the return type. This [invention](inventions) is called [[matching]] by  
type name.  

[Auto typed](type-inference) fibonacci in Wax is  

```
fib := if it<2 : 1 else fib(it-1) + fib it - 2
```

The [[effect]]s are discerned by the builtin compiler and proofer, as with types making them explicit is optional.  

A typical [[class]] [[record]] with [[optional]] fields can be expressed like this  

```
class Contact {
 name: text
 email: Email?
 phone: text?
 address: Address
}
```

For further reading scroll up and search or expand the **pages** section on the right  