# Wax : Wasm Programming (Language)  

**Wax** is a new unified notation for both data and code.  

«Data is Code and Code is Data»  

Library guides with runnable examples: [[library reference|library-reference]] (all modules: [[standard library|standard-library]]).  

# Examples  

Hello World is just  
`"Hello World"`  

The deep formal reason why this is a valid program is that the last object in a [[block]] is its [[return]] value and the last [[result]] in the root block of the main file is printed.  

Fibonacci in Wax is  

```
fibonacci number := if number<2 then 1 else fibonacci(number - 1) + fibonacci(number - 2)
```

Note how [[number]] simultaneously acts as [[variable]] name, [[type]] name and hint for the return type. This [[invention]] is called [[matching]] by  
type name.  

[Auto typed](type-inference) fibonacci in Wax is  

```
fib := if it<2 : 1 else fib(it-1) + fib it - 2
```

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