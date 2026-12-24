There are two kinds of mutability:  
* mutable variables can point to different objects during their lifetime.  
* mutable objects can change during their lifetime.  

```
x="hello"
x+=" world" # ok, value was mutable
x="bye" # ok, variable was mutable
```
* immutable variables point to the same object during their lifetime.  
* immutable objects stay completely unchanged during their lifetime.  

## syntax  
<!-- TODO: REWORK THIS SECTION -->  

A `let` (or `final`, `val`) variable is never changed again: assigning, `+=`, `++` and item updates are errors whose fix is `var x`.  

```text
# fails on purpose: the errors it shows
let x="hello"
x="bye"      # error: x is immutable, use var x
x+=" world"  # error
```

A `var` variable is mutable:  

```
var x="hello"
x+=" world"  # ok
x="bye"      # ok
```

Both properties can be combined with the `constant` keyword or with the [[:=]] sigil:  
```text
# fails on purpose: the errors it shows
constant x = "hello"
x := "hello" # ok redundant redeclaration
x+="ok" # error: immutable value
x="hi" # error: constant variable
```

See keyword '[[constant]]' on how to finetune semantics.  

This is near identical to JavaScript's:  
`Uncaught SyntaxError: Identifier 'x' has already been declared`  
`Uncaught TypeError: Assignment to constant variable.`  

The differences being:  
* In Wax it is allowed to re-declare a variable IF the value is identical.  
* In JavaScript it is allowed to modify the values of constant variables  
* In JavaScript it is allowed to re-declare variables without let:  
```text
# Wax beside JavaScript
const x=7
x=7 # ok in Wax, error in JS

const y=[1,2,3]
y.remove(1) # ok in JavaScript, error in Wax
[ 2, 3 ]

let x=1
x=2 # ok in JavaScript
let x=2 # error
```

Immutable lists are equivalent to **tuples** in other languages and are declared `const`:  

```text
const b=(1,2,3)
```

# self mutation  

<!-- todo : create own page for this concept -->  
It is very important to distinguish between returning mutated data and self mutation.  

A self mutating function ends with an **exclamation** point, by convention.  

```
x="hello"
print uppercase x
"HELLO"
print x
"hello"
uppercase! x
print x
"HELLO"
```

## mutating syntax  

The following are identical:  

```text
# sketch: alternative mutating calls
x.uppercase!
uppercase! x
```

Discarding a non-mutating “[[pure]]” function results in a warning or error.  

```
uppercase x  // “Unused pure function value, did you mean to assign it or self mutate via '!'
```

Assigning a mutated function value results in a warning or error.  

```
y = x.uppercase!  // “⚠️ self mutating function, did you mean to call pure function without '!' ?
```
