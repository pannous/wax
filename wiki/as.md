The `as` keyword connects a [[value]] to a [type](type).  

In ordinary expressions it acts as conversion operator ([[conversion]]):  
`π as int == 3`  
Arithmetic before `as` belongs to the value, arithmetic after the type to the result: `1 + 2.5 as int` is `(1 + 2.5) as int`, and `s as int + 1` is `(s as int) + 1`.  

After a call written without parentheses it converts the argument, as `f 2 + 1` adds inside it:  
`f 2.2 as int` is `f(2.2 as int)`; to convert the result write `(f 2.2) as int`.  

In variable and function declarations it types the reference:  
`person as text = "Joe"`  
is semantically equivalent to the familiar syntax  
`person: text = "Joe"`  
<!-- parked: the C-style typed variable `string person` -->  

The return type of a function follows a colon, or the `as` keyword:  
`fib(i): int := if i<2 then 1 else fib(i-1) + fib(i-2)`, `fib(i) as int := …`  

this combines all meanings:  
```
hi() as int := 42
hi() as text := "fourtytwo"
t as text = hi()  # return type polymorphism picks the text variant
t = hi() as int    # return type polymorphism 'acts as conversion'
```

<!-- Interestingly if the last parameter is untyped, the [[as]] keyword also weakly hints at the parameter type.  todo ??-->  