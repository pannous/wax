The [[all]] keyword takes a [[block]] making it a [[functor]] similar to [[map]]:  
`all files{ delete it }`  

If no block is given, then  

The `all` keyword is a destructor, splicing a list into its items.  

It is usually not needed:  

All functions are automatically [[broadcasting]] on lists and pair values:  

In some cases the destructor `all` can differentiate between function signatures:  

`double all [1, 2]` maps (`[2, 4]`); `all xs are even` and `is any xs even` test every or some element.  

`are` is the plural of `is` ([[equality]]): `all X are P` is `for x: X { it is P }`, and `xs that are P` keeps  
the items for which `it is P`. So whatever `is` asks, `are` asks of every item: a type (`are int`), a value  
(`are 3`), a property (`are even`), a comparison (`are > 0`).  
`xs that are even` keeps the items, `all xs are even` says yes or no.  
Over a list or a finite type (an enum, a range) it computes; over an unbounded type, `all positive are > 0`, it is  
a statement to prove ([[law]], [[decidability]]).  
