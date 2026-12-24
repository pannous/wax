The three binding operators differ in *when* the right side is evaluated (vocabulary and specification: [[charged]]):  
```text
# three ways to bind x, one per line
x = y*y     # a value: evaluated now
x := y*y    # charged: evaluated at every use
x := {y*y}  # a block, run by x()
```
With a function on the right the two meet: `f := x => x*2` and `f := sum | sqrt` bind the function, as `=` does,  
but a bare name stays charged: `pwd := cwd` runs `cwd` at every use, while `h = square` names the function itself  
([[charged]]).  
# Precedence  
`:=` and `=` bind lower than a list of spaced values: `a = b c` is `a = (b c)`, and `a := b c` is `a := (b c)`.  
After `to` a definition head needs no parentheses: `to square x := x*x`.  

In a type, `:` declares a field: `class Person { name:String age:i64 }`.  

# Assignment and [[object]] [[creation]]  
```
Foo(bar: 3)   # object creation
foo = {bar: 3} # variable assignment
```
An item's assignment works out its right side first, then reads the list it changes, as Python does: in  
`xs#1 = grown()`, if grown() replaces xs, the new list gets the item.  

## variables vs functions  
Names parted by commas take a list's items:  
```
name, age, source = "Crystal, 123, GitHub".split(", ")
```

# [[=]]  

The [[operator]] `=` acts as [[variable]] [[assignment]] and [[function]] [[declaration]] (`square(x) = x*x`). Inside a  
condition or a law, `=` compares ([[equality]], [[Footguns]]): `if x = 3`, `law k: 2 + 2 = 4`. The keyword `is` is always  
a comparison.  

R's `x <- 3` assigns, with a note; glued `x<-3` is an error naming both readings (`x < -3`).  
