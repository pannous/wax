Functions in Wax are [[charged]], like in ruby/[[crystal]]: a function without parameters is called by its name.  
```
time := now
time    # the time of this call
```
In [[blocks]] (function body declarations), the [[evaluation]] is [[delayed]], as seen above.  

Unlike ruby, function pointers are first class citizens in Wax: `&square` refers to the function without calling it,  
as `function square` does.  

Explicit function pointers are only necessary when the name could be mistaken for a call otherwise:  
`map [1 2 3] square == [1 4 9]` works as well, because map takes a function there.  

