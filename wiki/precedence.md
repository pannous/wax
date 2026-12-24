# operator order  

Custom precedence of a custom [[operator]] is a [[first class citizen]] and key [[feature]] of the [Wax](Home) programming  
language. It makes many [[macros]] unnecessary and instead allows building elegant code from [[first principles]].  

<!-- Todo: Per-function precedence does NOT really increase readability or bug safety -->  

# custom operators  
```
infix operator ⊕ := left + right
operator ⊗ has precedence above *
```

A function written with its arguments after a blank takes the whole expression after it, up to `=`, `:=` or `->`  
([[operator]]: functions group externally): `square 3 * 3` is `square(9)`, `x = square 3 * 3` is `x = square(9)`.  
Write `(square 3) * 3` or `square(3) * 3` for the other reading. Where only the shorter reading fits the types, it is  
taken, as for operators in no order ([[operator]]): with `area(s: Shape)`, `area circle * 2` is `area(circle) * 2`, since no `*` takes a shape.  

