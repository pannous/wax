# Arrays and Vectors  
Arrays are [[list]]s of fixed type, `list<T>`, and of fixed length too, `n * T`.  

```
xs: 10 * int   // ten zeros
```

Note that in Wax, a [[char]] is a text of one unicode character; its number is its [[codepoint]]  

<!-- internal: Wax arrays are allocated in wasm linear memory, thus on 'heap' so to speak. -->  

`n * T` is the type of lists of exactly n items of type T, a [[dependent]] type: its length is part of the type. A  
name declared with it starts as n defaults of T, so `xs: 3 * int` is three zeros. It reads and writes like any other  
list: `xs: 3 * int; xs#1 = 4; xs` is `[4, 0, 0]`, and `for x in xs`, `#xs` and passing it to a function work.  

<!-- Todo: python style array or hash initialization: a=[] b={} (works, see [[list]]) -->  

`3⋅int` is the same type as `3 * int`, and `40⋅byte` is forty bytes, as C takes a struct of 40 bytes (see [[number]], [[c]]).  

`vector<person>` gets the fix-it `persons`: a list of a type is written as its plural.  

# Tuples  
A tuple is a [[list]] with fixed length and fixed size.  
A named tuple is a map with fixed keys, length and size.  
