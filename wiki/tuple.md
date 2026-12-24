A tuple is a [[list]] with fixed length and fixed size.  
A named tuple is a map with fixed keys, length and size.  

Round lists join as lists do, `(1 2 3) + (4 5 6)` is `[1 2 3 4 5 6]`; `.+` adds item by item.  

Unlike in some other languages, tuples in Wax can be both mutable and immutable (constant final).  

x=( 1 2 3 )  
x[0]=0  
(0 2 3)  

<!-- # record-tuple proposal for JS  

https://github.com/tc39/proposal-record-tuple  
Record, a deeply immutable Object-like structure #{ x: 1, y: 2 } Tuple, a deeply immutable Array-like structure  
#[1, 2, 3, 4] -->  
