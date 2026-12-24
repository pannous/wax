# grouping  

Wax is built on core principles: the wax [[data]] format has several layers of grouping to create high dimensional data or separate nested code [[block]]s:  

# [[list]]s can be formed with the **enclosing symbols** '()' '[]' and the separators:  
* space ' '  
* comma ','  
* newline '\n'  

```text
items=1,2,3
items=1 2 3
items=(1 2 3)
items=[1,2,3]
```
The [[pipe]] operator has special semantics. A block in braces runs its items in order, its value the last:  
`{1;2;3}` is 3.  

This universal grouping principle might seem like superfluous [[ambivalence]] at first, but becomes very handy to form nested higher order [[array]]s, [[map]]s, [matrices](matrix), [[tensor]]s etc:  
`m=(1 2; 3 4)`  

What is the benefit compared to wrapping every list in their own brace (as in [[lisp]])?  

One might say this is subjectively a matter of taste:  
```lisp
    (let
    ((F1 (fibonacci (- N 1)))
     (F2 (fibonacci (- N 2))))
      (+ F1 F2))
```
Objectively it increases readability if each layer in the hierarchy has their own [[sigil]].  
'))))' tells us nothing about which layer is being closed.  