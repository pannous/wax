# final  

As with [[mutability]], there are two kinds of constance:  

* constant variables point to the same objects during their lifetime.  
* constant objects don't change (their inner value) during their lifetime.  

To simplify the situation, Wax offers the `final` keyword which means both:  

```text
# each marked line is refused
final x = Node()
x = 7 // error can't change variable x
x.y=z // error can't change Node x
```

<!--  
⚠️ in dart `const` means 'value constant' whereas `final` means 'reference constant'!  
final xs=[1,2,3]; xs[0]=0; // OK in dart!  
const xs=[1,2,3]; xs[0]=0; // Error in dart!  
var xs = const [1,2,3]; // same !  
Concepts overlap in `final a=7; a=8; const b=7; b=8; // both error` -->  