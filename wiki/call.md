Function calls in Wax are [[Julia]] style: they belong to all arguments ([[function]] Methods).  
<!-- open questions: Function calls in Wax are really a matter of pattern matching. [[Bad]] idea? Should the  
'self'/'this' keyword apply to the first argument? -->  

### Calls without parentheses  

A word takes the values after it, nested words the result of the next; a minus before a call negates it:  

```wax
sin cos 0      // sin(cos(0))
max 3 4        // 4, as max(3, 4)
-sin 0         // -(sin 0)
```

The same call form works as the one statement of a control-flow block:  

```wax
if yes { sum [1 2] } // 3
```

<!-- internals:  
### dynamic calls  

[[Todo]]  
Currently [[Wax]] is a compiled language. The (optional!) runtime does contain an interpreter (lacking in  
implementation) sharing the same parse -> analyze pipeline. All dynamic calls should probably be passed through that  
eval mechanism.  

```text
getstatic java/lang/System/out Ljava/io/PrintStream;
invokevirtual java/io/PrintStream/println(F)V
```
-->  
