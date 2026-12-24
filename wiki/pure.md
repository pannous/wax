**Pure** [[function]]s are **side effects free** and **do not use external information**.  

The opposite of **pure** [[function]]s are [[input]] [[output]] [[io]] and [[random]] functions.  

Operators are usually [[pure]] meaning that they are side effects free and do not use global information.  

Purity is **inferred**, never declared (empty [[effect]] set = Pure; State, Eval, IO, … are not pure — see [[effect]], [[charged]] §3).  

A function that returns nothing is never pure, even when it has none of these effects: a pure function without a result  
would do nothing, so it is called for what it does. Its calls are never folded, memoized or dropped, and a proof refuses it.  

`effects of square` works ([[effect]]).  

Pure functions have the benefit that they can be [[inline]]d implicitly or explicitly on demand.  
Pure functions allow for a better code analysis, optimization and correctness proving.  
Pure functions simplify or enable type inference.  
Pure functions are generally a sign of [[good]] [[coding style]].  

:warning: **construction** and data creation is considered pure, because these are internal operations with the only side effect being that some memory is used. Exception: user defined constructors which are explicitly not pure.  


[[Operators]] are usually [[pure]]  