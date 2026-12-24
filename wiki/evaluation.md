**Evaluation** turns code into values. A program is code and is evaluated; a data file is [[data]] and is not. When  
each part of a program is evaluated (values now, charged code at every use, uncharged [[block]]s only by a call, `x()`), and  
the vocabulary, are specified in [[charged]].  

* Call arguments are evaluated before the call, except for parameters declared `block`.  
* `( … )` groups are evaluated on the spot; `{ … }` is data or a [[block]] by default; `[ … ]` lists evaluate their  
  elements.  
* `x()` runs a block once ([[full-evaluation]] runs it fully). `x!` runs nothing:  
  it unwraps an [[optional]].  
* The compiler computes [[pure]] parts as early as it can (constant folding, hoisting, memoization; compiler-only, no user memoization syntax); this never changes  
  what a program observes ([[charged]] section 3). Effects such as State and Eval block that path ([[effect]]).  
<!-- hidden: The [[shell]] can keep assignments symbolic and show the evaluation step by step. -->  

Related keywords: [[result]] (the last value), [[it]] (the implicit argument).  

### calling a function value  
A [[closure]] is called by a glued `(`: `(x => x * 2)(7)` is 14.  

`eval` runs its text as a separate program; values go in explicitly, `eval("x*2", with: {x: 5})` is 10, while a bare  
`eval("x*2")` refuses x as unknown: it never sees the caller's scope.  
