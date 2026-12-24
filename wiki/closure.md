A **closure** is a function value (a lambda) together with the variables it reads (vocabulary: [[charged]]). It reads  
them at call time, Python's late binding; a variable that changes after the closure was made must be declared  
`global` in it, and a loop variable is captured per iteration ([[charged]] section 3). Unlike a [[block]],  
a closure has parameters:  
```
(x, y) => x + y
```

Closures are anonymous functions, and [[function]]s are named closures.  

Lambdas are written `x => x*x`, `(x, y) => x + y`, or as a block with the implicit parameter `it`:  
`map [1 2 3] {it*it}`; a named function works too: `map [1 2 3] square`. `=>` is the one lambda arrow; `->` writes  
function types, `(int) -> int`.  

`map [1 2 3] {it*it}` passes a block; `map [1 2 3] it*it` would evaluate `it*it` on the spot ([[charged]]).  

<!-- design notes:  
[[Rust]] and [[ruby]] style:  
```rust
let sum = [1, 4, 2, 3].iter().cloned()
    .filter(|x| x % 2 == 0)
    .fold(0, |sum, i| sum + i);
```

has it's own charm because it is easier to type than => and |x| is reminiscent of (x) as parameter.  

Difference between assigned lambdas and functions?  
`f=(x)=>x*x` lambdas are only visible in the current context  
`f(x)=x*x` functions are visible in the current class, file or everywhere  
But for inner functions ( function declarations within other functions) these concepts could be unified (?)  

# closures in wasm with GC:  

https://github.com/WebAssembly/gc/blob/main/proposals/gc/Overview.md  
```(type $code-f64-f64 (func (param $env (ref $clos-f64-f64)) (param $y f64) (result f64)))``` …

-->
