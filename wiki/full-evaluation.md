### full evaluation: `interpret`  

A [[block]] runs by a call, `x()`: one level is removed, and blocks nested inside the result stay blocks. `interpret x`  
runs it fully, including every nested block ([[charged]]). `x!` runs nothing: it unwraps an [[optional]].  
`eval(text)` runs the code a text holds, as a program of its own: names go in by `with:`, `x = 5; eval("x*2", with: {x: x})` is 10.  

<!-- hidden, a sketch with bare-word entries:  
<! -- planned: dates and times are evaluated at compile time only today, so `now` inside an object is refused. -- >  
```wax planned
friends = {peter james created: now}
friends.created       // the block now
friends.created()     // the time when the call runs
interpret friends     // every uncharged field evaluated: created is the time when interpret runs
```
To keep the time of construction, bind a value instead of a block: `friends = {peter james created = now}`.  
-->  
