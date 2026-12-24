# Examples  

Hello World in Wax is  
`"Hello World"`  

The deep formal reason why this is a valid program is that the last object in a [[block]] is its [[return]] value and the last [[result]] in the root block of the main file is printed.  

## data  
«Data is Code and Code is Data»  
Everything in Wax is a [[node]], when it has children it is a [[list]], when the children are of type [[key]] it's a [[map]].  

## lists  
`[ 1 2 3 ] == ( 1 2 3 ) == { 1 2 3 } == 1 2 3`  

`[ 1 2 3 ] + ( 4 5 ) == [1, 2, 3, 4, 5]`  

## types  
data can be [[type]]d as classes or [[wit]] [[schema]].  
<!-- hidden: WIT flags as a declaration form:  
flags virtues={fast, safe, cheap}  
virtues Warp_goal = fast+safe  
Warp_goal.safe   # 1: a flags value is a record of bools (wit `flags`), {fast:1 safe:1 cheap:0}  
-->  

## data selectors  
`{a:1 b:2}.b == 2`  

tree data as first class citizen  
`{a:1 b:2 c:{d:3 e:4}}.c.d == 3`  

### item selection  

lists have a 0 based []index and 1 based #number selector:  
```
x='abcde';x[0] == 'a'
x='abcde';x#4 == 'd'
```

## broadcasting  
Functions operating on single elements are automatically applicable to lists  
```wax
square(x) := x*x
square [1 2 3] == [1 4 9]
```
Behavior can be refined via [[overloading]]  

## folding (left associative)  
```wax
use haskell
total := fold +; total [1 2 3]   // 6
```

After `use haskell`, `total := fold +` is a function that adds up a list.  
## similarity operator  
`1/3 ≈ 0.33333`  

## modules  
use math  
sin π/2 == 1  

Fibonacci in Wax is  

```
fibonacci(n) := if n<2 then 1 else fibonacci(n - 1) + fibonacci(n - 2)
```

for more complete list of examples see [[syntax]]  
<!-- older test collections:  
https://github.com/pannous/wasp/tree/master/samples  
https://github.com/pannous/wasp/blob/master/source/tests.cpp  
https://github.com/pannous/wasp/blob/master/source/test_wasm.cpp  
https://github.com/pannous/wasp/blob/master/source/test_Warp.cpp  
https://github.com/pannous/english-script-samples/tree/master  
https://github.com/pannous/Warp/tree/master/tests (old python tests)  
-->  
## Whole programs  

The repository's `samples/` folder holds runnable programs; `wax samples/<name>.wax` runs one. A few that show  
what a page of wax does:  

- `crontab.wax`: reads the cron table (`exec sh "crontab -l"`) and shows it as a page, schedules in words  
  ("every 10 minutes", "daily at 06:35", "at startup") and the log file in a column of its own. `wax app  
  samples/system/crontab.wax` opens it in a window.  
- `visualizer.wax`, `gpu_visualizer.wax`: a tune plays while its spectrum is drawn, as bars or by a GPU shader  
  ([[sound]]).  
- `matching.wax`: the forms of [[pattern matching|pattern-matching]] in one program.  
- `form_submit.wax`, `component_totals.wax`: [[html]] pages with forms and components.  
- `y_combinator.wax`: factorial and Fibonacci through the Z combinator.  
