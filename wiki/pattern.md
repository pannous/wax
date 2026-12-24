A pattern names a shape: any value of that shape fits it, with no class and no inheritance. Patterns serve `is`,  
`match` arms and parameter types ([[pattern-matching]]); the compiler itself describes code with them.  

# holes  
In a pattern's body, the parts it names are holes, written as in [[rule]]s; any other word stands for itself:  

```
pattern Point = [$x: int, $y: int]                            // a value
pattern If = (If $condition: Node $then: Node $else: Node)   // the word If itself, then three holes
pattern Call = (Call $called: Symbol $arguments...: Node)     // a symbol, then the remaining parts
pattern Pair = Key($key, Op.Colon, $value)                    // a case of Node with its parts named
```

* `$name` is a hole, `$name: Type` a typed hole (the type a case of Node such as `Symbol`; `Node` itself takes any part), `$name...` takes the rest of the parts, typed `$name...: Node`. A rest hole comes last.  
* A bare word is a literal symbol; a word with brackets, `Call($f, $a)`, is a nested pattern.  
* A key whose value is literally a type name is written as its case: `Key($k, Op.Colon, Symbol)`.  

The holes are the pattern's fields, in order:  

```
If(c, a, b)                        // builds (If c a b)
n is If                            // tests the shape
match n { If(c, _, e) => e }       // takes it apart by place
then_of(n: If) := n.then           // reads a hole by name
```

Facts later stages learn about a node (the overload a call resolved to, inferred types, a tail call, `@gpu`) go into its [[meta]] data, never into extra holes.  

<!-- the design of patterns over Node, against classes: wax's notes/patterns.md -->  
