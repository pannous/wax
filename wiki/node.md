[[Data]] in Wax is node / [[map]] based.  

The fundamental data type in Wax is a node,  
which may have a value or children, thus acting as list or map!  

Just like how in lisp everything is a list, in Wax everything is a map.  

<!-- Or internally: a [[node]] with internal [[kind]], parent, children and values.  

`Peter{address="Home 1"}`  

is internally represented as  

```text
# sketch: a nested node (cut short)
Node{
 name="Peter"
 children={
   Node{
     name="address "
     value=Node{
         name="Home 1" 
         type=string
     }  
  }
}
```

Internally, all data is constructed from these primitives:  
```
enum Node {
  True
  False
  Empty
  Number(value: number)
  Text(value: text)
  Symbol(name: text)
  Error(node: Node)
  Key(left: Node, op: Op, right: Node)
  List(items: list, bracket: Bracket, separator: Separator)
  Data(value: any)
  Type(name: Node, body: Node)
  Meta(node: Node, data: Node) // General extension mechanism 
}
```

All other internal elusive types are constructed from these base nodes :  
```
pattern Pair = Key(key, Op.Colon, value) 
pattern If = (·if condition then_block else_block) // code with holes via `List`
```

See the difference between [[type]] and [[pattern]]  

Nodes acting as lists and maps simultaneously may feel a bit unfamiliar for developers of other languages but it becomes natural after a while:  
`{a:b c:d} => a(value:b next:c(value:d))`  

The value property can hold many different [[type]]s and will soon be unified with the children property:  

`{a{b c} d:e} => a(children:[b c] next:d(value:e))` =>  
`{a{b c} d:e} => a(value:(b next:c) next:d(value:e))`  
-->  

## Nodes from wax code  

`data …` keeps code as a node instead of running it; wax code reads its parts and builds new ones:  

```wax
p = data (x: 3)
[p.key, p.value, p.op, p.name]   // [x 3 ":" "x"]
c = data f(1, 2)
c.bracket                        // "("
```

`symbol("x")`, `key(left, op, right)` and `bracketed(items, "(")` build nodes; a list keeps its separator  
(`commas = data [a, b]` gives `commas.separator` ","), and `separated(list, ";")` sets another. A built list equals  
the written one: `bracketed([1, 2], "(") == (1, 2)` and `separated([1, 2], ";") == [1; 2]` are true.  
A node that is no group has no bracket: `data x` gives `.bracket` and `.separator` ø, so `n.bracket != ø` tests for a  
group at any depth. No items in round brackets is ø: `bracketed([], "(")` is ø, as `()` parses; `[]` and `{}` keep  
their bracket, an empty list and an empty map.  
A node prints as the code it stands for: `show(data f(1, "a"))` is `f(1, "a")`, and a list of nodes shows each  
that way, so `axioms of` a law lists `[given]`.  
`parse(text)` gives the same nodes; a parsed `{a; b}` is a list of its statements, and a parsed `class P {x: int}`  
is a type declaration node.  
