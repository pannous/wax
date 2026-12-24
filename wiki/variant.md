<!-- [[enum]]s aka [[variant]]s are aliases which are only needed for interop, otherwise all node_pointer are prone  
to [[matching]] -->  


## A case as a type  

A case with fields is a type of its own, narrower than its enum: a parameter of that type takes only that case and  
reads its fields by name.  

```wax
enum Shape { Dot(size: int), Line(parts: list<Shape>) }
first_size(d: Dot) := d.size
first_size(Dot(3))    // 3
```

A value of the enum given where the case is wanted is checked when the call runs: one holding another case raises.  
