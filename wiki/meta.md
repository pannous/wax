The unified wax [[code]] / [[data]] model can represent a wide variety of data layouts.  
Different [[kind]]s of [[node]]s are reflected via different [[type]]s.  

However since attributes, methods and fields are unified, and [[comment]]s are not part of the analysis step, extra  
information such as [[annotation]]s can at times be stored in the `meta` field of a node. This is usually only needed if  
very specific data layout considerations are required, e.g. if an xml file is to be represented not just semantically  
but verbatim.  

The meta field should give the [[node]] graph the power to naturally represent almost all kind of data, including cyclic  
labeled graphs via [[reference]]s.  

Since the meta field is a [[node]] itself, it can store arbitrary data including [[map]]s.  

<!-- Tools using the meta field should assume/enforce it to be a map and add itself (and a potentially existing meta node)  
as [[key]]:  

```cpp
if(not node.meta) node.meta=*new Node();
(*node.meta)["my_annotation"]=my_annotation;
``` -->

An example would be a node of kind [[list]], where all children represent elements in the list, but extra information  
other than the [[type]] may be stored, such as whether the list is already ordered or whether all elements adhere to a  
specific [[class]] and if this generic template type is enforced and validated.  

# Meta keys on objects  

Any object can carry meta information next to its fields. A meta key starts with `@`:  

```wax
class point{x:int y:int}
p = @source("gps") point{x:1 y:2}    // annotation in front
p = point{x:1 y:2 @source:"gps"}     // the same, written inside the literal
p.@source                        // read: "gps"
p.@source = "manual"             // write
p@source                         // glued read, in code only
p["@source"]                     // read by name
```

A meta key is never a field: `#p` does not count it, `==` ignores it, and the strict construction of a declared  
[[class]] does not validate it. <!-- planned: meta keys on data tagged with an undeclared name (card meta-tagged-data) --> It survives compilation, so `p.@source` works at runtime.  

In data, `@` inside a word is just text: `mail: info@pannous.com` stays the word `info@pannous.com`.  

Fallback: `p.source` first looks for the field `source`, then for the meta key `@source`. When both exist the field  
wins and the compiler hints `p.@source`; when neither exists it is the error `no field source`.  

# Comments as meta  

A comment belongs to the statement after it. Under `use comments` a commented binding carries its comment:  

```wax
use comments
// the answer
x = 42
x.@comment      // "the answer"
x.meta          // {comment: "the answer"}
```

It is read at compile time; the value itself carries nothing at run time. Without `use comments`, reading it is an  
error naming the pragma. <!-- not yet: comments on fields and on function definitions -->  

<!-- # todo  

How to handle tools trying to use the same meta/annotation key? -->  
