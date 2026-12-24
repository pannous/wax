# map = “[[data]]”  

The fundamental data type in [[Wasp]] is a tree of [[node]]s, represented as nested map of maps.  
Just like how in lisp everything is a list, in [[Wax]] everything is a map.  
Or internally: a [[node]] with parent, children and values.  

`peter{address="Home 1"}`  

is internally represented as  

```text
# sketch: a nested node (cut short)
Node{
 name="peter"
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

[[null]] values are omitted  

## map or markup  

A map whose only key is an element name is [[html]] markup: `{body: [{type: "image", src: "cat.jpg"}]}` is  
`<body type="image" src="cat.jpg"></body>`. As data it needs a second key or a quoted key:  

```wax
page = {"body": [{type: "image", src: "cat.jpg"}]}
page.body                                   // [{type: "image", src: "cat.jpg"}]
page = {title: "Cats", body: [{type: "image", src: "cat.jpg"}]}
page.body                                   // [{type: "image", src: "cat.jpg"}]
```

## map prototype  

map is a [[prototype]] Similar to interface or trait, which defines the methods any map must fulfill.  

The default implementation of the prototype can thus be switched without any program noticing  

The following should construct an empty map of the default type:  
```
a:map = {}
a = {}
```
An untyped `{}` is a `map<any, any>`: it takes keys and values of any type, `a[3] = 4; a["b"] = "c"`. Write  
`a: map<text, int> = {}` for one kind of key and value. `xs: list = []` is a list its uses settle.  
Beside a map, as an if's other arm or after `??`, it is of that map's type: `m.get(k) ?? {}` of a  
`map<text, map<text, text>>` is a `map<text, text>`.  

## map functor  

The map [[functor]] of other programing languages is not necessary because it is a first class citizen:  

All functions are automatically [[broadcasting]] on [[list]]s and [[pair]] values:  

```text
# backticks are text with ${…} interpolation, not shell commands: run() runs one
square number=number*number
square [1 2 3] == [1 4 9]

square [a:1 b:2 c:3] == [a:1 b:4 c:9]

delete file := run `rm $file.name`
delete all files in ls /   # 🧐
```

Even though the map functor is part of Wax, in 99% situations it should be superfluous via [[all]]/[[iteration]] as seen above.  

similarly, applying a map is one of the most fundamental operations.  
The rust `match element map` functor will be supported but may still be too verbose if used very often.  
There is possibly [[ambiguity]] with adopting math notation though `f={a:1 b:2}   f(a) == 1`. This MAY be resolved by reading f(a=2) and f(a) very differently, because in the current scheme `f(a=2) == {a:2 b:3}` or worse f(a=2)==3, because the last expression of the block is returned [[todo]].  

# tree  

A tree in wasp is just a nested [[map]]. The [[node]]s may be [[key]]s or [[data]].  

# lisps  

It's obvious that one of the biggest shortcommings of classical lisps is that there is no standard first class citizen  
integration of maps.  

However Clojure maps, Fennel tables and Janet structs/tables at least partially address this issue:  

https://clojure.org/guides/learn/hashed_colls#_maps  

https://fennel-lang.org/tutorial#tables  

https://janet-lang.org/docs/data_structures/structs.html  



## Maps in wax  

A single entry in braces `{a:1}` is a pair <!-- not yet: `{a:1} == (a:1)` is true --> that becomes a one-entry map wherever a map is  
needed: `m = {a:1}; m.count` is 1.  

A key named like no map word is the map's field: `f(m) := m.name; f({name: 9})` is 9, and in  
`for p in [{first: 2}] { print p.first }` it prints 2.  

The setter reads as a sentence: `set "a" of: m to: 1` is `m["a"] = 1`.  

A map is written with braces; its text is "{a: 1, b: 2}" in `text`, `print` and interpolation:  

```wasp
m = {a:1, b:{c:2, d:3}}
print m
```

A map variable built by its own entries (`m = {}`, then `m[k] = v` with name keys) is a hash table: setting and  
finding an entry take constant time, so millions of keys are fine. Used as a whole value it is the same map:  

```wasp
m = {}
for i in 0..1000 { m["k\(i)"] = i }
m["k999"] + count(m)
```
