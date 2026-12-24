# in  

`x in xs` asks whether the list (or text) holds the value, yes or no:  

```wax
2 in [5 2]           // yes
"ell" in "hello"     // yes
```

Where it stands comes from `index_of`, a position counted from 1: `[5 2].index_of(2)` is 2 (see [[indexing]]).  
`xs.has(x)` is the same test as `x in xs`.  

```wax
name = "James"
print name in cyrillic   // Джамес: the text's letters in that script (lib/i18n.wax)
```
