`for word in text.words` walks the words of a text, `for line in text.lines` its lines; a text itself walks its  
characters.  
```
text="hi you"
for word in text.words { print word }
```

A singular name (`each friend`) walks the list of its plural (`friends`), and `words of text` calls `words` (module text).  
```wax
use text
friends=[james, peter]
print each friend
text="hi you"
print words of text
```

see [[Broadcasting]] and [[Iteration]]  
