# aspect  

An aspect is code that joins a program at a place without that place mentioning it: a listener on a [[field]], a  
list, a function or the system. wax's aspects are its [[signal]] words, `on`, `before`, `after`, `once` and `whenever`,  
written on whatever can be watched:  

```wax
on change p.age { print "now {it}" }            # a field: get, set, change
on add team.players { it.team = team }          # a list: add, remove
before save(row) { check row }                  # a function: before, after, around
on key Key.escape { quit }                      # the system: keys, frames, timers, files
```

Inside a listener `it` is the event: the new value, the added item, the call's arguments.  
A class that defines `get(of: C, name: text)` or `set(to, of: C, name: text)` is its own aspect: every read or write of  
its fields goes through them ([[property]]).  
A class that defines `#(of: C, name: text)` answers for names it does not have: `x.name` is `x["name"]` where no word  
called name takes x.  
Each family of events is its own small extension; `on` is one word for all of them.  
