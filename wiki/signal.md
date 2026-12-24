Signals can be sent from any branch of any [[thread]] at any time using `emit` (or `send` without `to`); `raise` and  
`throw` are for errors only<!-- P163 -->. `fire`, `trigger` and `signal` work as `emit`, with a note.  
They can be received in multiple locations using the `on` keyword.  
[[Error]]s are not signals: a raised error reaches only a `try` higher up in the call stack, never an `on` handler.  

```text
fun check the surroundings {
  if man nearby: 
    emit stop the machine!
}

fun main {
 go check the surroundings // asynchronous
 on stop the machine{
  cancel everything
  panic
  exit
}
}
```

Because errors have their own value mechanism, using signals for control flow is encouraged.  

By default a signals type is its name which need not be quoted. `emit stop the machine` => `on stop the machine`.  
A listener for a name nothing emits gets a note: `on clik { … }` says "nothing emits clik; did you mean click?".  
An emit nobody handles does nothing; a `raise` is an error, which `try` catches, never an `on` handler.  
As everything in Wax, Signals can be structured data as well, and metadata can be added effortlessly:  

`emit stop the machine{ time:now reason:"human in danger!"}`  

Signals can also be broadcast outside the application and runtime context, via the `broadcast` function and via well configured repeaters.  
Signals can also be received from outside the application and runtime context, via well configured channel listeners. This functionality is part of the standard library and not of the language abi (except for standardized serialization) and seemingless integration with the above `on` keyword, as well as `when` `before` `after` `during` `once` and `whenever`. (todo)  

These Signal capturing keywords (`after`...) can also be used on variables to create (aspect oriented) implicit listeners:  
```
x = 10
once x==5 {print "countdown halfway done"}
while x-->0 : print x
```

Other than conditionals, listeners can react on access: set, get and change  
<!-- a while without a body 👍 (card while-without) -->  
```text
x = 10
on set x {print "x changed to " + it}
while x-->0
```

Inside a listener `it` is the event, the new value in a change listener; `value` and `event` say the same, with a note  
naming `it`.  

These Signal capturing keywords can also be used on function names to create (aspect oriented) implicit listeners:  
```
def test: print "test"
after tested: print "ok"
test()
```

Todo:  shall event listeners be registrable post-hoc? that is should they semantically be pre inserted before the code by the compiler?  
The rational behind this is that events might be over before the listeners are properly registered  

## Variable listeners (wax)  

`once cond {…}` runs its block the first time the condition holds after a write of a variable it reads;  
`whenever cond {…}` each time the condition becomes true (an edge<!-- P156 -->, like an interrupt line; a write while it  
already holds does not run it again). The checks follow each later write, loops included.  

What to write for the other behaviours (each checked with `wax eval`):  

| you want | write | with `x = 0; x = 6; x = 7; x = 7; x = 3; x = 8` |  
|---|---|---|  
| each time the condition becomes true | `whenever x > 5 {…}` | runs 2 times (6, 8) |  
| at every change while it holds | `on change x { if x > 5 {…} }` | 3 times (6, 7, 8) |  
| at every write while it holds | `on set x { if x > 5 {…} }` | 4 times (6, 7, 7, 8) |  
| repeatedly, as long as it holds | `on every 1 second { if x > 5 {…} }` (a timer), or a loop `while x > 5 {…}` | |  

```wasp
x = 0
n = 0
whenever x > 5 { n += 1 }
x = 6
x = 7
x = 3
x = 8
n
```



```wasp
x = 1
once x == 5 { print "halfway" }
for i in 1..10 { x = i }
x
```

### Listeners on `:=` values  

A listener on a `:=` value ([[charged]]) watches the variables its definition reads.  
`on change x {…}` runs after a write that changed the value of `x` (a variable or a `:=` value); `it` is the new value.  

```wasp
price = 3
count = 2
total := price * count
whenever total > 10 { print "big order: " + total }
on change total { print "total is now " + it }
count = 5
```

### Listeners on fields  

A listener on a field of a parameter listens to that field of the object it is given (samples/signals/signal_fields.wax).  
A variable put into a field is copied, so a later write of the variable leaves the field as it is:  

```wax
watch(p) := on change p.age { print "age now " + it }
birthday = 30
person = {name: "Alice", age: birthday}
watch person
birthday = 31        // person.age stays 30
person.age = 32      // age now 32
```

## Signals from outside: time and the end of the run  

```wax
on every day at 9:00 { print "good morning" }   // each day at 9 local time
at 21:30 { print "once" }                      // once, at the next 21:30
on frame { … }                                 // each frame while the paint window shows
on exit { print "bye" }                        // once, as the run ends
```

A handler never runs in the middle of main: `n = 1; on every day at 9:00 { n = 2 }; n` is 1.  
`exit(code)` ends the run with that code, a bare `exit` is `exit(0)`; the run's value is then ø. `on exit {…}` runs  
once as the run ends, after main and its timers, never after a failure; ctrl-c ends the run the same way, running the  
`on exit` handlers first.  

A parameter typed `phrase` takes its argument unparsed, as text: see [[dsl]].  
