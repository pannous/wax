Wax has two ways for something to go wrong: an error *value* that a function hands back, and a *raised* error that  
stops the program unless a `try` catches it. Both carry the same Error value, so the same `failed` test works on both.  

## Errors are values  

`error "text"` makes an Error value. A function returns it like any other value; the caller holds it in a variable  
of optional type and asks `failed`: no try, no catch. Any other variable holds no Error: assigning one stops the  
program with it, as a raised error does.  
```wasp
f(x) := if x < 0 then error "neg" else x
r: int? = f -1
if r failed then 1 else 2   # 1
```
`f(3) failed` is false. `r is failed` is the same test.  
An error value nothing uses warns: `if x < 0 { error "neg" }` drops it, `fail "neg"` raises it.  

The Error knows its text:  
```wasp
f(x) := if x < 0 then error "neg" else x
r: int? = f -1
r.message   # "neg"
```

An Error passes through what you do with it. Arithmetic on it gives the same Error back, so a caller further up  
can still test it:  
```wasp
f(x) := if x < 0 then error "neg" else x
g(x) := f(x) + 1
r: int? = g -1
r failed    # yes
```

`or` gives a fallback, `!` insists on the value and stops the program with the error:  
```wasp
f(x) := if x < 0 then error "neg" else x
r: int? = f -1
r or 0      # 0
```
An Error that is still the result at the end of the program is printed, and wax exits with status 1.  

## Raised errors  

Some errors are not handed back, they are *raised*: `raise "text"` (or `throw`), `1/0`, an index out of range,  
`assert x > 0 else "text"`. A raised error stops the program at once, also inside an assignment:  
```wasp
print "a"
r = 10 ÷ 0      # stops here: divide by zero
print "b"     # never runs
```

It prints its message, then the file, line and column of the statement that failed, and that line of code, as a compile  
error does. The statement is the one that failed, also inside a function called elsewhere:  
```text
f(x) := 10 ÷ x; f(0)
» divide by zero
» sample.wax line 1:9: f(x) := 10 ÷ x; f(0)
```
A compiled module run without its source prints the message alone.  

### `try`: back to a value  

A bare `try` catches a raised error and keeps it as its value, so `failed` tests it as above:  
```wasp
r = try 10 ÷ 0
if r failed then r.message else 2   # "divide by zero"
```
`try` catches the error however deep inside the call it was raised.  

`try X else Y` gives Y instead; Y is a value or an action:  
```wasp
try 1/0 else 0   # 0
```

`try { … } catch { … }` is the same with blocks, and `catch e` names the raised value: `raise` carries any value, and  
`e.message` reads it as text:  
```wasp
try { raise "boom" } catch e { e }   # "boom"
try { raise 42 } catch e { e + 1 }   # 43
try { raise "boom" } catch e { e.message }   # "boom"
```
Python's `try: … except: …` works too.  

A catch may name the type it catches: `catch (e: text)` takes only a raised text, and any other raised value goes on  
to the next `try` around it, as Python's `except ValueError:` does:  
```wasp
try { raise 5 } catch (e: int) { e + 1 }                                # 6
try { try { raise 5 } catch (e: text) { "text" } } catch e { "outer" }   # "outer"
```

`X default Y` is the one-line fallback: Y when X raises or is ø, else X, a falsy X kept. `otherwise`, `failing`,  
`except` and `rescue` spell it too, and so does `try X except Y`. On an optional or failable X, `X or Y` replaces only  
a missing or failed X: a raise in X stays a raise. `??` is another spelling of it, as in C#, JavaScript and Swift. On  
any other X, `X or Y` replaces a falsy X.  
```wasp
m = {}
m["a"] default 0   # 0
m["a"] or 0        # error: no field a
x = ø; x or 5      # 5
0 default 10       # 0
0 or 10            # 10
```

`finally` runs whatever happens; the value of `try`, or its Error, stays the result:  
```wasp
n = 0
r = try 10/2 finally n = 7
r + n   # 12
```

## Unknown names  

A name nothing defines is an error. If a known name is only a letter or two away, the error ends with it:  
`pritn("x")` … did you mean print?  

## Errors are not signals  

`emit`, `on` and the other [[signal]] words are a separate mechanism: `emit alarm` runs the `on alarm` handlers and  
the program goes on. `raise` and `throw` are always errors: an `on` handler never receives them, only `try` does.  

## Rust crates and components  

A function of a [[cargo]] crate or a WebAssembly component that returns a Rust `Err` (a WIT `result` error) raises it  
in wax, with the crate's message:  
```text
use cargo semver
semver.Version.parse("x")
» Error("… unexpected character 'x' while parsing major version number")
```
`try` catches it like any other error: `try semver.Version.parse("x") else 0` is 0.  

## Failing functions  

<!-- not yet --> `effects of f` shows when f can fail: the effect `Fail` ([[effect]]). `try` removes it:  
```wax
f(x) := 10/x
g(x) := try f(x) else 0
effects of f   # Fail
effects of g   # Allocation
```
The type of a function that can fail is `T or error`, a union like `int or text`; wax never shows a `Result` type.  
`T?` is a T, ø or an Error:  
```wax
def check(x) as int or error := if x < 0 then error("negative") else x
r: int or error = check -1
r failed       # yes
int? n = ø
```

## Data holds no error  

Results, variables and arguments carry an Error; a list does not. An Error written into a list stops the program  
with its own message:  
```wax
e = try 10 ÷ 0
[e 2]   # divide by zero: a list item holds no error; handle it with try … else, or declare `or error`
[(try e else 0) 2]   # [0 2]
```

<!--  
## Not yet (card error-gaps)  

- Only the bytes at a [[wit]] export would be a WIT `result` for the other side; not done yet: inferring  
  `or error`, and the WIT export.  
- An Error written by `xs#1 = e`, into a field, a map or a tuple is still kept (cards writing-error, tuple-literal).  
- Where a caller can take it, an error could travel back as the Error value instead of being raised.  
- `catch` blocks inside a function, catching for the whole function (card catch-blocks):  
```text
fun do_dirty_stuff(){
 eat ()
 drink ()
 catch (no food){}
 catch (drunkenness){}
}
```

Decided, not built yet (card error-gaps): `int?` means an int, nothing (ø) or an Error, `int or error` stays the  
precise form. An Error never lands in data: writing one into a field or a list element raises ("a field holds no error:  
handle it or declare `or error`"). `x is ø` asks for missing only, `x failed` for failed only, `if no x` and `x or 0`  
cover both. `parse string as int?` would return an int or an Error, `int? i = try parse(s)` would need no catch, and `parse string as int may fail` would mean the same as  
`int?`. A function without `?` that calls a failing one would itself be marked as failing (the `Fail` effect above),  
so errors never color functions by hand. `no result` would be true for both missing and failed values  
([[optional]]).  
-->  
