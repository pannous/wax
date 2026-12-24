[Julia](https://github.com/JuliaLang/julia) is by far the most beautiful, powerful and promising new language on the horizon.  

It does many things right like swift, but based on more mathematical and thus sounder fundamentals.  

It even [runs in wasm](https://keno.github.io/julia-wasm/website/repl.htm), 42MB with batteries included, [tree shaking](https://github.com/JuliaLang/julia/issues/33670) in AOT builds on the [radar](https://github.com/JuliaLang/julia/pull/32273).  

However it is struggling with some functional concepts such as currying:  
https://github.com/JuliaLang/julia/pull/24990#issuecomment-605531476  

As noted by the [[zig]] community this is mostly the result of mixing imperative with functional principles. This need not be seen as problematic yet warrants further investigation.  

## Things that could be better in Julia  

### Speeed  

While Julia is _potentially_ much faster than Python, practically it is very lagging, (using Unitful.DefaultSymbols takes 5 sec) ...  

### Nice pythonesque names  
`and` / `or` keywords for the ugly && ||  (standard now in c++, swift)  

### data as first class citizen  
Sadly, Julia does not treat general data as first class citizen, at least not as beautifully as js or wax, where you can just define an object like  
```
address = {street: "blapath 1"}
contact = {name: "James", address: address}
contact.address.street
```
Such data definition an manipulation facilities look rather ugly in Julia with either immutable tuples, or horrible contact=Dict( :name => "James ) , where you can't even access the name with contact.name or contact["name"].  

### Broadcasting without the dot call  
Julia broadcasts only when asked: `sqrt.(xs)`, `length.(xs)`. wax drops the dot call `f.(…)`: a function of numbers broadcasts by itself, `sqrt [4, 9]` is `[2 3]`, `abs xs` maps over xs,  
and `each` applies any other function to every item, `length each xs`. Written `abs.(xs)`, wax answers with that  
did-you-mean. The element-wise operators `.*`, `.+` … stay.  

## Proper/sane inheritance  
`Pair{String,String} isa Pair == false`  WTF  

Types are not Covariant!  
Point{Real} <: Point{Number} NOT!!  

This leads to many GO like re-implementations!  

## Discoverability  
dot syntax https://github.com/JuliaLang/julia/issues/37993  

Use objects to find functions, FFS  
```julia
using Dates
t=DateTime(2013,7,1,12)
Dates.year(t)
```
should be `t.year`  

## Other  
`include("lexer.jl")` => `use lexer`  