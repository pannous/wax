Primitives are unboxed data types such as int32 and float32.  
A written number takes the type it is given: `x: float32 = 1.5`, `x: i32 = 3`.  

In most cases developers need not and should care about system primitives and let wax handle the correct  
handling and marshalling of types.  

So use `number` instead of `int` or `int32` except for very rare cases when you want maximum control over non [[wit]]  
typed [[abi]] calls.  

<!-- While primitives can appear as a [[node]] type, when reading or writing a primitives, the [[abi]] omits the node header  
and directly handles the primitives on stack or in memory. -->  

[[structs]] are data schemes specifying the layout of potentially nested [[tuple]]s of primitives.  

## `@primitive`: code without GC  

Code marked `@primitive` is compiled to plain wasm with only these primitives, no GC objects and no runtime, so it  
runs where GC wasm cannot: wasm2c and a C compiler make it a native program.  

```wax
@primitive
fib(n: i64) as i64 := if n < 2 then n else fib(n - 1) + fib(n - 2)
fib 30
```

A file whose first line is `@primitive` is built so whole. A single function can be marked inside an ordinary  
program, and is called like any other: its arguments are converted at the boundary, as for a C function.  

```wax
@primitive sq(x: i32) as i32 := x * x
sq(7) + 1   # 50
```

The types are those of [[c]] functions: `i8 u8 i16 u16 i32 u32 i64 u64 f32 f64`, `int` (64 bits, as everywhere in wax), `long`, `bool`,  
`char` and `pointer`. Widening is implicit, narrowing is written: `x as u8`. A [[struct]] in a primitive file is a  
fixed C layout in memory. Anything else (texts, lists, calls of ordinary functions) is refused at its line.  

A primitive file becomes a native program with `wax build native app.wax` (wasm2c and a C compiler on the PATH):  

```wax
@primitive
for i in 1..arg_count() { print arg(i) }
```

Its words: `print`, `write`, `text_of(n)`, `arg_count()`, `arg(i)`, `read_file(path)`, `write_file(path, content)`,  
`exit(code)`; texts are a (address, length) pair in memory.  
