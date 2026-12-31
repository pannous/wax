# What every compile costs before its own code counts  

A file with only a comment costs 1038 M operators, and all of it is the same for every program. `scripts/lib/fuel.c` answers the compiler's clock with the operators run so far, so `--stage-costs` under it counts each stage exactly.  

| step, in order | M operators | reads the program |  
|---|---|---|  
| start | 25 | no |  
| warm state unpacked | 207 | no |  
| rules files' grammars joined, types module declared | 383 | no |  
| program read, its modules declared | 16 | yes |  
| basic library bound: ids, scopes, values | 183 | no |  
| the library's records and enums entered into the kernel | 54 | no |  
| the emitter's text words typed | 23 | by a module's replacing word, a program's type in `any` |  
| the library's definitions held | 22 | no |  
| the globals its code changes | 9 | no |  
| its subtypes' conditions typed | 9 | as the text words |  
| its values typed | 5 | as the text words |  
| overloads checked, small steps | 6 | yes |  
| code written | 5 | yes |  
| types.wasm hashed for its file name | 40 each time | no |  

The line `1 + 1` adds 145 M: typing what shows an int.  

- The first three steps, 615 M (59 %), lie before the program is read: a compiler waiting for its program has them behind it.  
- The basic library is a ready module: its functions with one type are imports of types.wasm, and its declarations come lowered from the warm state. No text of it is read. What remains is binding it and entering it into the typing.  
- `library_code_of` reads nothing of the program and `typed_modules` takes its result as `library:`; bound before the wait, it leaves the edit too.  
- Each rules file's own grammar starts as a copy of all before it, so joining grows with the square of the files.  

## Library bodies bound only when typed  

A basic-library function is bound whole as soon as a call may mean it. Of the definitions bound, 90 of 99 (empty) and 313 of 479 (julia) are never typed; 57 % and 38 % of all bound nodes.  

Binding the name and parameters first and the body when it is typed (body-bound-when-typed.diff) costs 20 to 23 net lines in core and saves 5.1 % of an empty program, 1.3 % of a shader, 0.6 % of julia, nothing of the self build, with the same bytes. That is too little for the lines.  

The body is bound from the definition as written, because shaping has changed the head's types by then. Binding the whole definition again instead saves 8 lines and costs the self build 1.4 %.  

## Keeping the typing's library part  

A program that widens a name is typed again from a new state, so a state prepared with the library must be one that can be started from twice. `typed_program` would enter the library first and the program after it.  
