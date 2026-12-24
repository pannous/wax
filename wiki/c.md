wax calls C libraries directly in the native binary.  
<!-- [[rant]] self evident, but has interesting bits if you could cut away the (historical) clutter -->  

using gcc as an extended c compiler without using much of the std library almost has some charm and amazing speed in small projects  

## C pointers as handles  

A C pointer never reaches wax as an address. It crosses as a handle: a number of the run, the same pointer always  
the same number, 0 for NULL. Handles end with the run, and wax frees nothing in C, so close what you open:  

```wax
use sqlite3
db = sqlite3_open ":memory:"                         // the sqlite3 ** out-pointer is the result
stmt = sqlite3_prepare_v2(db, "select 1+2, 'wax'", -1)
sqlite3_step stmt                                    // 100, a row
sqlite3_column_int stmt 0                            // 3
sqlite3_column_text stmt 1                           // "wax"
sqlite3_finalize(stmt); sqlite3_close(db)
```

- `char *` is a text.  
- A `T **` out-pointer is left out of the call and becomes its result; NULL there is an error naming the C status.  
- A number is no handle: `sqlite3_step(42)` is refused.  
- A struct C takes by value is its size in bytes, written last: `40⋅byte` gives C its own copy of the 40 bytes at a handle.  
  `wgpuInstanceRequestAdapter(instance: handle, options: handle, info: 40⋅byte): i64 from 'wgpu_native'`  
- A C function that opens a window or a sound device is annotated `@Device`:  
  `@Device InitWindow(width: i32, height: i32, title: text): void from 'raylib'`. A run with `--no-window` stops at  
  the first call of one, naming it.  

A wax function passed to C: `c_callback(f, types)` gives a C function pointer that calls f. `types` names each  
argument, `"i32"`, `"i64"` or `"handle"`; floats are refused. f's number or yes/no result goes back to C:  

```wax
qsort(m, 4, 8, c_callback((a, b) => field_i64(a, 0) - field_i64(b, 0), ["handle", "handle"]))
```