# int  


`int` is a whole number, exact: it grows past 64 bits instead of overflowing ([[bignum]]). `wax fast` builds with  
ints wrapping at 64 bits ([[fast]]). [[number]] is the general type, and an int is a number. `whole` is another  
word for it: `half(n: whole): whole := n ÷ 2`.  

<!-- internals:  
Short for integer, slightly different to natural [[number]]s and ints of other languages:  
an int is one 64-bit word; a value past ±2^62 is held as a handle to a [[bignum]].  

The term integer or int is overloaded and thus should be avoided.  

Without explicit type, the compiler always chooses the safe variants, which are **exact** and stay [[exact]] through all calculations, unless encountering an explicitly marked [[fast]] number. Use i32 or i64 for explicit fast types that are guaranteed not to be checked for overflow.  
Same for [[real]] numbers and float f32 f64.  

The 4 extra bits of [[int60]] handle [[sign]] ±[[infinity]] [[nan]]/[[undefined]] and [[overflow]].  
[[overflow]] is useful because an overflow number is still comparible: infinity < overflow < max-int.  

In the primitive [[number]] type as well as in its lightweight wrapper class Number, numbers get automatically upgraded:  
if you multiply two int8 (bytes) you may get an int16, if you multiply two int60 you may get a [[bignum]] (which may or  
may not be different to javascripts bignum).  

If you interact with ABIs where int means int32 or i64, our runtime handles the conversion, or the compiler gives a  
warning.  
-->  

Real numbers are not fully representable in computers, in principle. So we do our best to stay exact and decidable by extending [[rational]] / fractional / decimal numbers with algebraic numbers and Special numbers like π ℯ ...  
<!-- TODO Extract the knowledge from the WAX compiler  -->  