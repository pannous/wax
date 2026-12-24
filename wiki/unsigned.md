# unsigned  

Unsigned numbers matter only for 8-bit bytes, which are unsigned, and for other ABIs. A [[number]] is exact, and `int` is  
the signed 64-bit fast number.  


## C's type names  

C's type names of several words are the fixed width they mean in C, with a note naming wax's word:  

    x: unsigned int = 3     // uint32: 0 … 4294967295, an error outside  
    y: long long = 3        // int64  

`unsigned short` is uint16, `unsigned long` uint64, `unsigned char` byte. A single `int` or `long` stays wax's int.  
