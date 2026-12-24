# Compress  

DEFLATE (RFC 1951) and its gzip (RFC 1952) and zlib (RFC 1950) wrappers in pure wax.  

```wax
use compress
```

Every word takes text (as UTF-8) or a list of bytes and returns a list of bytes; `from_utf8` reads one as text. `compress` and `decompress` are zlib's.  

## Examples  

```wax
from_utf8(gunzip(gzip("hello")))
```
→ `hello`  

```wax
from_utf8(decompress(compress("hello")))
```
→ `hello`  

```wax
from_utf8(inflate(deflate("x")))
```
→ `x`  

```wax
decompress(compress("hello")) == to_utf8("hello")
```
→ `yes`  

```wax
adler32 "Wikipedia"
```
→ `300286872`  

Public words: `deflate`, `inflate`, `gzip`, `gunzip`, `compress`, `decompress` and `adler32`. Corrupt input raises, saying what is wrong. CRC-32 is `use hash`'s `crc32`.  

Source: [lib/compress.wax](https://github.com/pannous/wax/blob/main/lib/compress.wax). Back to the [[library reference|library-reference]].  
