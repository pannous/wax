# Primes  

Prime lists, the next prime and prime factors; in math, which every program has (no `use` needed, `use math` is harmless<!-- not yet: without the `use`, the words are not found -->).  

```wax
use math
```

## Examples  

```wax
primes 30
```
→ `[2, 3, 5, 7, 11, 13, 17, 19, 23, 29]`  

```wax
next_prime 100
```
→ `101`  

```wax
prime_factors 360
```
→ `[2, 2, 2, 3, 3, 5]`  

Source: [lib/math.wax](https://github.com/pannous/wax/blob/main/lib/math.wax). Back to the [[library reference|library-reference]].  
