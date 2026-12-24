
The opposite of **[[pure]]** [[function]]s are [[input]], [[output]], [[io]] and [[random]] functions.  

Are not all input functions random? No, in some cases, some stability can be assumed on the input.  

[[Todo]] Pure functions can/cannot[[?]] be tainted by io arguments  
```text
# sketch
square:=x*x # pure
square random # pure: random is only invoked once as argument
vs
square random == random()*random()
```


Todo: rename/add? [[changing]] functions vs random  
`use random` ([lib/random.wax](https://github.com/pannous/wax/blob/main/lib/random.wax)): `random()` is a float from 0 up  
to 1. `random(a, b)` of fractions is a float from a up to b, and of two whole numbers a whole number from a to b, both  
ends included (a die: `random(1, 6)`; `random(1.0, 6.0)` stays below 6.0). `random_below(n)` is a whole number from 0 up  
to n; `choice(xs)`, `shuffle(xs)` (a new list), `sample(xs, k)`, `weighted_choice(xs, weights)` and `normal(mean, sd)`  
draw from lists and distributions. `seed(42)` makes a run repeat. A generator of its own: `rng = Random(seed: 42);  
rng.next()`. These are splitmix64 pseudo-random numbers, not for secrets: secrets take `random_bytes(n)`, the host's  
WASI random_get mixed with the clock by xor, and `uuid()` built on it<!-- not yet -->.  

`random T` is a random value of the type T: `random bool` is yes or no. `random 1..6` picks a whole number of the  
range (1 to 5, as `..` stops before its end), and `random of xs` one of the items.  
