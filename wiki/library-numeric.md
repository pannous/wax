# Numerics  

Root finding (bisection, Newton), adaptive Simpson integration, linear interpolation and polynomials (coefficients from the constant up: [1, -3, 2] is 1 − 3x + 2x²): evaluation, derivative, roots, least-squares fit.  

```wax
use numeric
```

## Examples  

```wax
root(x => x * x - 2, 0, 2)
```
→ `1.4142135623724243`  

```wax
integrate(x => x * x, 0, 3)
```
→ `9`  

```wax
poly_roots [1, -3, 2]
```
→ `[0.5, 1]`  

```wax
linear_interpolate [0, 10] [0, 100] 2.5
```
→ `25`  

```wax
polyfit [0, 1, 2] [1, 3, 5] 1
```
→ `[1, 2]`  

Source: [lib/numeric.wax](https://github.com/pannous/wax/blob/main/lib/numeric.wax). Back to the [[library reference|library-reference]].  
