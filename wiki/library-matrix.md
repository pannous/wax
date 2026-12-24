# Matrices: solve, inverse, determinant  

Linear systems and matrices as lists of rows: Gaussian elimination with partial pivoting; a singular matrix raises.  

```wax
use matrix
```

## Examples  

```wax
determinant [[1, 2], [3, 4]]
```
→ `-2`  

```wax
solve [[2, 1], [1, 3]] [3, 5]
```
→ `[0.8, 1.4]`  

```wax
inverse [[4, 7], [2, 6]]
```
→ `[[0.6000000000000001, -0.7000000000000001], [-0.2, 0.4]]`  

Source: [lib/matrix.wax](https://github.com/pannous/wax/blob/main/lib/matrix.wax). Back to the [[library reference|library-reference]].  
