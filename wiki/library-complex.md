# Complex numbers  

A Complex(re, im) class with + - * / and == taking a Complex and a plain number on either side, polar form and the principal exp, log, sqrt, pow, sin, cos. ⅈ is the imaginary unit, so `3 + 4ⅈ` is Complex(3, 4) and `ⅈ ^ 2` is -1; cadd, csub, cmul and cdiv are other names of + - * /, abs(z) of complex_abs(z).  

```wax
use complex
```

## Examples  

```wax
(Complex(1, 2) * Complex(3, 4)).text()
```
→ `-5+10i`  

```wax
(3 + 4ⅈ).text()
```
→ `3+4i`  

```wax
complex_sqrt(-1).text()
```
→ `i`  

```wax
complex_abs(Complex(3, 4))
```
→ `5`  

```wax
complex_near(complex_exp(Complex(0, pi)), -1, 0.000000001)
```
→ `yes`  

```wax
(10 - Complex(1, 1)).text()
```
→ `9-i`  

Source: [lib/complex.wax](https://github.com/pannous/wax/blob/main/lib/complex.wax). Back to the [[library reference|library-reference]].  
