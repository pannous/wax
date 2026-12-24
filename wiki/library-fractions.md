# Fractions  

Exact fractions as a library class: `fraction(1, 4)` is the Fraction 1/4, kept in lowest terms with the sign on the numerator; `+ - * /`, the comparisons and ints on either side work on it. Parsing "1 1/2" and decimals, exact float values, limit_denominator, mixed numbers and continued fractions. `text(x)` writes a Fraction as `3/2`, mixed_text as `1 1/2`. A bare `1/4` is the exact quarter, as `fraction(1, 4)` is ([[number]]: divisions are exact).  

```wax
use fractions
```

## Examples  

Each result was printed by running `use <module>`, the lines before the last, then `print(…)` of the last line; texts print without quotes.  

```wax
mixed_text(parse_fraction("1 1/2") + fraction(1, 4))
```
→ `1 3/4`  

```wax
mixed_text(parse_fraction("7/4"))
```
→ `1 3/4`  

```wax
text(from_decimal("0.125"))
```
→ `1/8`  

```wax
mixed_text(limit_denominator(3.14159265, 100))
```
→ `3 14/99`  

```wax
continued_fraction(parse_fraction("415/93"))
```
→ `[4, 2, 6, 7]`  

```wax
text(from_float(0.1))
```
→ `3602879701896397/36028797018963968`  

```wax
text(fraction(6, -8))
```
→ `-3/4`  

Source: [lib/fractions.wax](https://github.com/pannous/wax/blob/main/lib/fractions.wax). Back to the [[library reference|library-reference]].  
