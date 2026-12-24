as in [[julia]] and [[math]], a number next to an object means multiplication:  

```text
# x stands for any variable
3x == 3*x
```

we have a problem with [[significant whitespace]] though:  

```text
# x stands for any variable
3 x == [3 x]
```

as defined by commaless [[list]] semantics  

so spaced, `3 x` stays the list; only a unit multiplies when spaced: `5 m` is `5m`, unless a variable is named m.  

since the first case is unambivalent it works out of the box and is especially useful for [[unit]]s:  

```
3km+10m == 3010meters
```

## Quantities  

A quantity is a number with a unit glued to it, by the short or the long name (`3km`, `3010meters`); `in` converts:  

```wasp
3km + 10m == 3010meters
```

```wasp
90minutes in hours
```

A quantity prints in the unit it was written in: `print 2h; print 120min` prints 2h and 120min; `in` changes it: `90minutes in hours` is 1.5h.  

A variable or parameter named like a unit is the variable: `meters = 5; meters + 1` is 6, `s => s + 1` takes s.  
A unit glued to a number stays the unit, with a note naming the variable: with `m = 4`, `3m` is three metres.  

Temperatures are units counted from a zero of their own: °C, °F and K (Kelvin).  
A conversion and a comparison read each amount from its zero:  

```wasp
40°C as °F
```

gives `104°F`, and `0°C == 32°F` is true. Temperatures add only in one unit: `20°C + 5°C` is `25°C`, while  
`20°C + 50°F` is an error that asks to convert one first (`50°F as °C`).  

## In variables, loops and functions  

Quantities compute at run time too; adding or comparing two of different quantities, `3m + 2s`, is an error naming  
both units. A unit stands on its number or after a space: `5m` and `5 m` are the same.  
A fraction counts as one number: `1/2 hour` is 30min, while `100km / 2 hours` is 50km/h.  

```wax
speed(d, t) := d/t
speed(10km, 2h)       # 5km/h
total = 0m
for i in 1..3 { total += 5m }
total                 # 10m
```

`as` picks the unit shown (`2500m as km` is 2.5km), `"${d}"` shows the unit, lists and object fields keep theirs  
(`p = {dist: 0m}; p.dist += 250m`). `3m + 2s` is a DimensionError.  

Units known only at run time, such as input text, go through `quantity`:  

```wax
q = quantity("5 km") + quantity("500 m")
q.in("m")             # 5500m
```

`x as quantity` (or `x as unit`) is `quantity(x)`: `input as quantity`.  

## Angles  

`°` is π/180, exact: `30° == π/6`, `sin(30°)` is 0.5, and `sin(x°)` takes a variable in degrees.  

## Sums, lists, values and conversions  

A sum of quantities shows in the finer unit, and `2h + 30min` is 2.5h.  
Quantity names are types: `3cm is length` is yes; the time quantity is `duration`, and  
speed, area, volume and frequency are predefined. wax says quantity (length, speed), axis for width or height and rank  
for the number of axes; `dimension` is only another name for quantity. A glued unit beats a number suffix: `2L` is 2  
litres. A pixel is its own quantity: `3cm as px` is a DimensionError; `3cm * display.dpi` makes pixels.  

Units are values: a unit is a quantity of magnitude 1, so `5km` is `5 * km` and `90km/h` or  
`9.81m/s²` need no rule of their own. A parameter typed with a quantity finds the unit by name without `use units`  
(`sleep(3ms)`). `π/2` stays the exact π/2. One conversion mechanism serves units and classes alike:  
`A as B := body`, a program's own conversions first.  
