`bool` is its own type with two values, `yes` and `no` (`true` and `false` are the same values). A bool prints as yes  
or no; it is not a number, and `bool` gives a value's truth:  

```wax
true == yes   // yes
bool 0        // no
```

0 and empty values such as `''`, `[]`, `{}` and ø are not bools, but they are falsy:  
an `if` or `while` treats them as no, see [[Truthiness]]. Arithmetic on ø stays an error: `() + 1` is "cannot extract a  
numeric value from ø".  

`bool(x)` gives the truthiness of any value: `bool([])` is false and `bool([0])` is true.  

`as bool` and `bool(text)` are conversions: they read the word, as `"80" as int` gives 80. The words no, false  
and 0 and the empty text are no, any other text is yes:  

```wax
"no" as bool       // no
bool "0"           // no
"hello" as bool    // yes
```

A condition does not convert: `if` takes every non-empty text as yes, so `if "0" {1} else {2}` is 1.  

`type(yes)` is bool. JSON's true and false read as yes and no.  

Predicates give bools, never 1 or 0: `is_even 4`, every `is_…` word, `starts_with`, `ends_with`, `contains` and `in`  
(`2 in [1, 2]` is yes, as `[1, 2].has(2)`; the position is `index_of`). A branch keeps its value's own kind, the bool  
mark included: `c = no; if c then 2 else true` is yes, not 1.  
