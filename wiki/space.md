space is a builtin operator acting as:  
* marker to end data/expression: In `{a:1 b:2}` the value of a ends after '1'  
* list builder: `[1 2 3]` == `[]<<1<<2<<3`; `<<` adds the item to the list itself and gives the list back  
* within expression, it distinguishes between 1+1 and 1 +1 == [1 1] (sign) etc See [[significant whitespace]]  