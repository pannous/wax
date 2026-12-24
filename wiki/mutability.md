see [[constant]] and [[final]]  

A function that changes its argument in place ends in `!`.  

<!-- ```text  
# sketch: a C-like class  
class string{  
	data chars  
	void upper!{  
		chars[0]=chars[0].upper()  
	}  
``` -->

A variable is changed in place by calling with `!`:
```

x="test"  
x.upper!  

# same as x = x.upper()  

```

