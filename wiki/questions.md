<!-- open design questions, kept out of the wiki's pages -->  
# ❓ open questions?  

## [[todo]]  

merge [[todo]] with questions?  

### matching by type name  

does matching by type name lead to undesired behavior? Ambiguity is ok unless it is detected early and resolvable.  

### representations  

a{x:1} == a:{x:1} solved: last one is key ++ a{x}{y} == a({x} {y})  vs a(x y)  

consider  

```text
# question
get first character in string
get first 'a' in string 
```

both have different signatures and semantics the first returns a character the second returns a position of a character  

is this conceptually fixable?  

### property it or value  
property age with implicit getter (value) and setter:  
`age:set{value=it}` OR  
`age:set{it=value}` ?  

The preferred style is a free declaration:  

`To set the age of a person: value be it` OR  
`To set the age of a person: it be value` OR  
`To set the age of a person: its value be value` [[?]]  

the keyword `value` represents the internal value of the property  
the keyword `it` represents the argument to the setter of the property  

### arbitrary keys in [[pairs]]  
`hash={peter:123}` # [[symbolic]] peter  
`hash[peter]=123` # [[reference]] peter  

### repeated symbol execution  
In which situations does a symbol get executed multiple times? Answered by [[charged]]  
<!-- P71 --): -->  
 `square:=x*x` is a  
getter, run at every use. The lines are alternatives, not one program:  
```text
square x:=x*x # only once: x is argument
square x=x*x  # only once: x is argument
square:=x*x   # at every use: a getter
square=x*x    # only once: x is context variable, or twice?
```
Related :  
### tainted io arguments  
[[Todo]] Pure functions can/cannot[[?]] be tainted by io arguments  
```text
# question
square x:=x*x # pure
square random # pure: random is only invoked once as argument
square random() # same
vs
square [[&]]random # square the FUNCTION random, not it's return value
square &random == random()*random()
```


### gap filling  
[[gap filling ]] is probably a [[bad]] idea  
What is the point of providing arguments, when unbound external symbols are resolved anyways?  

### as / to  
We have two English words and two operators in ASCII  
{a:b} 'as'  
{x->x*x} 'to' ?   x => x*x   x ↦ x * x ?  
So far, so good? Not quite. In mathematical notation, one also often writes this for our mapping of types:  
f: int→int # but  
f(i:int):int # in our language  
And the return type notation makes both English words similar too:  
read text as int  
convert text to int  

Form	Role	Example  
value: Type	Declare or check a type	i: int  
Input → Output	Describe a function type	int → int  
pattern ↦ expression	Define a mapping	x ↦ x * x  also   x => x*x   ( also -> ? ok for parser? later?)  
value is Type	View or check a value as a type	value is string  
value as Type	Declare a value as a type	value as string <> value be string  
value to Type	Convert a value to a type	text to int  