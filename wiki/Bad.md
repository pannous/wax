# Bad ideas  

The following ideas for the Wax language need some serious reconsideration:  

But before condemning some progressive ideas as _bad_, ask [[questions]] about how to resolve [[ambiguity]] etc  


### magic and cleverness  
Cleverness in code starts working against you as a code base and organizations scale  

### Overuse of [[significant whitespace]]  

[[ambiguity]] in braceless function calls:  

`fibonacci number = if number<2 : 0 else fibonacci number-1 + fibonacci number-2`  
Could easily be a read as (fibonacci number)-1, resulting in infinite recursion :(  

### unicode identifiers  
While [Using Emojis in Mathematical Notation](https://news.ycombinator.com/item?id=25185816) can be cute, it is  
certainly a bad idea to promote: Unicode is full of invisible character, potential diacritics, similar-looking glyps,  
control character that can break the display in a lot of annoying ways. Here is one way to fix it: Automatically all  
Unicode operators to their textual representation.  

### broadcasting?  

Are there situations in which [[broadcasting]] is detrimental?  
If so could it be mitigated by overloading the function?  

# bad patterns  

Writing bad or ugly code should be discouraged systematically:  
* by making dangerous and ambiguous constructs ugly.  
* by giving compiler warnings  
* by giving compiler hints of how to transform bad code into [[good]] code  

### unidentified trade-offs  
Most Everything in computing is a [[trade-off]]. Identify yours!  

### false trade-offs  
Not everything in computing is a [[trade-off]]. Identify your false trade-offs, and break through established falsehoods  

### assignment, declaration, comparison  

The [[operator]] `=` can act as  
* [[variable]] [[assignment]]  
* [[function]] [[declaration]]  
* [[equality]] [[comparison]]  

```
five=5
if fib 4 = 5 : print "of course"
```

Since one may quickly run into [[ambiguities]] and there is a high chance that all versions of the compiler do not catch it it's a strongly encourage to use  
other keywords for the function declaration and equality comparison:  

```
fib := if it<2 : 1 else fib(it - 1) + fib it - 2
if (fib 4) == 5 : print "of cause"
```

In fact it may be a [[bad]] idea to ever allow “natural” usage of `=`  
<!-- This implementation may turn out to be so difficult that it is currently postponed. -->  

### General Badness  

As always: Don't fall into the trap of "make random changes until it looks like it works" and call it done.  

