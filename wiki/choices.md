The guiding philosophy of Wax is to avoid false dichotomies whenever possible.  
Contrary to a popular mantra, there is often not "one and only one way to do things", instead all obvious ways to do things should be captured by the language.  

Wax parses both # and // as comments  

One example is that we are [[agnostic]] to layout: spaces, tabs, newlines and braces are just preferences of the user  
and the _linter_: `example = {field: 1}`.  

However in certain situations Wax _is_ **opinionated**:  

### significant white space and new lines:  
In general whitespaces and newlines do carry semantics:  
newlines hint at block starts, block ends, and definitely end of expression.  

### There is no difference between statements and expression  
That is our choice: all things shall return things,  
return statements are optional and mostly a means of control flow  

### execution by default  
A statement runs where it is written; a block kept with `:=` runs when it is called: `later := {exit}; later()`.  

### delayed evaluation  
`:=` delays evaluation to each use ([[charged]]).  
