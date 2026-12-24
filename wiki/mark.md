[Mark](https://github.com/henry-luo/wasp) is a data format which gave some [[inspiration]] to [[wax]]  


## Differences between Wax and Mark:  

Both are tree formats with very similar internal representation and similar syntax with this little exception:  

Mark has the object/node type _behind_ the braces:  
`{html {body}}` in Mark is  
`html{body}` in Wax.  

Difference between Wax and [Mark Notation](https://github.com/henry-luo/wasp) :  
Wax has the object/node type on the left side of braces:  
Wax: `html{ div{'hello world'}}` vs Mark: `{html {div 'hello world'}}`  

<!-- The later 'polish-notation' (or sexp/lisp-notation with braces) can be used via compile flag (#pragma?).  

div{ class:"form-group" } vs div(class="form-group") vs div{ class:{"form-group"}} ? Should be [identical](identities)  
under most circumstances -->  

Similar Data Formats:  
[kdl](https://github.com/kdl-org/kdl) ~ https://sdlang.org/  
[ekon](https://github.com/ekon-org/ekon)  
