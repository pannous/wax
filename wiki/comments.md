Comments in Wasp are either Java style `//` or bash style `#` or blocks `/*…*/` `/#…#/`  

Comments and code position (line number + column) are stored in the [[meta]] field of [[node]]s in debug mode.  

A special kind of comments which are also ignored in code analysis are:  

# Documentation comments `///` `##` `/** **/`  

These may be used in automatic documentation generation but MUST NOT INFLUENCE any code behaviour.  

Use [[annotation]]s for [[meta]] behaviour which may be effectful.  
`# text` is the preferred comment of one line; a comment of two or more lines is a block, `/* … */`, its lines under  
the first one's text, and `wax format` writes both so. `//` comments work, `wax format hash-comments` rewrites them,  
and the linter hints on them. A `#` glued to what follows is the count, not a comment: `s = "abc"; #s` is 3. `#!`, `##` and  
`#use`/`#include`/`#import` lines stay comments and directives. Because `//` always starts a comment, integer division is  
spelled `/!` (`7 /! 2` is 3), see [[operator]].  

Two statements on one line need a `;` between them: `print 1    print 2` is an error.  
