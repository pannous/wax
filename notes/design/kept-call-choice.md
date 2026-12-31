# Keeping a call's choice  
  
A call asks which definition of its name takes these argument types. The answer could be kept per name, scope and argument types and given again. The compiler does not keep it: the gain lies almost wholly in work that a ready library never does.  
  
## What the choices are  
  
| program | choices | candidates each | that fit | asked before |  
|---|---|---|---|---|  
| empty | 5 | 15.6 | 1.1 | |  
| julia | 2666 | 13.6 | 1.2 | 81 % |  
| the compiler itself | 58934 | 10.1 | 1.2 | 77 % |  
  
Where julia's 2666 choices stand:  
  
- 1499 (56 %) in library functions with one type: a ready library brings them typed  
- 1001 (38 %) in copies of generic functions  
- 127 in other places  
- 39 in julia's own source  
  
A kept choice costs 37 net lines in core and saves about 5 % of julia and 4 % of the self build with libraries read as source; an empty program pays 0.2 %.  
  
## What a kept choice must not do  
  
- Inside a dispatcher the same argument types choose another definition than outside it: the definition being written is no candidate there. A key without the dispatcher gives a wrong function silently.  
- A name's definitions grow while a program is typed; a kept choice ends when a definition joins its name.  
- A choice made from a type that is still open is not kept.  
  
## Cutting candidates by a cheap test first  
  
`may_take` before the full choice wins about one line and little time. It is no sound filter for a call whose argument is a list of enum values: `list<Label> + text` finds no definition with it, and one without it.  
