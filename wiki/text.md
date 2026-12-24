`text` is wax's [[protocol]] for all kinds of [[string]]  
<!-- todo: merge from string.md ? -->  
# Showing a value  

`show(x)` gives a value as a program writes it. Numbers and bools show as `3`, `3.5`, `yes`. A text shows in double  
quotes with the quote and the backslash escaped: `show("a\"b")` is `"a\"b"`. A character is a one-character text:  
`show('c')` is `"c"`. A list shows its items in brackets: `show(["ab", "c d"])` is `["ab", "c d"]`. A missing value  
shows as ø.  
