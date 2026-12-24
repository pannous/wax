A property is a [[field]] with get and set methods.  

Because functions in Wax can be invoked without parenthesis,  
properties, fields and functions are opaque to the developer, allowing for refactoring and ABI changes without breaking compatibility. Getter functions do not need a special keyword:  
<https://blog.willbanders.dev/articles/a-case-for-properties.html>  

<!-- open: the setter sketches  
property age with implicit getter (value) and setter:  
`age:set{value=it}` OR  
`age:set{it=value}` ?  

The preferred style is a free declaration:  

`To set the age of a person: value be it` OR  
`To set the age of a person: its value be value` [[?]]  

the keyword `value` represents the internal value of the property  
the keyword `it` represents the argument to the setter of the property  

property age with setter:  
`age{it}set{value=it} `  

Typed property age with getter and setter:  
`year age{value}set{value=it}`  
-->  

The name of key-value [[pairs]] in Wax [[data]] [[object]]s is 'field'.  

person{name:"Joe" number():random age:get{date - 1996}}  
* **field** `name`  
* **member** function/method `number`  
* **property** (getter function) `age`  

They can be accessed as usual  
* with dot syntax `person.name`  
* with index syntax `person["name"]`  
* with [possessive](of) syntax `name of person`  

Each of these is also an assignment target, and assigning calls the setter where there is one:  
`name of person = "Bo"` is `person.name = "Bo"`.  
The English `set name of person to "Bo"` works too, with a style hint, because wax prefers the plain `=`.  

<!-- open: [[Question]] how shall setters be represented? in meta field? of course  
person{ birthday=2000-10-10 age:{date - birthday}set{birthday=it} } -->  
