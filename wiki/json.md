[[rant]]  
json is an ugly [[data]] format:  
* no comments  
* superfluous quotes  
* no extra commas allowed  
* unnameble closing brackets ( in large [[xml]] files you see which tag is closed )  

[[wasp]] fixes these shortcomings and much more  
## Writing JSON  
`x.json` writes any value as JSON text: `{a:1, b:"x"}.json` is `{"a":1,"b":"x"}`.  
∞ and NaN have no JSON form: writing them is an error.  

## Reading JSON into a class  
After `use json`, `parse(source) as Class` checks JSON against a declared class and builds an instance of it:  

```wax
use json
class User { id: number; name: text }
(parse("{id: 7, name: \"Ada\"}") as User).id     // 7
```

A missing field, an unknown field and a value of the wrong type are errors naming the field  
(`name is required`, `unknown field extra`, `id must be number, received text`); values are never converted.  
A field with a default takes it when missing, an optional field (`b: text?`) is ø. Nested classes and lists are  
checked too, and the error names the path: `address.city must be text, received number`, `scores[2] must be number,  
received text`. A class with a constructor (`init`) is refused for now.  
