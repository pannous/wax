# constructors  

`Person{name: "Joe"}` and `Person(name: "Joe")` both build a person through its constructor, `init`, if the class has one.  
```
class Person {
  id: int = 0
  name: text = ""
  init() := { id = random() }
}

a = Person{}   // preferred way
a = Person()   // works as constructor unless Person is a function
```

By default the data given is matched to the fields: `Person{name: "Joe"}` has a name field and an id field via the  
`init` constructor.  

A field without a default is [[required]]: every construction must give it, and `Person{}` is refused when `name: text`  
has no default. A field typed `parent: text?` is [[optional]]. Function arguments are optional the same way, by a  
default value: `log(n, base = 10) := …`.  

To avoid senseless redundant constructors, given fields _need not be explicitly set by the constructors_!!  
All data given to the constructor gets matched automatically to the fields. Only if special logic on the fields is  
desired, can they be set:  
```
class Person {
  name: text
  init(name) := { self.name = name.upper }
}
```
The constructor is called `init`. The constructor names of other languages work too, with a note naming `init`:  
`value` (its first wasp name), `constructor` (JavaScript), `__init__` (Python), `initialize` (Ruby), `__construct` (PHP),  
`New` (VB.NET), `Create` (Delphi), `new` (Rust) and a method named like its class (C++, Java, C#). A name the program  
also calls as a method (`p.new(2)`) stays a method. `new` is superfluous; after `use cpp`,  
`new person()` is `person()`.  

In general, this special logic is to be avoided and it is often a sign of bad style.  

Instead it should be moved to class functions, traits or even avoided altogether if there are generalized functions  
for those fields:  
```
capitalized(s: text) := s.upper
print capitalized(person.name)
```

