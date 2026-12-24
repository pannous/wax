# field  

Field, [[property]], aspect and member denote almost the same thing: a part of an object.  

The only difference between a field and a property is that a [[property]] has get and set methods.  

A field, a getter and a function of one argument read alike: `p.name`.  

A person has the aspects name and address, written in Wax as:  

```
class Person {
    name: text
    address: Address
}
```

`age as int` types a field as `age: int` does.  

A field named like a type is of that type: `email` alone is an `Email`, `email?` an `Email?` ([[class]]).  
<!-- hidden: Todo: DoubleType types: what if both Secret and Name are types in `secret name`? Multiple inheritance?  
postpone this problem. DoubleType coloned type `secret::name` (as in which other languages?) -->  

## Dashes  

A dash between a field and a name is never a silent subtraction. Without a field `phone-number` it is an error:  

```wax
p = {phone: 5}
number = 2
p.phone-number   // error: p has no field phone-number; fix: p.phone - number
```
