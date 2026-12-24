The elvis operators `?:` and `?.` are safe navigation operators.  

However they are serve opposite situations:  

If a value is **absent**, `?:` takes the **default** to the right, as `??` does: `ø?:1 == 1`  
If a value is **available**, `?.` proceeds to the right property. `{a:1}?.a == 1`  