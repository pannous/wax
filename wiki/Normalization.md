# Normalization  

Wax accepts many syntactic forms for the same operation, but each has a **preferred canonical form**.  
When users write non-canonical forms, we gently educate them about the preferred syntax.  

## Philosophy  

> "There should be one obvious way to do it."  

We embrace syntactic flexibility for input (making the language approachable and [[welcoming]]  ), but guide users toward consistency.  
The normalization hints are shown every time a non-canonical form is used - repetition builds habit.  

## Configurable Style  

If a user really prefers a specific syntax, he can adjust it. Agents should be fine reading all variants and experienced users too. The preferred approach, of course, should be to just use the default [[style guide|style-guide]].  

<!-- TODO Document our wax fix mechanism and how to register  -->  

## Names  

Other than syntax, the Wax language also provides many aliases to avoid surprising new users.  
As in the case of syntax, one will be educated about the canonical form.  

### Type Names  

| Non-canonical | Canonical |  
|---------------|-----------|  
| Integer | int |  
| truth | bool | <!-- todo make truth PREFERRED alias!? -->  
<!-- | i64 | int |  -->  
<!-- | f64 | float | -->  
<!-- To do: one should also educate the user about exact/precise numbers -->  

## Current Canonical Forms  

### Type Casting  

| Non-canonical | Canonical |  
|---------------|-----------|  
| `int('123')` | `'123' as int` |  
| `str(42)` | `text(42)` (wax fix rewrites it, with a warning) |  
| `String(x)` | `x as string` |  
| `float(x)` | `x as float` |  
| `char(65)` | `65 as char` |  

### Variable Assignment  

| Non-canonical | Canonical |  
|---------------|-----------|  
| `var x = 5` | `x = 5` |  

A variable stays one: `var x = 5` becomes the plain assignment `x = 5`, never `let` or `:=`, because a style hint never  
changes a program's meaning.  

### Function Definition  

| Non-canonical | Canonical |  
|---------------|-----------|  
| `function f(x) { x*2 }` | `f(x) := x*2` |  
| `def f(x): x*2` | `f(x) := x*2` |  
| `fun f(x) := x*2` | `f(x) := x*2` |  

### Logical Operators  

| Non-canonical | Canonical |  
|---------------|-----------|  
| `x && y` | `x and y` |  
| `x \|\| y` | `x or y` |  
| `!x` | `not x` or `¬x` |  <!-- todo !x Must still be matched! -->  

### Power Operator  

| Non-canonical | Canonical |  
|---------------|-----------|  
| `x ** 2` | `x ^ 2` |  

<!-- ### Conditionals  

| Non-canonical | Canonical |  
|---------------|-----------|  
| `x ? y : z` | `if x then y else z` |  
 -->  
### [[Indexing]]  

| Non-canonical | Canonical |  
|---------------|-----------|  
| `s[0]` | `s#1` | prefer positions over indices  
| `s.length()` | `#s` |  
| `s.count()` | `#s` |  
| `s.size()` | `#s` |  

### Proofs  
When using assumptions or proofs inside of laws and theorems, and they don't need a name, prefer to write them as implications and with unicode:  
law widened(a: nat, b: nat, h: a < b): a < b + 1  
law widened(a∈ℕ, b∈ℕ): a < b  ⇒ a < b + 1  


## Hint Modes  

`--no-hints` turns the hints off (see [[cli]]).  

## Hint Output Format  

Hints are emitted to stderr with colored output:  

```
hint: prefer `x and y` over `x && y`
      word operators are more readable
```

## Apply Hints  
```bash
wax fix file.wax
 ````

## Rationale  

- **Consistency**: One way makes code easier to read across projects  
- **Learning**: Repeated hints build muscle memory  
- **Flexibility**: We still accept all forms - hints are suggestions, not errors  
- **Configurable**: Teams can choose their preferred canonical forms  
- **Gradual**: Users learn the canonical forms over time through gentle nudges  