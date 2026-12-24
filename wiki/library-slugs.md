# Slugs and case conversions  

ASCII folding (with a German ä → ae mode), URL slugs, snake/kebab/camel/pascal/constant case that keeps acronyms whole, word-aware truncation.  

```wax
use slugs
```

## Examples  

```wax
slug "Crème Brûlée: A Recipe!"
```
→ `creme-brulee-a-recipe`  

```wax
ascii_fold_german "Müller Größe"
```
→ `Mueller Groesse`  

```wax
snake_case "HTTPServer"
```
→ `http_server`  

```wax
camel_case "parse_url2_text"
```
→ `parseUrl2Text`  

```wax
truncate_words "the quick brown fox jumps" 3
```
→ `the quick brown…`  

Source: [lib/slugs.wax](https://github.com/pannous/wax/blob/main/lib/slugs.wax). Back to the [[library reference|library-reference]].  
