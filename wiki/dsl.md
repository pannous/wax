# Phrases and DSLs  

A library word can take its argument five ways, from a line of raw text to a whole foreign program:  

| parameter | takes                                      | example                         |  
|-----------|--------------------------------------------|---------------------------------|  
| `phrase`  | the rest of the line, raw text             | `date 2024-06-01T12:00Z`        |  
| `word`    | the next word, up to a blank, raw text     | `version 1.10.0`                |  
| `block`   | wax code, read and checked, run later      | `on Key.escape { … }`           |  
| `data`    | wax-shaped structure, never evaluated      | `query {select: [name age]}`    |  
| `raw`     | a braced block in another language, verbatim | `shader { … WGSL … }`         |  

## Phrase  

A parameter typed `phrase` takes its argument unparsed, as text, so a library word can read its own little language:  

```wax
start = date 2024-06-01T12:00Z
sql select * from demo where id = 3
```

Defining one is a plain function whose parameter is a `phrase`:  

```wax
date(text: phrase): Instant := …
sql(command: phrase) := database.execute(command)
```

A phrase reaches as far as any spaced call's argument, only raw: the whole rest of the phrase. Parentheses stop it:  

```wax
date(2024-03-10) - date(2024-03-01)   # 9 days
```

A parameter typed `word` takes only the word after it, up to the next blank, and its call ends there:  
`version 1.9 < version 1.10.0` compares two versions.  

Without the word in front the text is ordinary wax.  

Its sibling is a `block` parameter, which takes wax code, read and checked as wax, to run later: `on Key.escape { … }`  
calls `on(event, handler: block)`.  

```wax
twice(action: block) := [action(), action()]
twice { "hi" }   # ["hi", "hi"]
```

A phrase ends at a block, which is the next argument: `send alarm {level: 3}` and `send alarm{level: 3}` both call `send(event: phrase, data: any)`.  


## Data  

A parameter typed `data` takes its argument read as wax, its brackets and separators kept, but never evaluated: a bare  
word in it is a [[symbol]] and nothing runs, as inside `data […]` ([[data]]):  

```wax
colors = data [red green blue]
query(q: data) := …
query {select: [name age], from: people}
```

`query` gets the map `{select: [name age], from: people}` with `name`, `age` and `people` as symbols, read by the  
[[node]] words; outside `data` a word nothing defines is refused.  

## Raw block  

A parameter typed `raw` takes a braced block in another language, kept verbatim as text: its own operators (`&&`,  
`0u`), its own comments (`//`, `/* */`) and its own lines stay as written. Braces inside its comments do not count,  
and the common indentation is taken off; `dedented(t)` does the same for any text: `dedented("  a\n    b")` is "a\n  b".  
Inside it, `$name` is a hole that reads the wax value `name`:  

```wax
shader(wgsl: raw): Shader := …
glow = shader {
  let d = distance(at.xy, $mouse);   // pixels from the pointer
  return vec4f(0.0, 0.0, 1.0 - d / 200.0, 1.0);
}
```

A shader block that defines no `fn` of its own is the body of a fragment shader, with `at` the pixel's position. The  
GPU's errors point at the line of the program where the shader writes it. SQL over several lines and HTML are the  
same kind:  

```wax
html(page: raw): Html := …
sql(command: raw) := database.execute(command)
```

See [[argument]], [[time]], [[signal]], [[data]] and [[keyword]].  
