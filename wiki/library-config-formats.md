# YAML, TOML and INI  

Configuration text read into maps and lists and written back: the YAML people write for configuration (parse_yaml, parse_yaml_all, to_yaml), TOML (parse_toml, to_toml), INI (parse_ini, to_ini; values stay texts).  

- **YAML**: block maps and sequences (also `- key: value` items), one-line `[flow]` and `{flow}` collections, plain, 'single' and "double" quoted scalars, `|` literal and `>` folded blocks, `#` comments, `---` between documents, and the core schema: `null` and `~` read ø, `true` and `false` a bool, numbers an int or float, anything else text. Anchors, aliases, merge keys, flow over several lines and chomping indicators are not read.  
- **TOML**: `[tables]` and `[[arrays of tables]]`, bare, quoted and dotted keys, "basic" and 'literal' strings, integers (`1_000`), floats, booleans, arrays (also over several lines) and inline tables. A date or time stays the text it is written as. Multi-line strings and hex, octal and binary integers are not read.  
- A key written twice, or a table header left open (`[server` without its `]`), is refused with the line it stands on. Writing gives block YAML and TOML tables; a text is quoted only where it would read as something else.  
- A value of a class is written by its fields, like a map; where the class says its own text, as that text.  

```wax
use yaml
use toml
use ini
```

## Examples  

Each result was printed by running `use <module>`, the lines before the last, then `print(…)` of the last line; texts print without quotes.  

```wax
use yaml
parse_yaml "name: wax\nversion: 1.5\ntags: [lang, wasm]\n"
```
→ `{name: "wax", version: 1.5, tags: ["lang", "wasm"]}`  

```wax
use yaml
to_yaml({name: "wax", tags: ["lang", "wasm"]})
```
→  
```
name: wax
tags:
  - lang
  - wasm
```

```wax
use toml
parse_toml "title = \"demo\"\n[server]\nport = 8080\nhosts = [\"a\", \"b\"]\n"
```
→ `{title: "demo", server: {port: 8080, hosts: ["a", "b"]}}`  

```wax
use toml
to_toml({title: "demo", server: {port: 8080}})
```
→  
```
title = "demo"

[server]
port = 8080
```

```wax
use ini
parse_ini "debug = true\n[db]\nhost = localhost\nport = 5432\n"
```
→ `{debug: "true", db: {host: "localhost", port: "5432"}}`  

```wax
use ini
to_ini({db: {host: "localhost"}})
```
→  
```
[db]
host = localhost
```

Source: [lib/yaml.wax](https://github.com/pannous/wax/blob/main/lib/yaml.wax), [lib/toml.wax](https://github.com/pannous/wax/blob/main/lib/toml.wax), [lib/ini.wax](https://github.com/pannous/wax/blob/main/lib/ini.wax). Back to the [[library reference|library-reference]].  
