# Command line options (cli)  

Command line arguments parsed from a spec: long and short options, flags with `--no-…`, defaults, required options,  
repeated options collected into lists, choices, positionals, `--` ending the options, git-style commands, and a  
help text in python argparse's layout. A mistake raises an error whose message starts with `cli: `.  

```wax
use cli
use os      # args: the arguments after the program file, `wax run prog.wax a b` gives ["a", "b"]
```

## The spec  

A list of maps, one per option:  

| key | meaning |  
|---|---|  
| `name` | the long option `--name`, and the key of the result |  
| `short` | a one-letter `-n`; several combine: `-vq`, and the last may take the value: `-vn5`, `-vn 5` |  
| `kind` | `"flag"` (no value: `--name` gives yes, `--no-name` no, default no), `"text"` (the default), `"int"` or `"float"` |  
| `default` | the value when the option is not given (else ø, `[]` for `many`, no for a flag) |  
| `required` | yes: leaving it out is an error |  
| `many` | yes: each use adds to a list; a positional with `many` takes all the positionals the others leave |  
| `positional` | yes: no dashes, filled in spec order; required unless it has `many` or a `default` |  
| `choices` | the values allowed (after the kind's conversion); the help shows them as `{a,b}` |  
| `help` | one line for the help text |  

## parse_args(spec, argv)  

The values of every option in a map, plus `help`: yes when `-h` or `--help` was given (then nothing else is checked).  
Values are `--name=x` or `--name x`; a value that starts with `-` needs the `=` form, except a negative number.  

Each result was printed by running `use cli`, the lines before the last, then `print(…)` of the last line.  

```wax
spec = [
	{name: "verbose", short: "v", kind: "flag", help: "talk more"},
	{name: "count", short: "n", kind: "int", default: 1, help: "how many"},
	{name: "tag", short: "t", many: yes, help: "a tag, again for more"},
	{name: "mode", choices: ["fast", "safe"], default: "safe"},
	{name: "out", required: yes, help: "where to write"},
	{name: "files", positional: yes, many: yes, help: "the inputs"}
]
parse_args spec ["-vn3", "--out=report.txt", "a.csv", "--tag", "x", "-ty", "--", "-b.csv"]
```
→ `{help: no, verbose: yes, count: 3, tag: ["x", "y"], mode: "safe", out: "report.txt", files: ["a.csv", "-b.csv"]}`  

```wax
spec = [
	{name: "verbose", short: "v", kind: "flag", help: "talk more"},
	{name: "count", short: "n", kind: "int", default: 1, help: "how many"},
	{name: "tag", short: "t", many: yes, help: "a tag, again for more"},
	{name: "mode", choices: ["fast", "safe"], default: "safe"},
	{name: "out", required: yes, help: "where to write"},
	{name: "files", positional: yes, many: yes, help: "the inputs"}
]
parse_args spec ["--out", "o", "--no-verbose", "--count=-2", "--mode", "fast"]
```
→ `{help: no, verbose: no, count: -2, tag: [], mode: "fast", out: "o", files: []}`  

```wax
spec = [
	{name: "verbose", short: "v", kind: "flag", help: "talk more"},
	{name: "count", short: "n", kind: "int", default: 1, help: "how many"},
	{name: "tag", short: "t", many: yes, help: "a tag, again for more"},
	{name: "mode", choices: ["fast", "safe"], default: "safe"},
	{name: "out", required: yes, help: "where to write"},
	{name: "files", positional: yes, many: yes, help: "the inputs"}
]
try { parse_args(spec, ["--mode=quick", "--out=o"])["help"] } catch e { e.message }
```
→ `cli: --mode is one of fast, safe, not quick`  

```wax
spec = [
	{name: "verbose", short: "v", kind: "flag", help: "talk more"},
	{name: "count", short: "n", kind: "int", default: 1, help: "how many"},
	{name: "tag", short: "t", many: yes, help: "a tag, again for more"},
	{name: "mode", choices: ["fast", "safe"], default: "safe"},
	{name: "out", required: yes, help: "where to write"},
	{name: "files", positional: yes, many: yes, help: "the inputs"}
]
try { parse_args(spec, ["a.csv"])["help"] } catch e { e.message }
```
→ `cli: missing required --out`  

```wax
spec = [
	{name: "verbose", short: "v", kind: "flag", help: "talk more"},
	{name: "count", short: "n", kind: "int", default: 1, help: "how many"},
	{name: "tag", short: "t", many: yes, help: "a tag, again for more"},
	{name: "mode", choices: ["fast", "safe"], default: "safe"},
	{name: "out", required: yes, help: "where to write"},
	{name: "files", positional: yes, many: yes, help: "the inputs"}
]
try { parse_args(spec, ["--out=o", "--colour"])["help"] } catch e { e.message }
```
→ `cli: unknown option --colour`  


The other messages: `cli: --out needs a value`, `cli: -o needs a value`, `cli: --count wants an int, not x`,  
`cli: --verbose takes no value`, `cli: missing file` (a positional), `cli: unexpected b` (a positional too many).  

## cli_help(program, spec)  

```wax
spec = [
	{name: "verbose", short: "v", kind: "flag", help: "talk more"},
	{name: "count", short: "n", kind: "int", default: 1, help: "how many"},
	{name: "tag", short: "t", many: yes, help: "a tag, again for more"},
	{name: "mode", choices: ["fast", "safe"], default: "safe"},
	{name: "out", required: yes, help: "where to write"},
	{name: "files", positional: yes, many: yes, help: "the inputs"}
]
cli_help "prog" spec
```
→  
```
usage: prog [-h] [--verbose] [--count COUNT] [--tag TAG] [--mode {fast,safe}] --out OUT [files ...]

positional arguments:
  files                 the inputs

options:
  -h, --help            show this help
  -v, --verbose, --no-verbose
                        talk more
  -n, --count COUNT     how many (default 1)
  -t, --tag TAG         a tag, again for more
  --mode {fast,safe}    (default safe)
  --out OUT             where to write (required)
```


## Commands: parse_commands(globals, commands, argv)  

Git style: `prog [global options] command [its options]`. `commands` maps each name to its spec, or to  
`{help: "one line", options: spec}`, or to `{help: "one line"}` for a command without options. The result holds the global options, the command's options and `command`, its  
name. `prog -h` gives help: yes with command ø, `prog add -h` help: yes with command "add".  

```wax
globals = [{name: "file", short: "f", default: "todo.json", help: "the store"}]
commands = {
	add: {help: "add a todo", options: [{name: "priority", short: "p", choices: ["low", "high"], default: "low"}, {name: "title", positional: yes, many: yes}]},
	done: {help: "mark one done", options: [{name: "id", kind: "int", positional: yes}]}
}
parse_commands globals commands ["-f", "work.json", "add", "-p", "high", "call", "Ada"]
```
→ `{help: no, file: "work.json", command: "add", priority: "high", title: ["call", "Ada"]}`  

```wax
globals = [{name: "file", short: "f", default: "todo.json", help: "the store"}]
commands = {
	add: {help: "add a todo", options: [{name: "priority", short: "p", choices: ["low", "high"], default: "low"}, {name: "title", positional: yes, many: yes}]},
	done: {help: "mark one done", options: [{name: "id", kind: "int", positional: yes}]}
}
parse_commands globals commands ["done", "3"]
```
→ `{help: no, file: "todo.json", command: "done", id: 3}`  

```wax
globals = [{name: "file", short: "f", default: "todo.json", help: "the store"}]
commands = {
	add: {help: "add a todo", options: [{name: "priority", short: "p", choices: ["low", "high"], default: "low"}, {name: "title", positional: yes, many: yes}]},
	done: {help: "mark one done", options: [{name: "id", kind: "int", positional: yes}]}
}
try { parse_commands(globals, commands, ["undo"])["help"] } catch e { e.message }
```
→ `cli: unknown command undo (add, done)`  

```wax
globals = [{name: "file", short: "f", default: "todo.json", help: "the store"}]
commands = {
	add: {help: "add a todo", options: [{name: "priority", short: "p", choices: ["low", "high"], default: "low"}, {name: "title", positional: yes, many: yes}]},
	done: {help: "mark one done", options: [{name: "id", kind: "int", positional: yes}]}
}
cli_commands_help "todo" globals commands
```
→  
```
usage: todo [-h] [--file FILE] {add,done} ...

commands:
  add                   add a todo
  done                  mark one done

options:
  -h, --help            show this help
  -f, --file FILE       the store (default todo.json)
```

```wax
globals = [{name: "file", short: "f", default: "todo.json", help: "the store"}]
commands = {
	add: {help: "add a todo", options: [{name: "priority", short: "p", choices: ["low", "high"], default: "low"}, {name: "title", positional: yes, many: yes}]},
	done: {help: "mark one done", options: [{name: "id", kind: "int", positional: yes}]}
}
cli_command_text "todo" commands "add"
```
→  
```
usage: todo add [-h] [--priority {low,high}] [title ...]

positional arguments:
  title

options:
  -h, --help            show this help
  -p, --priority {low,high}
                        (default low)
```


A whole program's last lines:  

```wax
o = try { parse_commands(globals, commands, args) } catch e { print(e.message); {help: yes, command: ø} }
if not o["help"] { run(o) }
else if o["command"] == ø { print(cli_commands_help("todo", globals, commands)) }
else { print(cli_command_text("todo", commands, o["command"])) }
```

## Compared with python's argparse  

The tests (test/test_cli.wax) expect what argparse gives on the  
same argv (with allow_abbrev=False, BooleanOptionalAction for flags, action="append" for `many`, nargs="*", subparsers  
with dest="command"). The differences, on purpose:  
- positionals may come between options (`a --out=x b`): argparse's parse_args refuses that, parse_intermixed_args accepts it  
- no prefix abbreviations: `--verb` is not `--verbose`  
- `kind` is a name, not a function; an error raises `cli: …` instead of printing usage and exiting  
- `-h` gives `help: yes` in the result: the program prints `cli_help` itself  
- no mutually exclusive groups  

Source: [lib/cli.wax](https://github.com/pannous/wax/blob/main/lib/cli.wax). Back to the [[library reference|library-reference]].  
