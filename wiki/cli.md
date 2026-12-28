# The wax command  

`wax app.wax` runs a program; `wax "2+2"` runs a line of code (4); `wax help` lists every command, and a command followed by `--help` or `-h`, `wax rename --help`, shows its own usage.  
`wax '2+3'` runs code too, even when it starts with a command's name as a variable: `wax 'lower = "abc"; lower'`  
gives "abc", not the `lower` command.  
`wax -` (or `wax <compiler> - out.wasm`) reads the program from standard input: `echo 'print 1' | wax -`. Code given in  
place of a file, on the command line, from standard input or in the console, runs in the current folder, and its  
errors name only the line: `line 1:5: this text is never closed`.  

```sh
wax app.wax              # run it
wax build app.wax        # the executable app, one file that runs without wax
wax build --site page.wax  # the page as a static site, site/ beside it (--site=<folder>), any static host serves it
wax dev page.wax         # serve a page, reloaded when it changes
wax serve app.wax        # serve its page and routes
wax deploy app.wax       # its routes at https://<name>.lambda.pannous.com (--remove <name> takes them away)
wax app page.wax         # show its page in a window of its own (macOS web view)
```

`wax build` makes one executable file, which runs without wax and with nothing beside it;  
`--wasm` makes the WebAssembly modules instead (app.wasm, app.full.wasm, app.mod.wasm). <!-- `wax build` detects the kind of program, so a page program builds into an app  
that shows its page, and a program with routes builds a server; no option word. -->  
`--wasm`'s compile gives three modules:  
- `app.full.wasm`: the program with wax's whole runtime copied in front of it, as compiled  
- `app.wasm`: that one trimmed: what the program never reaches of the runtime is dropped and the rest optimized, by  
  Binaryen's `wasm-opt` (`brew install binaryen`). `--trim=unused` only drops, `--trim=none` keeps it as compiled  
- `app.mod.wasm`: the program alone, importing the runtime from `runtime.wasm` (beside wax), which a host instantiates  
  once and shares between programs; wax runs it so, as the browser playground does. `--whole-library` puts the types  
  library itself into it  
A plain run (`wax app.wax`, `wax run app.wax`) writes no files.  
An executable calls C functions as wax does (`use c`, `use sqlite3`): it carries their signatures, which the compiler  
keeps in the module, and loads the library where it runs.  
<!-- a page program's build also writes app.wasm for a web page, with the modules it imports as .wasm files beside it -->  

## Formatting  

`wax format app.wax` writes the one canonical layout of wax code in place; give it files or folders.  
`wax lint` is the same command.  
`wax fix app.wax` is like format, and applies the structural suggestions to the file; `wax beautify` is the same command.  
Its suggestions are wax's default rules: each other spelling of a word written as the canonical one (`import` as  
`use`, `×` as `*`), and a module used by its path named by its dotted name (`use "../kernel/terms.wax"` as `use  
kernel.terms`).  
`wax apply style.wax app.wax` applies only a rule file's rules, in place, comments and layout kept: each `rule old =>  
new` rewrites what the compiler reads, never mere text, and `canonical words` or `canonical uses` names one of the  
default rules. Without a file or folder it writes nothing and lists what it would change in the project; name `.` to  
write it. `wax fix rules` is another word for it; `wax format rules style.wax app.wax` also lays the file out.  
A rule whose hole names a type, `rule $x: int * 2 => $x + $x`, changes only the sites of that type.  
`wax optimize app.wax` strips unused functions, constants and uses.  

```sh
wax format samples            # rewrite every .wax file below samples/
wax format check app.wax     # only list what would change: app.wax:3: layout: <rule>, exit 1 if anything would
wax format check --since origin/main app.wax   # only the lines changed since origin/main: a branch's own
wax fix app.wax              # the layout plus the best-practice rewrites
wax fix check app.wax        # only list what fix would change: app.wax:2: fix: x = 2 * 3
wax apply style.wax          # list what style.wax's rules would change in the project, writing nothing
wax apply style.wax .        # write it
wax format help               # the usage
```

The layout: tabs, `name: value` (a parameter's type too: `area(width: int, height: int)`), every binary operator  
spaced (`x = a + b * 2`), one space after a comma, list separators as written. A line wider than 120 columns is laid out on  
several: each block on it, `{ … }` of a `try`, `catch`, `if` or function, is written one statement per line,  
the outermost first, until every line fits. Formatting never changes what a  
program means: whitespace can be meaning in wax (`f it-1`, `1 -1`), so every change is checked by parsing before  
and after, and one that would change the program is left out. A file that does not parse is reported and kept.  

Soft hints come with every run but never fail it: abbreviations (`cnt` → count) and `//` comments (`#` reads better; `//` is a  
comment, integer division is `/!` or `÷`); a hint that `wax fix` resolves names that command with the file. Only wax files are changed: `.wax` and `.wasp` files and scripts whose  
first line is a `#!` line running wax. Folders named `golf/` are skipped (code golf counts bytes).  

The options are words, not `--flags`: see the [[style guide|style-guide]].  

## Uses and renames  

`wax usage word [file|folder]` lists every place the word is defined or used, as `file:line:col` with `definition` or  
`use`; the place is the current folder by default. The compiler's own binding decides what a name means, so overloads  
and a local of the same name are told apart: each definition and its uses are a group, the groups divided by a blank  
line. `--at file:line:col` keeps only the group written at that place.  
`wax rename word new [file|folder]` writes the new word at exactly those places and touches nothing else: comments and  
layout stay. It renames every group of the word unless `--at` names one.  

```sh
wax usage area app.wax                 # app.wax:2:1: definition, app.wax:8:10: use, …
wax usage --at app.wax:3:1 area src   # only the overload written at line 3
wax rename area size                   # in every .wax file below the current folder
```

A word written nowhere is said and fails; a file that does not compile is named, and then nothing is renamed.  

## Options  

`wax help options` lists them, each before the command or file: `--no-window` (no window: a painting is written as a  
PNG), `--mute` (no sound), `--heap-mb <n>` (the heap in MB, one size that never grows, 4096 by default; a program  
collects from its own code: [[library-collector]]), `--no-gc` (no collector: a run stops once it has allocated the heap), `--backtrace` (what was running when the time  
was up). A CI machine runs with `--no-window --mute`. Everything else a program chooses is written in the program, never in an environment variable.  

## Build modes  

A word before the program picks the build mode, as C's `-O` levels do: `wax release app.wax`.  

| mode | errors name their file:line | numbers | built module |  
|---|---|---|---|  
| `debug` (the default) | yes, in used files and library modules too | exact | optimized |  
| `release` | yes | exact | optimized |  
| `fast` | no | ints wrap at 64 bits, no runtime checks | optimized |  
| `proved` | yes | exact | optimized, built only once every condition its types leave is proved |  

`wax fails.wax` says what went wrong and where: `fails.wax line 5:2: print xs[5]`; `wax fast fails.wax` says only  
what. A program built with `wax build` says what went wrong, but not the line; `wax app.wax` names it.  
`wax proved app.wax` refuses a program whose types leave a condition to be checked when it runs,  
naming the first, as `wax verify --strict` does. A program may still raise an error of its own, as `xs[5]` past the  
end of a list does; a parameter `i: int where it >= 1 and it <= #xs` cannot be past it. `--fast` is an older spelling of `wax fast`.  

## Exit status  

A program prints its result, `wax "2+2"` prints 4, and exits with 0. A failed run exits with 1, and `exit 42` sets a  
status of its own.  

A program that is a function of one value takes what is piped into it: `wax "2+2" | wax "square"` prints 16.  

## Other programs  

`exec("sh", "ls -l")` runs a command (without a shell) and gives what it printed; a failing command is an error with its  
exit status.  

## Sandbox  

`wax --sandbox program.wax` runs a program you do not trust, as hosted programs run: it reaches the network  
(`fetch`), this computer's own servers and the local network included, but reads and writes files only inside the  
state folder (the working directory, `..` and symbolic links out of it refused), sees no environment variables and  
starts no process, sound player, MIDI sender or C library. A refused word is the error "capability denied", naming  
the flag:  

```text
exec("sh", "echo hi")      // os.exec needs the process capability, which wax --sandbox does not grant
write(../x.txt, "a")       // writing ../x.txt through ..: … only inside the state folder
```

## Proofs  

A build searches no proof; `wax verify file.wax` tests and proves the file's [[law]]s ([[proof]]), apart from the  
build, alongside it or later, and what it finds never stops a build. A run or build of a file with laws looks for the  
file's certificate, which `wax verify` writes, and says `file.wax is not certified: wax verify file.wax` where there is  
none or the file has changed since; the run goes on. It prints each law's verdict, then the  
conditions left to be checked when the program runs, then one line of what the verdicts rest on: the axioms the laws  
rest on, the kernel's claims, and the kernel's files, which check every proof. `wax verify --strict` exits 1 on anything  
not proved. `wax verify file.wax out.wasm` also compiles the program to out.wasm without the checks of the conditions  
it proved. `wax verify --lean out.lean file.wax` also writes what the kernel accepted as a Lean file, for a second  
check by Lean. `wax verify --answers answers.jsonl file.wax` takes laws another prover has proved, each  
from a signed record. `wax verify` uses the certificates its proofs need, of the types module, of the modules the program  
uses and the program's own, and writes a certificate for each proof it had to find: a law whose certificate holds, the  
law and everything it rests on unchanged, is taken without searching. `wax verify --all` checks every law of the  
program and of the modules it uses, not only those its proofs need. `wax verify --again` trusts no certificate: it  
discards the ones there are, proves everything anew and writes fresh ones. `wax build --certificates` proves what it compiles  
and writes the certificates of all of it. wax comes with the certificates of its types module, signed by wax's key. A  
certificate file that is missing, or not signed by that key, is named in one line, and those proofs are searched.  
Every verdict is the same with certificates as without them. `wax check` and `wax trust` are other words for `wax  
verify`.  

`wax verify` tries the program's top level and each law for at most 10 seconds; `wax --seconds 60 verify file.wax`  
gives them more.  

