# use  

`use` brings in a module: a library (`use math`), a wax file (`use "helpers.wax"`), or a compiled wasm module or  
component (`use "m.wasm"`). `import` and `require` are other spellings of `use`, with a note naming `use`.  
`include ./helpers.wax` is a word of its own: it inserts the file's code in place, as if written there, while `use`  
loads a module. A file is one definition: one both included and used is refused, naming both.  
A module's operators, rules and aliases reach the files that use it, and the files that use those in turn. Your own  
modules reach no other file; a standard module needs no `use`, its words bring it in.  

## Library folders  

`use <name>` finds a standard module in `lib/<name>.wax`. A standard module's words also work without the `use`:  
```
shared n = 0       // as if `use tasks` were written
print 5km in m     // all units
print sha256("a")  // hash
```
Any word works this way: a function, an operator, or a word that starts a rule. A name of your own always wins. A word  
that two standard modules offer is refused, naming both, unless the types tell which one is meant.  
`lib/extra/` holds non-standard modules, used only by path or an explicit `use`, never  
by their words. After its `use`, a module's qualified words may be called bare: `use json; parse "[1, 2]"` is  
`json.parse`; a program's own definition of the word wins. `lib/host/` holds the modules the native driver links itself (native_host: window, sound, platform):  
no program uses them, and their words (`width`, `held`) never bring them in, so a program's free `width` opens no  
window. Why, and how to add a module to each folder: [[standard library|standard-library]] "Library folders".  

## folders written with dots  

`use wax.kernel.terms` names a module by its folders: the words before the last are folders, the last is the module,  
`wax/kernel/terms.wax`. `use a.b` looks for a/b.wax in the current folder, then in each parent folder, then in the  
compiler's folder. So one line names the same module from every file of a project, however deep the file  
sits, where `use "../../kernel/terms.wax"` changes with each file's place.  

## standard modules  

A standard module (math, ...) is compiled together with the program, and only the definitions the program reaches come along;  
whatever the finished module never calls is dropped. So types flow across the whole program and a small program  
stays small. There is no shared std module: each program carries its own copy, which costs caching across apps but  
keeps whole-program types and the size budget.  

Bound at run time are only what is not known when the program is built: imported `.wasm` modules and components,  
foreign calls, a site's per-route modules, and code compiled while the program runs (`run_block`).  
A `.wasm` module wax compiled carries its declarations (types, defaults, overloads, rules) in its wax section, so  
`use` reads it like source: [[wasm-representation]].  

## your own function of the same name  

A definition with the arguments of a used module's function is refused, naming the module's word: a program overloads a  
library word only for a type it defines ([[function]]):  

```text
use sound
play(x) := print "mine"   // refused: sound has play(tone); rename yours, or take a type of your own
```

A definition with another number of arguments adds to the module's word (`clamp(x)` beside math's `clamp(x, low, high)`), and modules the program needs without a `use`  
(`beep` brings sound) never warn.  

## the order statements run in  

A program's statements run in the order written, file by file as the uses bring them in. A top-level read of a global  
that another file sets only later is refused, naming both places; the reading file then uses the setting one.  

## which word a name means  

A name means the nearest definition: a local, then a parameter, then the program's own, then a used module's, then the  
standard language's. Where the library's definition fits the arguments and a nearer one does not, or fits them less  
exactly, the library's is called and a note names both. Two used modules defining one word with the same parameter types are refused, naming both places,  
unless both definitions are identical; `a.twice(3)` picks module a's word. A variable named like a module hides it.  
The same holds for its classes, enums and variables: `one.Term("q")` makes one, and `t: one.Term` takes one.  
Two used modules may each have a class or enum of the same name: each uses its own, and only a program that writes the  
shared name is refused, naming both modules.  

# [[scope]]  

## folder, package and project scope  

Other files are visible only on request:  

```wasp
use folder    // every .wasp / .wax file in the folder of this file
use package   // every file below the package folder: the nearest folder holding <folder name>.wasp
use project   // every file below the project root: the nearest folder holding .git
```

<!-- todo open scope like in lean: -->  
<!-- namespace -->  

A name comes from the scope only when the file binds it nowhere itself (the file wins), together with the definitions  
that one needs and that file's own `use`s; files are read lazily, by name. Two files defining a used name differently  
is an error naming both; the same definition in both is fine. Hidden folders, `packages/`, `target/` and nested  
repositories are outside every scope. Inline code (`wax "use folder; area(3)"`) starts from the working directory.  
<!-- (`test_use_scopes`, `test_folder_scope`, fixtures tests/wasp/folder_*, shapes_package, project_scope) -->  

## packages  

A name without a local module (`name.wasp` in `.`, `include`, `lib`, `src`, …) is a package of the default registry  
[wax-packages](https://github.com/pannous/wax-packages): fetched once into `packages/<name>`, its `<name>.wax` loaded.  

```wax
use colors
to_hex(mix(from_hex("#ff0000"), from_hex("#0000ff"), 0.5))   # "#800080"
```

The registry holds one folder per package, its versions tagged `colors@1.0.0`. A folder whose manifest `package.wax`  
names a `repository` is a proxy for that repository: `use uniscript` fetches github.com/pannous/uniscript at the  
proxy's version and calls its prebuilt C library through the binding beside the manifest.  

```wax
// uniscript/package.wax in wax-packages
repository: pannous/uniscript
version: 1.0.10
library: "c/ffi/uniscript_c"
```

`packages.wax` in wax's repository only pins or redirects: `colors: 1.0.0` (the registry's tag),  
`uniscript: "pannous/uniscript@1.0.11"`, `name: owner/repo` or a git url (its default branch), and the long form  
`{repository: owner/repo, version: 1.2.3}`. On the command line it is the same program: `wax use uniscript`;  
`wax fetch [name…]` fetches packages without running anything.  

A package runs with the program's full rights: its files, its processes, its network. While it is compiled it reads only its own files.  
Fetching only downloads and runs nothing; each fetch prints the commit it took and records it in `packages/<name>/.fetched`.  

## WebAssembly modules  

`use twice.wasm` brings in a WebAssembly module, whatever language it was written in: `twice(21)` is 42.  

## Rust crates  

`use cargo regex` uses a crate from crates.io: its functions are called as `regex.escape("a.b")` ([[cargo]]).  

## Python modules  

`use python math` uses a Python module: `math.sqrt(16)` is 4.0, and `math.pi` is its value.  

## JavaScript  

`use js Math` reaches a JavaScript global: `Math.max(2, 3)` is 3. A member the web's interfaces don't declare (`document.nonsense()`) is a compile error; JavaScript's own globals such as `Math` are checked only when called. A wax function given to JavaScript is a JavaScript function: `Array.from([1, 2], x => x * 2)` is [2, 4], each call handing it as many of JavaScript's arguments as it takes. Pass a lambda or a function the program defines; a function held as `any` is refused. In the playground the program's JavaScript is the page's. Natively it runs in a hidden web view at the origin wax://localhost, so a fetch from it sends that Origin, its localStorage is its own (wax's `local[…]` is the program's database), it runs no service workers, and a function JavaScript calls can't call JavaScript itself.  

## versions  

```text
# one of these
use uniscript version 1.0.0   // exactly this version
use uniscript from 1.0        // this one or later
use uniscript >= 1.0          // the same
```

A module declares its own version with a top level `version 1.0.0`. A version its default branch does not satisfy  
comes from the matching git tag (`v0.1.0`).  

`version` is a function of a [[dsl]] word: it takes the version as written, so `version 1.10` stays 1.10, and the  
git tag spelling `version v1.2.3` is 1.2.3. Versions compare part by part as whole numbers, a missing part 0:  
`version 1.9 < version 1.10.0` is yes, `version 1.2.0 == version 1.2` is yes.  
Versions compare part by part: `1.9 < 1.10.0`, `1.2.0 == 1.2`.  
A package used twice is loaded once; a second `use` asking for another version is an error naming both.  

## script  

`use script` turns on script mode: the os, file, net and shell words and paths without quotes (`ls ~/`), see [[script]].  

`use math` is the module with readable names (`floor`, `sin`); raw C math is `use cmath`.  
