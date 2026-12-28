# 🕯 Wax  
<!-- # <img src="web/playground/candle.svg" alt="" height="40">  -->  
<!-- Other potential names:  vale, wade, Wage, wage, wail, wake, waler, Wales, walk, wall, wane, ware, wave, weal, whale, wile wallie waf? wag waft, waif -->  
<!-- wax way warrant waw 𐪅 ! ﻭ و ﻮ ࢱ ܘ  waver waft waka wadi warbler 🐦 wawa 💦 💧 🌊 🌢 🜄 -->  
<!-- 𓈞 well 𓈟 well wag wat watt wand 🪄 𓂦  -->  
<!-- ω  Ⲱ 𓅳 𐤅 ו ܘ ﻭ ﻭ ወ 𓅱= hUhn  ω 𓍢 乌 wū 𒑱 𒉿 𒉼 无 (旡) wu ø 毋 (母, ⺟) wu 巫 witch 乌 ω ὠ ὡ ῶ ὦ ὥ ᾠ Ω Ὠ Ὡ Ω͂ Ὦ Ὥ  -->  
<!-- 𐒓 𐡅 𐡥 𐢈 𐣥 𐩥 𐪅 𐫇 𐭅 𐭥 𐮅 𐺤 𐼇 𐼴 𐽳 𐾶 𐾷 𐿥 -->  
<!-- **WebAssembly language**    weal vs wheal   wale / wail vs whale ≈ wile while  wane vs vane -->  
<!-- ware WebAssembly reasoning -->  
<!-- wave WebAssembly ...  -->  
<!-- wax WebAssembly Axioms  wachs=grow@german 哇匸 wāxì wāxǐ -->  
<!-- W∃∀L  ⩖∃∀⌊ ω∃∀𝓁 𝗐∃∀𝗅  ∃∀  ∃∀  ∃∀  ∃∀  𝕨∃∀𝕝   𝔴∃∀𝔩  𝖜∃∀𝖑    common weal = wealth ++  weal ≈ real uwu ;) -->  

**Wax** is a new formal notation for both data and code.  

```wax
class Contact { name: text; age: int where it > 0 }
james = Contact("James", 33)
print james.age + 1   # 34
law older(age: int where it > 0): age + 1 > 1
```

[[axiom]]s and [[law]]s are enforced and verified, theorems are proven or trusted by [certificate](https://github.com/pannous/wax/wiki/certificate).  

The same notation holds your config, your markup and your program. Wax compiles it to WebAssembly GC structs (no linear-memory runtime, no JS glue), and the wax compiler is itself a WebAssembly module [written in wax itself](#self-hosted)!  

▶ **[Try it in your browser](https://wax.pannous.com/)**: nothing to install. The compiler runs locally in a Web  
Worker.  

## Why Wax  
Even when 99% of code is written by AI, we can aim for the perfect programming language: ideal for humans and AI  
alike, type safe but not verbose, universal and fast (compiled ahead of time to WebAssembly), highly structured and  
expressive. Agents benefit from clean abstractions too.  
- **Data is code.** Like Lisp, but with types and maps. JSON/ecma superset.  
- **Wasm GC first.** A `class Person{name:String age:i64}` becomes a real `(struct …)` type  
- Age of **proofs**: Has own prover kernel and adaptors to lean.  
- **No [Footguns](https://github.com/pannous/wax/blob/main/wiki/Footguns.md)** When code could mean two things, the compiler warns  
- **Beauty and batteries** inferred types, Unicode operators, and English words for operators where they read better:  
  ```wax
  square := it²
  square(3) + square 4              // 25

  fib := if it < 2 then it else fib(it - 1) + fib it - 2 
  fib(20)                            // 6765
  ```
- **Markup is just data.**  
  ```wax
  html{ body{ h1: "Welcome"  p: "made of data" } }
  ```

## Install  

**Nothing to install:** [wax.pannous.com](https://wax.pannous.com/) runs the compiler in your browser.  

**Homebrew** (macOS, Linux):  
```bash
brew install pannous/tap/wax
```

<!--  
**Debian, Ubuntu, Fedora** (glibc 2.39 or newer: Ubuntu 24.04, Debian 13, Fedora 40): the `.deb` or `.rpm` of the  
[latest release](https://github.com/pannous/wax/releases/latest), e.g.  
-->  
**Debian, Ubuntu, Fedora** (glibc 2.35 or newer: Ubuntu 22.04, Debian 12, Fedora 36): download the `.deb` or `.rpm` for your processor from the [latest release](https://github.com/pannous/wax/releases/latest), then  
`sudo apt install ./wax-lang_*.deb` or `sudo dnf install ./wax-lang-*.rpm`.  

**Prebuilt binaries** (macOS arm64 and x86_64, Linux x86_64 and arm64): unpack the archive for your platform from the  
[latest release](https://github.com/pannous/wax/releases/latest) into a folder of its own, keep that folder together, and add it to your `PATH`.  

**From source** (wax builds itself, so it needs an installed `wax` first, a C compiler, and bash 5: on a Mac `brew install bash`):  
```bash
git clone https://github.com/pannous/wax && cd wax
bash test/wax/test_hello.sh   # builds the compiler and the native wax, data/wax-tests/wax1-*/bin/wax, and checks them
```

## Run  

```bash
wax               # interactive console "repl"
wax help                         # all commands
wax sample.wax   # run a file, server, webapp or gui
wax build sample.wax # the standalone executable (aot native and .wasm)
wax test              # the tests under test/
```

`samples/` contains classics (game of life, Dijkstra, Levenshtein, a JSON parser, a neural net) in both a  
Python-like style and an idiomatic Wax style, one folder per chapter of the guide (samples/graphics, samples/sound …).  

## Packages  

[use](https://github.com/pannous/wax/blob/main/wiki/use.md) loads a local module, or else a package of the registry  
[wax-packages](https://github.com/pannous/wax-packages) by name, fetched once into `packages/`:  
```wax
use colors
to_hex(mix(from_hex("#ff0000"), from_hex("#0000ff"), 0.5))   # "#800080"
```

## Wasm GC objects  

```wax
class Person{ name: text  age: int }
alice = Person{ name: "Alice"  age: 30 }
alice.age + 1                      // 31
```
A class is a real GC struct, not a map in linear memory. The compiler emits (`wax compile`, simplified):  
```wat
(type $Text (array (mut i8)))
(type $Person (struct (field $name (ref $Text)) (field $age i64)))
(func $main (result (ref $Person))
  i32.const 0  i32.const 5  array.new_data $Text 0   ;; "Alice" from the data segment
  i64.const 30
  struct.new $Person)
(data "Alice")
```
Texts are GC byte arrays; linear memory is used only to hand bytes to the host or C.  
<!-- and for bootstrapping the native wax via wasm2c -->  

Untyped data travels as one universal GC type, `$Node {kind: i64, data: anyref, value: (ref null $Node)}`. It mirrors  
the `Node` enum (`Text`, `Symbol`, `Number`, `Char`, `Key`, `List`, `Type`, `Meta`, `Data`, `Error`) in  
[wax/nodes.wax](wax/nodes.wax).  

## Status  

Wax [proven](https://github.com/pannous/wax/wiki/proof) to be **production ready** by being able to compile the whole language written in wax [itself](https://en.wikipedia.org/wiki/Self-hosting_(compilers))! General progress viewable in this [dashboard](https://claude.ai/artifact/PupNqVoBxQGvBjVxkqxGuq)  

The language spec lives in [wiki](https://github.com/pannous/wax/tree/main/wiki)  
**Wax** is now a **self-hosted**, meaning the compiler compiles itself.  
[Warp](https://github.com/pannous/warp) began as a Rust rewrite of  
[Wasp](https://github.com/pannous/wasp) (C++), which followed the Python experiments  
[Angle](https://github.com/pannous/angle) and [english-script](https://github.com/pannous/english-script);  

The compiler has five layers:  
- **kernel**: basis of proof theory and forms lowering to wasm  
- **core**: just enough for wax to compile itself  
- **proof**: the formal prover, with theorems and lean certificates  
- **extensions**: every other language feature  
- **libraries**: modules programs import  

**[Try it in your browser](https://wax.pannous.com/)**:  
Feedback and issue reports are welcome.  

## License  
The compiler is licensed under the [GNU AGPL with exception](LICENSE) so your programs are yours. Contributing: [CONTRIBUTING.md](CONTRIBUTING.md).  
