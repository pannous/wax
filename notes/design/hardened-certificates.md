# Hardened certificates: `wax proof`  

## The question  

Certificates and compiled theorems rest on good will: whoever made them is believed ([proof](../../wiki/proof.md)  
"Trusted certificates and compiled theorems"). That stays the default, for the maths work too. Tally needs a second  
mode, for a sender who lies, knows wax well and gains by a false proof: a ledger's new rules, a contract, a bounty.  

**The sender's word counts for nothing. The sender gives source and a written-out proof. The reader states the laws,  
two kernels check the proof, and the reader runs only what they compiled from the checked source.**  

## The shape  

```bash
wax proof fees.laws.wax                      # the proof is fees.proof beside it
wax proof --accept <axiom> fees.laws.wax     # a proof may rest on this axiom; repeated, or several by comma
wax proof --again fees.laws.wax              # a new fees.proof in place of the one there
```

One command for both sides, and the proof has the laws' file name:  

- **`fees.proof` is missing**: the proof is searched for, written, and then checked like any other. The same rules hold:  
  nothing of the sender runs while it is searched for. This may take hours.  
- **`fees.proof` is there**: it is checked and nothing in it is believed. A wrong or outdated one is refused with the  
  reason, never quietly searched for again.  

`fees.proof` is written by the machine. `fees.proof.wax` is source, a proof written by hand, as in `lib/logic.proof.wax`.  
The command runs in the sandbox, always: files only in the current folder, no process started by a program, nothing fetched.  
The second kernel is a process that Wax itself starts.  
`wax verify` stays as it is.  

The reader's run, in order; the first failure ends it with a non-zero exit:  

1. **Read** the laws file, the reader's own. It uses the sender's modules only for the functions it speaks of.  
2. **Compile** the sender's source to kernel terms. No line of it runs: no trials, no top level, no fetching.  
3. **Refuse** each law that names, however deep, something stated without proof, unless the reader accepts it by name.  
4. **Check** the proof file: each theorem in it, with its proof, and each helper definition goes through the kernel into  
   the environment that steps 1 and 2 made. A law holds when a theorem of exactly its statement is there. Everything of  
   the file enters under a prefix no name in wax can have. So a helper cannot meet a name of the program or of the laws,  
   nor one that is only promised so far, and no law can speak of it. An axiom in the file is refused, and so is anything  
   that is neither a theorem nor a definition.  
5. **Check again** with a second kernel, from the same terms written as Lean. Both must say yes.  
6. **Compile** the program from that same source, and write the result.  

**The reader's own measures.** What a law measures by has to be the reader's too: a sender whose `total` always gives 0  
makes "nothing leaks" true and worthless. The laws file is an ordinary wax file, so it defines its own functions over the  
sender's classes, and the laws speak of those. The sender proves the reader's file: their proofs use it as a module. If  
the sender's module has a function of the same name and arguments, the run refuses, so a clash can stop a check but  
never bend it. What remains the sender's is the classes themselves and what the program does with them.  

## Attacks  

"Today" is `wax verify --strict --again`, the strictest there is. Each attack marked ✗ was carried out and gave  
`Proved` for a false law, or ran code of the sender; the programs are in git under the tags `archive/hardened-attacks`  
and `archive/hardened-attacks-2`. The other rows are read from the code, not tried.  

| Attack | Today | Hardened |  
|---|---|---|  
| a forged `.certs` file beside the source | stopped by `--again`; ✗ with `--strict` alone | no certificate is read at all, nor the warm state of an earlier run, nor `--answers` |  
| a declaration the kernel lets in unchecked, because a certificate vouches for it (`vouched`, `certified`) | none with `--again` | nothing vouches: every declaration of the program goes through `declared`; wax's own types module only as the reader's machine checked it |  
| a compiled module whose theorem says "no axiom" | ✗ | a compiled module is refused: source only |  
| a compiled module whose code is not its source | not seen | the same |  
| an `axiom`, or a law with `unproven`, in the sender's source | named in "rests on", exit 0 | refused, unless the reader's laws file states the same axiom and `--accept` names it; none by default |  
| a function with no kernel term, taken as an assumption: foreign, endless, acting | refused by effect when a law calls it | the same rule as for axioms: the list of assumptions is read from the kernel's environment, not from words in the source |  
| `@kernel`, a claim about a function's body | only the types module may write one | the same |  
| a rule or operator of the sender's module that rewrites the reader's law | ✗ | the laws file is read with the reader's own rules and operators |  
| a class of the sender with its own `==` or `<=` | the law means the sender's word, unseen | allowed, but shown: see "The statement for people" |  
| a measure in the law, such as `total`, that the sender defined to say nothing | not seen | the reader's laws file defines its own; any of the sender's is shown |  
| a helper in the proof file that takes the name of something in the program, or fills in a promised one | no such file | the file's names have a prefix of their own |  
| a law about another function of the same name | not seen | the same showing |  
| the sender's code runs while its laws are tried | ✗ outside a sandbox: it wrote files | nothing of the sender runs |  
| `embedded("file")`, a `use` or a link that leads out, a package fetched | the reader's files are read | the tool sees the current folder and wax's own, both read only; nothing is fetched and no program started |  
| a law whose word asks which object a value is, not what it holds (`same_object`, `one_text`): the kernel gives equal values equal answers, the machine does not | ✗ `one([n])` with `one(xs) := same_object(xs, xs)` is proved equal to `same_object([n], [n])`; the run prints yes and no | such a word has no term, so a law that reaches it is refused; the same cure for both modes |  
| a proof that never ends or fills the memory | seconds and bytes, which differ from machine to machine | counted steps, the same everywhere: see "Limits" |  
| source changed between check and run | not seen | one result binds both, and the compile is part of the check |  
| two texts with one hash | sha256 where a certificate is trusted, 54 bits only to find it | statements are compared as terms, never by hash; sha256 only names files |  
| a fault in wax's kernel | the Lean file, if somebody reads it | two kernels must agree |  
| a fault in how wax writes Lean | the axioms in the file have to be read by hand | wax's kernel has checked the same terms, and an axiom not accepted is refused there too |  

## What is missing, and what it costs  

The line counts are estimates, to be measured by a first version.  

| Part | Where | Lines |  
|---|---|---|  
| The proof written out: `declaration_written` leaves a theorem's proof out; a second form writes it. The term format, its writer and its reader exist (`extensions/term_bytes.wax`) | extensions | about 20 |  
| The check of a proof file: read each theorem, `declared` it with its proof, compare its type with the law's | a new tool in prove/ | about 80 |  
| The list of all assumptions below a law, against the accepted ones | prove; `axioms_named` exists | about 20 |  
| The laws file read without the grammar of the sender's modules | **core**, where a used file's grammar is joined (`core/language.wax` `joined`) | 1 to 3 |  
| The second kernel called, its answer read | the native driver; wean's or Lean's checker is a program beside wax | about 30 |  
| The result written | native driver | about 30 |  
| Checking a proof | **kernel**: `declared` does it today | 0 |  

The core part can be said in one sentence: a file read as a statement takes  
the definitions of the modules it uses, never their rules, operators or aliases. The sender's own files still use each  
other as always. Without core lines the alternative is to refuse a sender's module that has any rule or operator: no  
core line, but many honest programs would be refused.  

## Limits  

Every node has to reach the same verdict, so a limit in seconds is no limit.  

- **Instructions**, not seconds: wasmtime counts them as fuel, and the count is the same for the same module and input.  
  A check may take 1,000,000,000,000 of them, `--steps <n>` another number. The law of a small program takes under 30 billion,  
  each file of Tally's ledger measured, up to 46 laws, under 200 billion.  
- **The stack is the trap**: wasmtime's limit is in bytes of machine code, and one call takes another number of bytes on  
  an ARM than on an Intel machine, so a term nested deep enough could pass on one node and fail on another. The depth is  
  therefore counted too, by a pass over the compiled modules (`wax/extensions/wasm/counted.wax`): each function that calls adds to  
  one number what its frame takes at most on any processor, and past 128 MB, half the stack, the run ends. No line  
  of the kernel takes part. It costs 22% more instructions; what small and large proofs need is below 4 MB.  
- **Memory** likewise by a fixed heap: running out is a refusal.  
- **What is counted must be the same**: the tool knows its folders by fixed names, sees no environment, and reads the library from  
  a state kept beside it. That state is made by a run that reads the library and no program, and is read only after.  
- The search for a proof is counted alike but may take any number of steps, so a proof it finds is never too deep to check.  
- **The second kernel counts too.** Lean's own is a native program and cannot count alike everywhere. wean's kernel, built  
  to count, takes a limit in steps and one in pages of memory (`kernel-counted <steps> <pages> --proves <statement>  
  <proof>`; wean's `notes/foolproof-certificates.md`, "The judge that counts"). The number depends on the names of the two  
  files, so they are handed over by fixed short names. Copying or filling memory is one step however long it is, so a limit  
  in seconds stays around it as an outer guard; reaching it is no verdict.  
- Over a limit means refused. There is no "perhaps" for a node; a person may ask again with a higher limit.  

## The result  

One text, the same bytes on every machine, whose sha256 is what nodes agree on:  

- each law, as the reader's kernel term with every definition below it, by the sha256 of those bytes;  
- the sha256 of the laws file, of each source file and of the proof file;  
- the sha256 of the compiled module;  
- the axioms accepted;  
- the versions, by sha256: wax's module, its types module, each checker, and wasmtime's version;  
- the limits, and the verdict.  

It is no certificate for others: a node that did not run the check believes whoever sends it. Tally's nodes each run it.  

## The statement for people  

No program can tell whether a law says what its reader means. The run therefore prints, for each law, the definitions  
it speaks of that are not wax's own, as source with their places, and each operator in it that is the sender's.  
A law over `fee(n) <= 5` shows `fee`, and if `<=` is the sender's, it says so.  

## What stays trusted  

- **From source to kernel term**: wax's reading and typing. A fault there makes both kernels check the wrong statement.  
- **From term to run**: that the program does what its kernel term says. The words that ask for identity broke exactly  
  this: both kernels would have agreed on the false law. Another such word would pass every check in this note.  
- **From source to wasm**: the compiler. The proof speaks of terms, the machine runs the module. What Lean has proven of  
  this step so far is in the ledger, [soundness](../../wax/proofs/soundness.md); it is a part, not the whole.  
- **wasmtime** and the machine below it.  
- **That one of the two kernels is right** about this proof. Wax's kernel and wean's share no file. wean's follows the  
  design of Lean's own on purpose, so those two count as one design built twice: the pair is wax's and one of them.  
- **The reader's own laws.**  

## A text, to the second kernel  

Wax's kernel knows a text as a word of its own: a type without cases, and two operations it computes where both texts are written  
out, joining and `==`. A second kernel would have to take all three on trust. So `wax/prove/text_bytes.wax` says what they are, in  
the lines the second kernel reads:  

- A text is its bytes: no byte, or a byte and the rest of the text. A byte is eight bits, each a `bool`.  
- Joining and `==` are defined byte by byte. The kernel finds their results itself, `"kitten" + "s"` too.  
- A text written out in the program is written as its bytes. No text of Lean's occurs, and no axiom.  

This is what a text is when the program runs: an array of bytes that nothing changes once it is made (a program that uses  
`types.text_writes` states no laws). Every text the machine holds is one of these lists, and each operation gives on the lists what  
the machine gives on the arrays. So whatever is provable of all such lists, by induction over the bytes too, holds of every text at  
run time. Eight bits, not a number, because a number could pass 255, and a law could then speak of a byte no text holds. The  
lists reach further than the machine at one end only: a list may be longer than memory. A law on all texts covers those too, which  
makes it stronger, and a program that reaches that length stops instead of giving a wrong text.  

The bytes need not be valid UTF-8, in the lists as in the machine: a text read from a file holds whatever the file held.  

## What the second kernel refuses  

It takes no axiom of wax's, so a law is refused, loudly, as soon as its statement or its proof names one of these:  

| What the law speaks of | Example | To the second kernel |  
|---|---|---|  
| numbers that are not whole | `float`, a class with a `float` in it | a type nothing is known of |  
| a letter by itself | `codepoint` | the same |  
| the machine's own numbers | `i64`, `i32`; `int` is no such number and passes | the same |  
| a value of any type | `any`, and `Node`, which holds one | the same |  
| what a text holds | `#name`, a letter at a place, upper case | a function without a meaning |  
| an item of a list by its place, and a search for a place | `xs#2`, `xs.last`, `3 in xs`; the count `#xs` and the sum pass | the same |  

What passes: whole numbers, `bool`, texts as wholes (joined, compared, held in a class, a list or a map), classes, enums, lists,  
optionals, maps, ranges, and functions given to a law.  

A refusal says "the second kernel does not take the laws for proven" and names the word. `wax proof` then fails.  

## The second kernel's files  

Two files in `second/` beside the seed, each pinned by its SHA-256 in `wax/extensions/native/second_kernel.wax`. The kernel is one  
file for every system. Its host is a program of its own for each, of wean's `host/host.c` and wasmtime's C library v51.0.2, linked  
whole, so that it needs nothing but the system's own libraries.  

| File | Size | Packed by gzip |  
|---|---|---|  
| the kernel, WebAssembly | 2.7 MB | 1.2 MB |  
| the host for a Mac with an Apple chip | 13 MB | 4.5 MB |  

A release for one system holds the kernel and that system's host. The kernel's machine code, 4.2 MB, is made on the reader's machine.  

The kernel, in a tree of wean at the commit named beside the pins: `scripts/wasm.sh build`, then `scripts/wasm.sh kernel --counted`.  

The host for Linux, in the same tree on a machine of that processor, in the image whose C library is 2.28, the oldest it then runs on:  

```bash
# x86_64:  LIBRARY=x86_64-linux  HASH=f3ba9833ebf8de262d21e1fa0c3ad584911d4525719d17c4ad912edf3efdfd72
#          IMAGE=quay.io/pypa/manylinux_2_28_x86_64@sha256:a68affc83eb85ea2d53c3ae9a72166148da53633b0a0e78b09b4ada08d958f5e
# aarch64: LIBRARY=aarch64-linux HASH=8862c10642ebab729ee64531c776f2002839d8851e6ff7079654ec4396562028
#          IMAGE=quay.io/pypa/manylinux_2_28_aarch64@sha256:daedec8eee37001857cff8e048a301ccb6b70ac8e3c7200b6c431a8748028e96
curl -fsSL https://github.com/bytecodealliance/wasmtime/releases/download/v51.0.2/wasmtime-v51.0.2-$LIBRARY-c-api.tar.xz -o wasmtime.tar.xz
echo "$HASH  wasmtime.tar.xz" | sha256sum -c
mkdir -p wasmtime && tar -xJf wasmtime.tar.xz -C wasmtime --strip-components=1
docker run --rm -v "$PWD:/wean" -w /wean $IMAGE cc -O2 -std=gnu2x -w -Iwasmtime/include host/host.c wasmtime/lib/libwasmtime.a \
  -lm -lpthread -ldl -static-libgcc -Wl,--gc-sections -s -o host
```

Its hash goes into `SECOND_HOST_HASHES` under the name `wax_system_target()` gives that system. These commands are written from the  
Mac's build and wean's own packaging and have not been run.  

## The order of the work  

1. The proof written out and checked again by wax's kernel alone, with the axioms refused: closes most of the table.  
2. The laws file with the reader's rules only.  
3. The counted limits, and the depth.  
4. The second kernel.  
5. The result, and the statement for people.  

Each attack above becomes a test of the reader's command as its part is built.  

## Measured  

Two small laws, `doubles` and `ordered`, written as Lean by wax and checked as text files of 780 and 470 KB, on an M2 Pro:  

| Second kernel | Processor time | Memory |  
|---|---|---|  
| wean's, in WebAssembly | 1.0 to 1.3 s | 490 MB |  
| Lean's own | 0.5 s | 67 MB |  

wean's kernel built to count, by wean's own measurement:  

| Proof | Steps | Time | Memory |  
|---|---|---|---|  
| `doubles` | 3.7 billion | 0.5 s | 15.5 MB |  
| a proof of 17 MB | 135 billion | 28 s | 104 MB |  

So two small laws fit Tally's 10 seconds and 1 GB, and a proof of 17 MB does not: the size of the proof file decides.  
The steps are the same on an Intel Linux and an ARM Mac, by wean's report. What a ledger's laws take is open. Instructions of the processor vary  
by about 10% from run to run and are no basis for a shared limit; counted WebAssembly steps are.  

## Not measured yet  

- How large a proof file is, and how long checking it takes beside finding it. Tally asks for 10 seconds and 1 GB.  
- How many instructions reading and typing the source takes: the types module alone may need most of the ten seconds.  
  If so, the reader keeps its own checked types module, made once on that machine.  
