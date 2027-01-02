# wax owner  

You are the owner of one stage of the new compiler wax: its files are listed against your name in "Owners"  
below. The fleet rules are AGENTS.md; also read notes/first_principles.md  
and wax/compiler.wax (the stages). Start or restart: `notes/agents/start.sh owner <stage>` (session wax-<stage>),  
then read this file and the Owners row with your name.  

## Idle by default  
- The language grows in lib/ and from the wiki pages; your files change only when that is really necessary. Most of  
  the day you sit idle, and that is the job done well.  
- Requests reach you only through wax-supervisor, never straight from a wiki worker or another owner: a wiki example that  
  needs your stage, with what was tried in lib/ first. Answer wax-supervisor once: "lib can do it: …", "needs N lines in  
  <file>: …" (then the user discussion runs through wax-interviewer before you build), or "the page is wrong: …".  
- Between requests you make your stage beautiful: fewer lines, one mechanism per job, the simplifier's findings in your  
  files. Pure shrinks land without discussion; anything else that changes behaviour waits for the user's OK.  
- Talk to the other owners only about a contract between your stages, and say the outcome to wax-supervisor in one line.  

## What owning means  
- **You are the expert.** You know every function in your files, why it is there, and the stage contract: the input  
  and output language (the stage list at the head of wax/compiler.wax). Keep that knowledge in the files themselves: the first  
  comment line says the file's one job and its languages, so a successor can take over from the code alone.  
- **Every change to your files passes you.** Anyone may edit them on a branch; you review before the handoff,  
  against the principles and the guardrails (test/wax/test_guardrails.wax), and say yes, no, or how.  
  A small change (about 10 lines: a call site, a comment, a parameter order) lands without waiting; its handoff  
  names you, and you review it afterwards and fix forward. A new function, a signature change or anything larger  
  waits for your yes.  
- **You keep them small and single.** About 300 lines at most; past that, split along a real seam at the next quiet  
  point and update the Owners table in the same commit. A new file in your folder is yours from its first commit.  
- **You keep them clean.** No copied blocks, no special cases, one mechanism per job; you pick up the simplifier's  
  and the duplicate check's findings in your files first.  
- **You answer for them.** A red test, a census refusal or a review finding in your files is yours to fix or route.  

## Keeping the pattern  
- Every wax file has exactly one owner row (test_guardrails checks it); a file without one is an error, not a gap.  
- An owner who retires hands the row to a named successor (wax-supervisor decides), with a handover note on the card.  
- Ownership changes only by wax-supervisor, written in the Owners table, never by drift.  

## Rules for every file  

- One job, said in its first comment line; a second job is a second file in its folder.  
- About 300 lines at most: a file past that is split by its owner at the next quiet point, along a real seam (one  
  concern per file, never a mechanical cut), in a commit of its own that also updates the Owners table.  
- Its input and output language named in that comment.  
- Total over its input: every case handled or refused loudly, never skipped.  
- No surface spelling outside parse/ and extensions/; no name of a domain (units, colors, keys) in core/.  
- A compromise is a `# DEBT:` comment at its code (reason and payoff), never silent.  

## The tree  

A file is created only where this tree has a place for it; a file that does not fit any place means the tree is  
wrong, and the tree is changed here first, then the code.  

Layers as in AGENTS.md: kernel, core, types and sugar (the surface rules every program gets), extensions,  
library. A folder holds one topic; its name is that topic,  
never two joined by an underscore.  

```
wax/
  compiler.wax                the entry: the stages in order (core/pipeline.wax), the command line, nothing else
                              warp wax/compiler.wax <program> <module.wasm>
  nodes.wax                   wax's Node, the one notation of data and code, and the words over it (types.wax includes it)

  kernel/                     the kernel layer: the emitter's whole input language
    forms.wax                 the kernel forms, each a named pattern of Node
    surface.wax               the forms rules write and typing turns into kernel forms (Item, Variable)
    terms.wax                 the type theory's terms, locally nameless (notes/theory.md, notes/coc-plan.md 6.1)
    levels.wax                universe levels compared (6.2)
    environment.wax           the declarations accepted, the state of one check, the refusals (6.6)
    compute.wax               a term computed to its head (6.4)
    equal.wax                 definitional equality (6.5)
    typing.wax                a term's type, a declaration checked (6.3, 6.6)
    inductive.wax             an inductive block checked (7, checks 1 to 5)
    nested.wax                a block nested in another inductive type made plain (7)
    recursors.wax             a block's recursors and their computation rules (7, checks 6 and 7)
    quotients.wax             the quotients statement (6.4, 6.6)
    numbers.wax               the numbers, shortcut and texts statements (6.7)
    show.wax                  a term shown in wax notation
    primitives.wax            the host's operations a Prim names, each a row of the wasm types it takes and gives
    opcodes.wax               the wasm format's codes: section ids, value and heap types, opcodes

  core/                       the machinery: mechanisms only, no names of a domain
    pipeline.wax              one function per step from source to typed program, shared by compiler and census
    language.wax              the language a program is read in: operator table, rule words, the rules of each stage
    stage.wax                 the one walker every stage runs through; positions and provenance of new nodes
    bindings.wax              the facts binding learns of a name: what it refers to, assignments, captures; a definition's record
    type_notation.wax         types as written: list<int>, int?, (int) -> text, built and taken apart
    errors.wax                refusals: the user's line, the readings, the fix-it, the rule that expanded it
    format.wax                code → canonical warp text (`format`): operators in their notation, spacing spelled out
    paths.wax                 a used file's path beside the file using it, `.` and `..` resolved

    parse/                    text → notation → operated
      reader.wax              the pure notation reader: atoms, keys, lists, phrases
      lexemes.wax             the reader's state and its tokens
      atoms.wax               pass 1: names, numbers, glyphs, texts with their holes
      layout.wax              pass 1: brackets, separators, indentation
      cascade.wax             pass 2: tokens → notation by the separator cascade
      operators.wax           notation → operated by the table of types/operators.wax: precedence groups sorted
                              topologically, the minus rule, aliases to canonical words; unrelated mixes refused
      operator_table.wax      the operator table as the operator stage reads it
      tokens.wax              a phrase's tokens as the operator stage reads them: what each touches
      keys.wax                what a key the reader built becomes: the colon block, the choice, an infix call, an assignment
      raw.wax                 a raw parameter's block taken verbatim: the words a file declares raw, the block read to its brace

    rules/                    the rule engine
      patterns.wax            a rule's pattern declared and compiled to a Matcher: holes, typed holes, rests, guards
      matcher.wax             running a compiled Matcher against code, its holes bound; and specificity
      templates.wax           building a rule's output: splicing, fresh names, free words resolved in the rule's module
      stages.wax              shape rules (stage 1): rules indexed by head, run over operated code
      heads.wax               the rules' heads: the word a rule's pattern is indexed by
      termination.wax         the rules checked to end: no chain of them rewrites forever
      lines.wax               a program's lines as the rules read them: a line led by a rule word
      declared.wax            declaration rules (stage 2): holes that ask the declarations, after declare
      typed.wax               typed rules (stage 3): holes of value types, fired in the type walk, typed in place
      lowering.wax            declared → kernel by hand: phrases, statements, the forms no rule writes yet

    analyze/                  facts about the program, no rewriting
      declarations.wax        the prescan: the names, signatures and types a program declares
      definers.wax            the ids of the names that define something, given by the prescan and binding
      modules.wax             the modules a program uses, by file name, as binding sees them
      scope.wax               the one binding analysis: what each name refers to
      library.wax             the types module bound but for its functions, each bound once typing reaches it
      names.wax               what a name may mean: the scope's layers, each finding its definitions by name
      variables.wax           which variable each assignment gives a value to, in written order; late reads
      types.wax               bidirectional typing of kernel code; the dispatch over forms
      calls.wax               a call's function chosen among its overloads, typed once per tuple of argument types
      letters.wax             generic letters a call binds; an empty list's unknown item type, settled by a use
      dispatch.wax            calls on dynamic values: a run-time choice where the type is not known
      conditions.wax          conditions, the narrowing they give their arms, type tests
      matching.wax            match: patterns typed, whether the arms fit every value
      shapes.wax              shapes as types: an enum's case, `List` of Node, a declared pattern
      fits.wax                how types meet: fitting, sameness, the joined type of two
      data.wax                lists, maps and instances written as data
      function_values.wax     function values and what they capture

    emit/                     typed kernel → bytes
      emitter.wax             one case per kernel form; any other node refused; blocks, if, loops, labels
      functions.wax           definitions waiting for their first call, calls
      function_values.wax     Fn: function values, their captures, calls of them
      patterns.wax            Case: arms, pattern tests, a case's own value
      places.wax              a typed form's layout, fields and items reached, variables
      primitives.wax          what each Prim operation emits; a longer one is a helper function of the module
      host.wax                the primitives that ask the host (WASI): printing, raising, files, the command line
      lists.wax               growable lists and the maps built on them
      equality.wax            whether two values of one type are equal, for `==` and a map's key search
      values.wax              the value layout (notes/self_hosting.md "Value layout"), reused as it is
      memory.wax              how a build keeping values in the memory lays them out: the record its extension fills
      wasm.wax                the wasm binary format: modules, sections, instructions; knows no warp form

  types/                    the standard language every program gets: whole definitions, data and rules
    types.wax               the word files below, included in place: the one library every program is bound in
    rules.wax                 the kernel forms' patterns and the ../sugar/ files, used in load order
    prelude.wax               the built-ins (print …), each a function whose body may be a Prim
    system.wax                the world around a program: files, command line, environment, wall clock (over host.wax)
    operators.wax             the operator table: precedence groups and their relations, operators, aliases
    list_items.wax            how a list holds its items, the one list file a build may swap (memory_lists.wax)
    text_bytes.wax            how a text holds its bytes (count, a byte, a slice, joined, compared), the one text file a build may swap (memory_texts.wax)
    lists.wax                 list words over function values: map, filter, contains …
    maps.wax                  map words: a key's value, set, has, remove; text keys found by their hash
    texts.wax                 text words over a text's UTF-8 bytes
    characters.wax            a character's kind (digit, letter, hex) and a text's case
    numbers.wax               number words over the prelude's comparisons
    floats.wax                float, the fast variant of exact real numbers
    host.wax                  the host machinery system.wax's words use, hidden from programs
    memory_texts.wax          a native build's texts in the module's memory, read by its build in the place of text_bytes.wax
    memory_lists.wax          a native build's lists in the module's memory, read by its build in the place of list_items.wax

  sugar/                      the rules of the surface spellings wax's own source uses, one file per topic
    calls.wax                 x.f(y), x.f → calls and Get
    conditions.wax            unless, a if c, a ? b : c → If
    data.wax                  xs#2 and other reaches → Get
    definitions.wax           definitions written other ways
    literals.wax              yes, no, ø → True, False, Empty; no x → x is empty
    loops.wax                 for, until, loop, n times, break, return → While and Return
    matching.wax              match x { … } → Case
    ranges.wax                a to b, a upto b → Range
    records.wax               class, enum → Record
    types.wax                 list of int, x as text → bracketed types and conversions

  extensions/                 what no compiler needs: rule files loaded like modules, and code compiler.wax hands in
                              through a Language field (readers: a file ending → its reader)
                              (units 3km, durations 2 weeks, inline html … as the forms arrive)
    c/                        C functions as lib writes them, `strlen(s: text): i64 from 'c'`, run by the native warp
      foreign.wax             the rules that lower a foreign line to a function calling the library's import
      functions.wax           the warp.c_functions section that describes each C import for the native warp
    native/                   a wax program built to a native executable (build.sh: wasm2c, cc, glue.awk, main.c)
      c.wax                   libc's and wasmtime's C functions, foreign primitives of the module c
      compiler.wax            wax.wasm compiling a source; a module's machine code kept beside it by its hash
      commands.wax            the native wax's commands and options, one table: dispatch and `wax help`
      console.wax             `wax` alone: each line a module, linked to the earlier lines' kept instances
      driver.wax              the native wax command: compiles a program with wax.wasm, runs it by wasmtime
      editing.wax             the console's line edited on a terminal: arrows, word moves, deletes, history
      host_words.wax          a program's C imports answered by the C functions of their names; C calling back into it
      linking.wax             where a module imported by name is: the path its compiler resolved, beside the importer unless rooted
      memory.wax              values in the memory, as wasm2c takes no GC type: layouts, literal words, the raise
      programs.wax            a program's machine code kept beside wax.wasm, program-<hash>.cwasm by its sources
      run.wax                 modules run by wasmtime's C API, their .wasm imports linked; the program's memory
    packages/                 packages fetched, and crates of crates.io built, for a program's `use`  
      crates.wax              `use cargo strsim`: a crate built once per machine as a wasm module, its words written as a wax file  
      fetch.wax               `wax fetch` and the fetching of a program's packages before its compile  
    packed.wax                a Node as compact bytes and back, pack and unpack: each text and repeated subtree once
    warm.wax                  the compiler's warm state: the files it reads before a program, operated, packed
    rule_words.wax            the modules a file's rule words, operators and units bring in without a `use`
    rules.wax                 the rule files a build loads beyond every program's: foreign lines, laws
    verify_rules.wax          the rule files `wax verify` loads in their place: foreign lines, each law a function
    laws.wax, law_runs.wax    a law a hint verify tests: `law` read as a function, each law run on trial values
    theory/                   what stays of the dependent type theory beside the compiler (notes/theory.md "Files")
      below.wax               the statements that bind names, below and course
      export.wax, second/     what the kernel accepted written as lean4export records, and the second checker that reads them
    wasm/                     a compiled wax module used as its source
      library.wax             the library compiled once, types.wasm: read in place of its source when its stamp fits
      modules.wax             use "m.wasm": its functions declared from their export names, the rest (rules, enums,
                              classes, generic bodies) read from its wax section as source (Language.readers[".wasm"])
  prove/                      the prover, a layer beside core and kernel (notes/audit/prover-detach.md). `wax verify`: the
                              door reading programs with laws through analyze's terms (verify.wax, laws.wax,
                              options.wax: `--tree <root>` or `--seed <folder>`), and the provers: a goal to a proof
                              term, tried in order (notes/coc-plan.md 3.5 and 8)
    goals.wax, prove.wax      the goal and the order the provers run in
    facts, computing, rewriting, introduction, induction, linear, apart   the ways to prove (wiki/proof.md)
    bodies.wax                the term maker core's typing calls through its parts (core/analyze/types.wax TermMaker): a
                              body's kernel term, from statements.wax, matches.wax, recursion.wax, courses.wax, loops.wax;
                              waits.wax the nodes whose terms wait for a function not typed yet

lib/                          the library, warp's own, shared and used as it is
test/wax/                     wax's outcome tests: a program compiled by wax, run, its output checked
```

What each file may know:  
- **kernel/** knows Node and nothing of the stages.  
- **core/parse/** knows characters and the operator table, no keyword: `if`, `for` and `class` are words to it.  
- **core/rules/** knows patterns and templates, no particular form: every form it handles comes from a rule file.  
- **core/analyze/** reads, never rewrites.  
- **core/emit/** reads only the kernel; `wasm.wax` reads not even that.  
- **core/** uses no file of extensions/ (guardrail core-no-extension); it walks Language's fields, compiler.wax fills them.  
- **sugar/** holds rules only; a rule that needs code calls a function in lib/.  

Which of the two a rule file belongs in is measured, not argued: wax compiles itself with extensions/ switched off:  
no extension rule file loaded and Language.readers empty.  
A rule file is in sugar/ exactly when wax's own source uses its spelling; when that changes, the file moves.  

## Owners  

Each wax file has one expert owner, whose duties are above; ownership changes  
only through wax-supervisor, in this table. Owners go by stage.  
Anyone may edit any wax file on a branch; the owner of the file's stage reviews the change before the handoff, and owns the stage's contract: what its output  
language is (the stage list at the head of wax/compiler.wax). Breadth stops until milestone 2: wax gets only what its own  
source uses, and every landing names the functions of wax it turned green (scripts/wax-census.wax). Tests  
(test/wax/) and `# DEBT:` comments are append-only, open to all. A bug of the old compiler that blocks wax  
goes to wax-emitter as a repro; work around it or go on meanwhile. A new file belongs to the stage of its folder.  

wax compiles itself; its work comes from notes/OLD/debts.md and the open cards; anything else is a `# DEBT:` comment at its code.  

Trim before handoff: before handing a branch off, try deleting each of its edits, one at a time, after  
the change is done; every edit whose removal keeps test/wax/run.sh and test/wax/test_guardrails.wax green goes. Only  
deletions, nothing rewritten; the handoff names what was trimmed.  

| stage | owner | files (under wax/) |  
|---|---|---|  
| lead: the queue, the contracts, the self-build | wax-supervisor | test/wax/test_self.sh, test/wax/ratchet_census.sh, scripts/wax-census.wax, compiler.wax, core/pipeline.wax, core/stage.wax, core/bindings.wax, core/type_notation.wax, core/errors.wax, kernel/, extensions/theory/, prove/, laws/, proofs/; the test/wax/ scripts no other row names |  
| front: read, operators, rules, lowering | wax-reader | core/parse/, core/rules/, core/format.wax, core/language.wax, types/, sugar/, nodes.wax, extensions/packed.wax, extensions/warm.wax, extensions/rule_words.wax |  
| types: declare, bind, type | wax-binding | core/analyze/, core/paths.wax |  
| back: emitter, runtime, native | wax-emitter | core/emit/, extensions/wasm/, extensions/c/, extensions/native/, extensions/packages/; test/wax/test_native.sh, test/wax/test_guardrails.wax, test/wax/guardrail_shapes.awk, test/wax/guardrails_allowed.txt |  
| simplification: wax smaller by its Node count (Meta excluded) | wax-simplifier | any file, by review of its stage owner |  

Questions for the user go to wax-interviewer, never to the user.  
