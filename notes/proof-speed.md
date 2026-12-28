# Proofs that make a built program faster  

A program built with proofs keeps its exact results and loses the checks it provably does not need.  

**In short.** The mechanism exists: a proved condition already replaces its call. Ints and list items can use it, for about 45 lines in core, kernel and types together. It clears tight loops over a list or a bounded count. In the three real samples counted below it clears 0 of 20 hot checks, because their loops write lists or take values with no known bound. Recommended: step 1 alone, because the wiki promises it; the later steps only when a real program gains from them.  

## Where the time goes  

| Program | exact | `wax fast` |  
|---|---|---|  
| sum.wax, native | 7.7 G | 1.2 G |  
| sum.wax, module | 15.9 G | 4.4 G |  
| reads.wax, native | 9.9 G | 1.1 G |  
| reads.wax, module | 19.0 G | 9.0 G |  

(instructions, 10^8 rounds each)  

`wax fast` drops only the int checks. It keeps wax's count check on every list item and the array's own check. So both list checks together fit in the 11 native instructions a round of fast reads.wax takes, and nearly all of the difference is int checks, those inside the item read included: the test for a negative index, the step from index to position, and the step back.  

## 1. Ints  

An int below 2^62 in size is a plain machine word, a larger one a handle to a big int. Each `+`, `*` and `<` therefore tests its operands, and mostly its result. The emitter drops the tests where the code shows few enough bits (`guards_hold`, core/emit/primitives.wax), but a variable a loop adds to has no such bound: `n += 1` depends on `n`.  

A proof can use the loop's condition: `n <= limit` with `limit < 2^31` clears four of the five checks of sum.wax: the comparison, `n * n`, the remainder and `n + 1`. The fifth, `sum += …`, stays: it needs "after k rounds the sum is at most 6 k", and the prover finds no such relation between two variables.  

**Unknown start.** One check before the loop can choose. The plain way needs no compiler change: a second definition `total(limit: int where it < 2^31)` beside `total(limit: int)`; the call checks once. Doing this automatically means emitting the loop twice, so its code doubles; copying only the outermost loop keeps a nest at twice, not four times. A user who knows the range can also write `i64`, which has no checks at all.  

## 2. List items  

The wiki says it already (subtype.md): `xs[i]` with an `i` of type `index(xs)` needs no check. The read still makes one. With `0 <= i < #xs` proved, the sign test, both steps and the count check go. The same proof bounds `i`: a list holds fewer than 2^32 items, so `i + 1` is a small int too. In reads.wax everything goes but `sum += xs[i]`, whose items can be any int. A write also asks whether the list is shared; that stays.  

**The array's own check stays.** wasm requires it, and wasmtime offers no way round it. wasm2c-gc is our build, so a mark is possible, but it is not worth trusting: it saves a few instructions, and a fault in the prover or emitter would silently damage memory instead of stopping the program.  

## 3. How the fact travels  

One mechanism, the one conditions use:  

1. Typing files an obligation for the call, with what is known there (`obliged`, core/analyze/dispatch.wax).  
2. The prover answers it, only in a build that proves.  
3. The call becomes its settled form (`settled_value`, core/analyze/types.wax).  

An int row's tests and a list item's range become two more obligations. The settled form is the machine instruction, or the read without a check. No fact reaches the emitter: it sees an ordinary call. The fast form is taken only when proved and never tested for at run time, else an ordinary build would get slower.  

**What is trusted.** The kernel checks the proof. Beyond it, trust covers three things: that the settled form is put in only for its own obligation, that each machine row equals its int row where its tests hold (one stated law per row, kernel/counting.wax), and that a list holds fewer than 2^32 items. The emitter relies on the second and third already.  

## 4. How a user asks  

Nothing new is needed. `wax build` already runs the proof check, for a module and for a native program, and leaves out the run check of each condition it proved (`wasm_built`, extensions/native/driver.wax). `-g` skips it, and a program the check cannot build is compiled plainly. `wax proved` also refuses what stays unproved. Running a program with `wax app.wax` proves nothing. So the native numbers of a `wax build` include today's proofs, and an ordinary *build* does run the prover; if it should not, that is a separate decision.  

## 5. What real samples would gain  

Counted by reading the code, not by running it.  

| Sample | Hot checks | Go | Why |  
|---|---|---|---|  
| graphics/make_image.wax, each pixel | 8: `%`, `÷`, two `-`, two `^`, `+`, `<` | 0 | the pixel function is called through a value, so `x` and `y` are any int |  
| text/levenshtein.wax, inner round | 8: three list reads, two text reads, three `+` | 0 | the loop grows and replaces its lists; items have no known bound |  
| lists/sieve.wax, crossing out | 4: `<=`, the write's place and count, `+` | 0 | the prover reads no loop that writes a list item |  

Hardly any would go. Sieve is the one within reach: once the prover knows that writing an item keeps the count, all four follow from `j <= limit` and `#is_prime == limit + 1`. Other samples gain nothing: fluid_25d.wax computes on the GPU, ascii_raytracer.wax in floats, and collatz.wax needs its checks, since its values have no bound.  

## 6. Steps  

Lines are estimates.  

| Step | Core and kernel | Elsewhere | Clears |  
|---|---|---|---|  
| 1. list items: the read and write without a check, settled by `index(xs)` and `position(xs)` | 12 | 4 in types | the item's part of reads.wax |  
| 2. int rows: their tests as obligations, one law per row | 30 | – | the counters of reads.wax; four of five in sum.wax with a bounded limit |  
| 3. writing an item keeps the list's count | 0 | 25 in prove | sieve |  
| 4. a loop emitted twice behind one check | 40 | – | sum.wax with any limit |  

Step 1 makes the wiki true. Steps 2 and 3 belong together, as only both reach a real sample. Step 4 is not worth its size while the second definition of section 1 does the same.  

## Proven laws as rewrites  

A proven equation can also replace code: `xs.map(f).map(g)` by one map over `g(f(x))`, or a slow definition by a fast one proved equal. This gains more than dropped checks, since it removes whole lists and whole loops. The law is the proof and a rewrite rule can carry it. Three things need deciding: which side is the faster (the author marks it, the compiler does not guess), that the functions have no effects, since two maps print in another order than one, and that the rewrite runs only in a build that proves. It builds on none of the steps above.  
