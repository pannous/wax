# Certificates  

Once we have a [[proof]] for a theorem (building on axioms), we never have to prove that theorem again because we write the result into a certificate, unless any of the assumptions or used types change, then we need to generate/check parts of the proof again. If a corollary or law uses identical types and assumptions, the certificate will be accepted immediately without reproving.  

A certificate says: *this statement was checked, it need not be proven again*. It need not carry the proof.  

## What it holds for  

A certificate names its statement by a digest of everything the statement means: its types, the functions it calls and  
the axioms it uses, by their content. So it holds  

- for the same statement in any program, whatever the file or the words around it,  
- until one of the definitions below it changes. Then that proof alone is searched again.  

A [[law]] of the same name about other definitions has another digest: a false law cannot borrow the certificate of a true one.  

## Wax's own certificates  

```bash
wax verify app.wax           # proves the laws and writes a certificate for each proof it had to find
wax verify app.wax           # again: takes them from the certificates
wax verify --again app.wax   # trusts none: proves everything anew
```

Wax comes with the certificates of its own types and libraries, signed by Wax's key.  

## Certificates from Lean and wean  

A law that Wax cannot prove itself can be proven in [Lean](https://lean-lang.org), or in  
[wean](https://github.com/pannous/wean), a Lean 4 compatible prover built on Wax. The answer comes back as a certificate.  

The example is a classic of number theory: √2 is not a fraction, for no square is twice another square.  

```wax
squared(n: nat): nat := n * n
law root_two(a: nat, b: nat): squared(a + 1) != 2 * squared(b + 1)
```

**1. Export the question.** Wax tests this law but finds no proof. It writes the law as a Lean theorem, with  
everything the law is built on:  

```bash
wax verify --lean root.lean --questions root.wax   # root_two: Tested
```

In `root.lean` the open law is a theorem named by its digest, `«question 1f30e608…»`, with `sorry` for its proof.  

**2. Prove it.** Lean or wean fills in the proof, by its tactics or by a proof you write with Lean's library. The  
checker writes one record for each question it answered into `root.jsonl`:  

```json
{"format": 2, "question": "1f30e608…", "axioms": ["propext"], "uses": [], "checkers": ["wean", "lean"]}
```

**3. Sign it.** The signature `root.jsonl.sig` says who vouches for the check. wean signs what both wean and Lean accepted.  

**4. Import it.**  

```bash
wax verify --answers root.jsonl root.wax   # root_two: Proved, rests on wean, lean, Classical.choice
```

Now the law counts as proven, and other laws can build on it. Every verdict that uses it names the checkers.  

## Whom you trust  

| certificate | who vouches |  
|---|---|  
| none, `wax verify --again` | nobody: Wax's kernel checks the proof here |  
| signed by Wax or wean | the holder of the private key |  
| signed with the public test key | anyone of good will; the report says so |  

An imported certificate is taken only if  

- its signature holds for a key Wax knows, and no byte has changed,  
- its question is one that this program asks,  
- its proof rests on no axioms but Lean's own: `propext`, `Quot.sound` and `Classical.choice`.  

A proof that needed `Classical.choice` says so in the verdict, and a program with `use constructive` refuses it.  
A refused certificate is named with the reason, and the law stays open.  

## The other direction  

`wax verify --lean out.lean app.wax` also writes the proofs Wax found. `lean out.lean` checks them again with nothing  
of Wax: a second opinion, see [[proof]].  
