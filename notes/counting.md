# Counting what a compile costs  

Two compilers are compared on one fixed source. Each compiling its own source mixes two things: what the compiler costs and how far the source grew.  

```bash
mkdir -p probes/source/first                                    # the fixed source, the same for every compiler compared
git archive 3cc068c wax | tar -x --strip-components 1 -C probes/source/first
git archive 3cc068c lib | tar -x -C probes/source/first
cp <compiler folder>/warm.packed <compiler folder>/types.wasm probes/source/first/   # once, from one compiler: the source embeds both
scripts/job-slot.sh --measure /usr/bin/time -lp wax --heap-mb 4096 <compiler folder>/wax1.wasm probes/source/first/compiler.wax probes/out.wasm --stage-costs
```

- The count is the line `instructions retired`; `--stage-costs` splits it by stage.  
- The first run of a compiler with a new `--heap-mb` or another native wax makes its machine code, about 54 G: the line `start` holds it, 0.3 G once it is kept. The count compared is the second run's.  
- Beside it, in brackets, goes `involuntary context switches`, `<count> (<switches>)`. A quiet run has 40,000 to 60,000. Above 100,000 the count is inflated (535,000 gave 6 % more) and the run is repeated.  
- A whole compile ends with `probes/out.wasm` written and every stage listed. One of about 170 G stopped early: read what it said.  
- Two runs of one compiler differ by 1 to 2 %. A smaller difference is shown by a profile of the function, not by the total.  
- A compiler stands beside its own types module and kernel: the folder `test/wax/compile.sh` builds, `wax1.wasm` in it.  
- The folders of the compilers have names of one length: the paths are part of what is compiled.  
- Collections of the heap are about a sixth of a compile, and each counts to the stage it interrupts. From build to build they fall elsewhere, which moves a line by several G, and the total too where one more or less runs. A difference of up to 12 G that stands in `compile` alone says nothing about a change that does not touch it.  
