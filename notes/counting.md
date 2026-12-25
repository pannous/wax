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
- Beside it, in brackets, goes `involuntary context switches`, `<count> (<switches>)`. A quiet run has 40,000 to 60,000. Above 100,000 the count is inflated (535,000 gave 6 % more) and the run is repeated.  
- A whole compile ends with `probes/out.wasm` written and every stage listed. One of about 170 G stopped early: read what it said.  
- Two runs of one compiler differ by 1 to 2 %. A smaller difference is shown by a profile of the function, not by the total.  
- A compiler stands beside its own types module and kernel: the folder `test/wax/compile.sh` builds, `wax1.wasm` in it.  
- The folders of the compilers have names of one length: the paths are part of what is compiled.  
- A collection of the heap falls into another stage or function from build to build, which moves about 3 G between single lines of a profile while the total stays.  
