# goals  

[[Wax]] unifies data and code like lisp, adding nested maps (trees) and natural [[syntax]].  

Wax is made for programming by voice while staying mathematically sound:  
- data and code are one notation;  
- programs compile to small wasm, and the compiler is written in wax and compiles itself to wasm;  
- it is self-contained, with batteries included: modules, wasm components ([[wit]]) and C libraries come in with `use`;  
- programs read like English where that helps, and like mathematics where that helps.  

Non-goals: being a systems language, being 100% safe beyond what wasm guarantees, and producing optimal wasm  
(wax's output can still be optimized by wasm-opt).  

<!-- the older status checklist:  
### achieved goals  

☑ be self-contained and dependency free  
☑ compile simple programs to minimal wasm  
☑ produce runtime-free wasm for simple programs  
☑ small (<200kb) runtime for complex programs  
✔️ batteries included  

### partially achieved  
☑ easy import of other code and modules (builtin wit reader and wasm linker)  
☑ small (<200kb) wasp compiler running in wasm, dependency free ( reintroduced linker adds 2MB std::… )  
☐ universal [[serialization]]  
☐ REPL console (todo: [[serialize]] state between re-compilations)  
☐ use the [[wit]] component model as native first class citizen  

### open goals  

☐ reuse ALL rust crates for native libraries, as default lookup path (needs semi-stable rust abi).  
☐ minimal rust parser to read .rs files as headers (ignore all implementation).  
☐ many [[todo]]s  
☐ many concepts specified here still need implementation  
☐ be self-hosted later on (even though the wasp compiler runs in wasm, it's currently written in c(++))  
☐ is_declared [DWARF](https://yurydelendik.github.io/webassembly-dwarf/) sections (or file)  
for [debugging](https://web.dev/ps-on-the-web/)  
☐ adhere to wasm smart contract standards  


### non-goals  

𐄂 be a systems language  
𐄂 be 100% safe (relying on wasm safety instead of letting developers jump through hoops like [[rust]])  
𐄂 produce optimal wasm (while wasp programs are small, they can still be optimized via wasm-opt and wasm-gc!)  
𐄂 being self-hosted early on (even though the wasp compiler runs in wasm, it's currently written in c(++))  
𐄂 builtin stable c/cpp FFI outside of [[wit]]. stable c abi is … non-existent. Use rust / wit / custom ffi package.  
-->  
