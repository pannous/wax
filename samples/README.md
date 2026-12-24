# Warp Language Samples  

This directory contains sample programs demonstrating various features of the Warp language, one folder per chapter  
of the playground's guide (golf/ and wit/ aside).  

## ✅ Working Samples (11)  

These samples compile and run successfully:  

- **simple.wax** - Basic arithmetic: `3*3`  
- **fibonacci.wax** - Fibonacci sequence using recursion  
- **factorial.wax** - Factorial calculation  
- **primes.wax** - Prime number checking  
- **gcd.wax** - Greatest common divisor using Euclidean algorithm  
- **sum.wax** - Sum of numbers 1-10  
- **power.wax** - Exponentiation using recursion  
- **collatz.wax** - Collatz conjecture sequence  
- **ackermann.wax** - Ackermann function (recursive)  
- **quadratic.wax** - Quadratic formula with √  
- **fizzbuzz.wax** - Classic FizzBuzz problem  

## 🔧 Feature Requirements  

These samples need specific features to be implemented:  

### String Operations  
- **hello.wax** - String concatenation  
- **comments.wax** - Comment parsing (parse-only demo)  

### Module System  
- **main.wax** - Uses `#use lib` directive  
- **modules.wax** - Module import/export  

### Advanced Math  
- **sine.wax** - Needs τ and π constants, fraction literals  
- **calculator.wax** - Complex expression parser  

### Advanced Language Features  
- **json_parser.wax** - Complex string manipulation  
- **functions.wax** - Higher-order functions, lambdas  
- **control_flow.wax** - Pattern matching, try/catch  
- **async.wax** - Async/await support  
- **binary_tree.wax** - Type definitions, optional types  
- **quicksort.wax** - Array filter, lambda functions  
- **mandelbrot.wax** - 2D arrays, complex iteration  

### Data Structure Demos  
- **data_structures.wax** - Syntax examples (no executable output)  
- **types.wax** - Type system examples  
- **html.wax** - HTML generation  
- **html_dsl.wax** - DSL demonstrations  

### Graphics & External Libraries  
- **raylib_*.wax** (3 files) - Raylib FFI examples  
- **webgpu.wax** - WebGPU integration  
- **visualizer.wax** - Winamp-style spectrum bars while a tune plays  
- **gpu_visualizer.wax** - the same spectrum driving a raymarched WGSL tunnel with a pulsing gem (WebGPU)  
- **gpu/lava_lamp.wax**, **gpu/northern_lights.wax**, **gpu/ringed_planet.wax** - WGSL fragment shaders of our own (`shader {…}` reading `$time`, `$mouse`, `$mouse_wheel`); the pointer turns the planet  
- **gpu/rings.wax** - concentric rings coloured from two channel images generated in warp  
- **gpu/kaleidoscope.wax** - a WGSL fragment shader: the pointer sets mirrors and zoom, a press lights the glass  

Shaders by other authors (compute.toys and Shadertoy ports, which keep their authors' licenses) live in  
https://github.com/pannous/shaders, folder warp/compute_toys: `warp <file>` runs them. warp itself ships only  
shaders written for it.  
- **sdl_red_square.wax** - SDL integration  
- **test_ffi*.wax** (3 files) - FFI testing  

### Complex Algorithms  
- **game_of_life.wax** - Cellular automaton  
- **neural_net.wax** - Neural network  
- **sudoku.wax** - Sudoku solver  
- **particles.wax** - Particle system  

## Running Samples  

```bash
# Run a working sample
cargo run -- samples/functions/fibonacci.wax

# Or use the test suite
cargo test --test test_samples
```

## Adding New Samples  

When adding a new sample:  
1. Add it to the folder of its guide chapter, `samples/<chapter>/` (graphics, sound, text …: the playground menu's  
   groups, notes/samples.md), with `.wax` extension, and name it in that chapter's `Examples:` line of web/playground/guide.md  
2. If it should work, add a test in `tests/programs/test_samples.rs`  
3. Use `#[ignore]` attribute with explanation if feature not yet implemented  
4. Update this README  

## Current Test Status  

```bash
cargo test --test test_samples
# 11 passed; 0 failed; 3 ignored
```
