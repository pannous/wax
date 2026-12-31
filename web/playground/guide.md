# The wax guide  

Learn Wax one small step at a time. Press **try ▶** to run a snippet, then change it.  

# Basics  

## Hello, world  

A program tells the computer what to do. The simplest program is just a value.  

```wax => "Hello, 🌍"
"Hello, \:world"
```

`print` shows a line of text.  

```wax
print "Hi"
```
```printed
Hi
```

A program can have many lines. The last one is the result.  

```wax => 3
print "Hi"
3
```
```printed
Hi
```

A comment is a note for people. The computer skips it.  

```wax => 3
3 // a note
```

Wax is great for calculations  
```wax => 1.0471975511965976
9 / 3       # a normal division 
10 / 3     # division resulting in a fraction 
10 ÷ 3    # a rounded integer division 
π / 3       # either a float or an exact real number, depending on application 
```


Examples: hello; samples: comments, sample, natural, phrases  

## Variables  

A variable is a name for a value, so you can use it again.  

```wax => 6
x = 2 * 3
x
```

Use the name in a calculation.  

```wax => 4
x = 3
x + 1
```

Give it a new value any time.  

```wax => 2
x = 1
x = 2
x
```

`+=` adds to it.  

```wax => 4
x = 3
x += 1
x
```

Some names, like `pi`, are constants. They never change.  

Examples: constants, "changing variables", "counting up and down", "typed variables", let, swap  

## Truth  

Some questions have a yes-or-no answer.  

```wax => yes
3 > 2
```

`==` asks "equal?".  

```wax => no
2 == 3
```

### Logic  

`and` is yes only if both are yes.  

```wax => no
yes and no
```

`not` turns yes into no.  

```wax => no
not yes
```

## Conditions  

A condition lets the program choose what to do.  

`if` runs code only when something is true.  

```wax
if 3 > 2 : print "yes"
```
```printed
yes
```

`else` says what to do otherwise.  

```wax => "no"
if 1 > 2 then "yes" else "no"
```

Check several things one after another.  

```wax => "medium"
x = 5
if x > 9 then "big" else if x > 3 then "medium" else "small"
```

`now` is the clock, so the answer depends on when you run it.  

```wax
if now.hour < 12 then "morning" else "later"
```

Braces hold several lines.  

```wax
if 3 > 2 {
	print "yes"
	print "sure"
}
```
```printed
yes
sure
```

Examples: conditions; samples: control_flow, fizzbuzz  

## Loops  

A loop repeats work, so you write it only once.  

Do something repeatedly:  
```wax
3 times { print("hi") }
```

`for` runs once for each number:  

```wax
for i in 1 to 3 { print i }
```
```printed
1
2
3
```

Or once for each item of a list.  

```wax
for fruit in ["apple" "pear"] { print fruit }
```
```printed
apple
pear
```

`while` repeats as long as something is true.  

```wax => 3
n = 0
while n < 3 { n += 1 }
n
```

Examples: loops; samples: fizzbuzz, sieve, mandelbrot, game_of_life, life_idiomatic, iterators, life_kotlin_ranges  

## Functions  

A function is a recipe with a name: write it once, use it often.  

```wax => 9
def square(x) { x * x }
square(3)
```

Parentheses are optional  

```wax => 9
def square(x) { x * x }
square 3
```

A function can take several inputs.  

```wax => 5
def plus(a, b) { a + b }
plus(2, 3)
```

`:=` is a shortcut. The input is called `it`.  

```wax => 42
twice := it * 2
twice 21
```

Pick a fresh name: type names like `double` and keywords like `fun` are taken.  

A function reads the variables around it, but changing one needs `global`.  

```wax => 2
score = 1
def bump() { global score; score += 1 }
bump()
score
```

A function can call itself. The Fibonacci sequence starts with 0 and 1; every later number is the sum of the two  
before it. Its first ten numbers are 0, 1, 1, 2, 3, 5, 8, 13, 21, and 34.  

```wax => 55
def fib(n: int) as int { if n < 2 then n else fib(n - 1) + fib(n - 2) }
fib(10)
```

### Wax reads wax  

wax's compiler is itself a wax program, and `parse` lends any program its parser: code becomes a tree to take apart.  

```wax => 14
use code
evaluate(n) as int := match n {
	data($a + $b) => evaluate(a) + evaluate(b)
	data($a * $b) => evaluate(a) * evaluate(b)
	_ => int(text(n))
}
evaluate(parse("2 + 3 * 4"))
```

Examples: functions, arguments, "polyglot calls"; samples: functions, fibonacci, ackermann, queens, queens_idiomatic, sudoku, block_arguments, y_combinator, code_as_data, warp_reads_warp, list_overloads  

## Closures  

Closures are anonymous functions, tiny ad-hoc pieces of code without a name, very useful in the comparisons:  
```wax => [8, 5, 3, 2, 1]
sort([8 3 1 5 2], (a, b) => a > b)
```

(Much shorter than `def compare_elements(a,b){return a<b}`)  

A closure is a function that remembers the values around it.  

```wax => 7
def adder(k) { x => x + k }
add3 = adder(3)
add3(4)
```

Examples: closures  

## Errors  

Things go wrong sometimes. In wax an error is a value that says what happened.  

```wax => divide by zero
1 ÷ 0
```

`raise` makes your own error.  

```wax => boom
raise "boom"
```

A function can also hand an error back as its value. The caller keeps it in an optional place (`number?`) and asks  
`failed`: no try, no catch. In a plain variable the error stops the program, as a raised one does.  

```wax => negative number!
f(x) := if x < 0 then error "negative number!" else x
r: number? = f(-1) # question mark means the result can be absent or failed.
if not r failed then "all positive" else r
```

A raised error stops the program, even inside `r = 10/0`. A bare `try` keeps it as the value instead, so `failed` works  
the same way.  

```wax => 1
r = try 10/0
if r failed then 1 else 2
```

When a line could mean two things, wax asks which one you meant.  

Some lines work but look like a slip. Then wax prints a warning and goes on. `use strict` at the top of a program  
makes warnings stop it, as errors do.  

Examples: "welcoming errors", ambiguity; samples: try_catch, try_else, parse_number, raise_error, assertions, try_failed_json, errors  

## Modules  

A module is a ready-made toolbox. `use` opens it.  

```wax => 6
use math
gcd(12, 18)
```

Examples: "C libraries"; samples: lib, square, main, test_ffi, test_ffi_comprehensive, test_ffi_extended, modules, javascript, agent, csv_report, config_patch, slug_paths, free_slots, ask_claude, packages, c_lines, python_modules, numpy_matrix, rust_crates, regex_and_sha2  

# Numbers  

## Numbers  

wax works like a calculator.  

```wax => 3
1 + 2
```

Parentheses go first.  

```wax => 8
2 * (3 + 1)
```

`/` divides.  

```wax => 2.5
10 / 4
```

`mod` gives the remainder.  

```wax => 1
7 mod 2
```

`^` raises to a power. Whole numbers never get too big.  

```wax => 1267650600228229401496703205376
2 ^ 100
```

Decimals like 0.1 are exact too:  

```wax => 0.3
0.1 + 0.2
```

Where speed matters, ask for a `float`, what the computer's chip calculates with: quick, but rounded.  

```wax => 0.30000000000000004
x: float = 0.1
x + 0.2
```

So compare floats with `≈`, not `==`.  

```wax => yes
x: float = 0.1
x + 0.2 ≈ 0.3
```

Examples: numbers; samples: simple, factorial, power, gcd, collatz, quadratic, sum, sin, sine, bits  

## Exact numbers  

With `use reals` nothing is rounded, ever: fractions stay fractions.  

```wax => 1/2
use reals
1/3 + 1/6
```

Roots stay roots. The square root of 2, squared, is exactly 2.  

```wax => 2
use reals
√2 * √2
```

wax simplifies them as you would on paper.  

```wax => 5 + 2√6
use reals
(√2 + √3)^2
```

`==` is decided, not guessed. The golden ratio, squared, is itself plus 1:  

```wax => yes
use reals
φ = (1 + √5) / 2
φ^2 == φ + 1
```

π and ℯ are exact too.  

```wax => 2π + ℯ
use reals
π * 2 + ℯ
```

```wax => [0, -1]
use reals
[sin(π), cos(π)]
```

Ask for as many digits as you like.  

```wax => "3.1415926535897932384626433832795028841971693993751"
use reals
digits(π, 50)
```

Is √2 a fraction (ℚ is the set of all fractions)?  

```wax => no
use reals
√2 ∈ ℚ
```

Examples: ; samples: hyperreals  

## Units  

Numbers can have units.  

```wax => 150min
use units
2h + 30min
```

A distance divided by a time is a speed.  

```wax => 50km/h
use units
100km / 2h
```

`in` shows a quantity in another unit.  

```wax => 1.5h
use units
90min in h
```

Adding meters to seconds is an error, not a wrong number.  

```wax => "that makes no sense"
use units
try text(3m + 2s) else "that makes no sense"
```

Examples: ; samples: measurements, units_dynamic, dates  

## Complex numbers  

`ⅈ` is the imaginary unit, √-1.  

```wax => -1
use complex
ⅈ * ⅈ
```

```wax => -5+10i
use complex
(3 + 4ⅈ) * (1 + 2ⅈ)
```

Examples: ; samples: complex_numbers, complex_roots  

# Text  

## Text  

Text is anything in quotes: a word, a name, a sentence.  

```wax => "hello"
"hello"
```

`+` joins texts.  

```wax => "abcd"
"ab" + "cd"
```

`.length` counts the letters.  

```wax => 5
"wow🤞🏽".length
```

`${…}` puts a value inside a text.  

```wax => "1 + 1 = 2"
"1 + 1 = ${1 + 1}"
```

Examples: text; samples: levenshtein, palindrome, word_count, sort_words, word_lengths, replace_word, find_text, levenshtein_idiomatic, calculator, regexes, uniscript_text  

# Data  

## Lists  

A list keeps several values in order, like a shopping list.  

```wax => [1, 2, 3]
[1 2 3]
```

`#` counts the items.  

```wax => 2
friends = ["Alf", "Bob"]
#friends # the number of friends
```

Until we know what a person is, we can write these guys either as texts, in quotes as above, or as raw data:  
`data` keeps the names as they are written, unquoted and not evaluated.  

```wax => [Alf, Bob]
friends = data [Alf, Bob]
friends
```

`#1` is the first item.  

```wax => "apple"
["apple" "pear"]#1
```

`sum` adds them up.  

```wax => 6
sum [1 2 3]
```

`sort` puts them in order.  

```wax => [1, 2, 3]
sort [3 1 2]
```

`+=` adds items.  

```wax => [1, 2, 3]
xs = [1 2]
xs += [3]
xs
```

Make a new list from another one.  

```wax => [1, 4, 9, 16]
[x² for x in [1 2 3 4]]
```

With a function, `square [1 2 3 4]` does the same: see "Whole lists at once" below.  

`where` keeps only some items.  

```wax => [3, 4]
[1 2 3 4] where it > 2
```

`sort` orders the items by its value which may be dynamically computed  

```wax => ["fig", "kiwi", "banana"]
["banana" "fig" "kiwi"].sort(by: it => it.length)
```

### Whole lists at once  

A function for one number also works on a whole list.  

```wax => [1, 4, 9]
square := it * it
square [1 2 3]
```

`map` spells the same out, handy for a function written in place.  

```wax => [2, 4, 6]
[1 2 3].map(x => x * 2)
```

Also see [[#Closures]] and [[#GPU]] below.  

Examples: lists, "mapping lists", "lazy ranges"; samples: sorting, quicksort, primes, sieve, sorting_idiomatic, dot, typed_lists  

## Objects  

An object keeps values that belong together, each with a name, like a contact card.  

```wax => {name: "Ada", age: 36}
{name: "Ada", age: 36}
```

A dot reads one value.  

```wax => "Ada"
ada = {name: "Ada"}
ada.name
```

Change it like a variable.  

```wax => 37
ada = {age: 36}
ada.age += 1
ada.age
```

Examples: data; samples: data_structures, json_parser, binary_tree, dijkstra, references, disjoint_groups, ring_log, sorted_leaderboard  

## Matching  

`match` picks the first case that fits the value. `other` takes the rest.  

```wax => "teen"
age = 15
match age { 0 to 12 => "child"; 13 to 19 => "teen"; other => "adult" }
```

A case can list several values, or name a type. Here `day` is today's weekday, from 1 for Monday to 7 for Sunday.  

```wax
day = today.weekday
match day { 6 | 7 => "weekend"; other => "workday" }
```

A case can also describe the shape of a list or a map, and name its parts.  

```wax => 3
match [1, 2] { [a, b] => a + b; other => 0 }
```

Patterns reach into data nested at any depth: `find` collects every match, here the `src` of each image.  

```wax => ["logo.png", "cat.jpg"]
page = {logo: {type: "image", src: "logo.png"}, body: [{type: "text"}, {type: "image", src: "cat.jpg"}]}
page find {type: "image", src}
```

Examples: matching; samples: matching, tree_patterns, code_templates, pattern_clauses, pattern_values, text_patterns  

## Types and classes  

Every value has a type: a number, a text, a list...  

```wax => int
type(3)
```

`is` checks the type.  

```wax => yes
"3" is text
```

`as` converts to another type.  

```wax => 3
"3" as int
```

A class is a blueprint for objects.  

```wax => 1
class Point { x: int, y: int }
Point{x: 1, y: 2}.x
```

Examples: classes, properties; samples: types, polymorphism, dispatch, reflection, return_polymorphism, return_polymorphism2  

## Data and storage  

A program forgets its variables when it ends. `stored` keeps one: run this twice and it counts on. The `default` is  
only the first run's value.  

```wax
stored visits default 0
visits += 1
visits
```

`local` is a small store of named values, kept in the browser.  

```wax => "Ada"
use storage
local["name"] = "Ada"
local["name"]
```

`database` holds more: in the browser in IndexedDB, on your computer in a SQLite file beside the program.  

```wax => 42
use storage
database["score"] = 42
database["score"]
```

A stored list of a class is a table. `add` saves a row, `where` finds rows.  

```wax => "Bo"
use storage
class Person{name: text; age: int}
stored people: [Person]
people.add(Person("Bo", 30))
(people where it.age > 18)#1.name
```

A row is an ordinary object: change a field (`bo.age += 1`) and the table changes with it, no save needed.  

Files are written and read by name. In the browser they are kept in the browser's storage, so they are still there after a reload.  

```wax => "milk"
write ./shopping.txt "milk"
read ./shopping.txt
```

JSON(5) from elsewhere becomes wax data.  

```wax => 36
use json
parse('{"age": 36}')["age"]
```

Examples: data; samples: orm, orm_transaction, orm_units, todo_app, json_parser, store  

# Events and tasks  

## Values that follow  

Like a spreadsheet cell, a value can follow other values.  

`=` copies a value once.  

```wax => 6
x = 3
y = x * 2
x = 4
y
```

`:=` keeps following.  

```wax => 8
x = 3
y := x * 2
x = 4
y
```

`whenever` runs code each time something becomes true.  

```wax
x = 1
whenever x > 2 { print "big" }
x = 3
```
```printed
big
3
```

Examples: "derived values", signals, listeners, "signals in lists"; samples: signal_fields  

## Events and timers  

An event is something that happens: a click, a key, a tick of a clock.  

`on` says what to do when it happens. `emit` makes it happen.  

```wax
on ping { print "pong" }
emit ping
print "sent"
```
```printed
pong
sent
```

Examples: "emit and on", events, timers, animation, mouse, "game of life", "on exit"; samples: effects, arrow_keys, ticks  

## Tasks and channels  

Tasks do several things at the same time.  
```wax
go {
	sleep(100ms)
	print "I'm late;)"
}
print("first!")
```

Channels pass messages between programs.  

Examples: tasks, channels; samples: async, threads, parallel_let  

# Web  

## Web pages  

A web page is made of tags, written inside `html{…}`.  

```wax => <!doctype html><html><head></head><body><p>hello</p></body></html>
html{ p{ "hello" } }
```

Attributes look like HTML.  

```wax => <!doctype html><html><head></head><body><b class="fat">hello</b></body></html>
html{ b{class:"fat" "hello" } }
```

Tags hold other tags, like a page does.  

```wax => <!doctype html><html><head></head><body><h1>Fruit</h1><p>Fresh <b>pears</b> today</p></body></html>
html{ h1{"Fruit"} p{ "Fresh " b{"pears"} " today" } }
```

A loop makes a tag of each value.  

```wax => <!doctype html><html><head></head><body><ul><li>apple</li><li>pear</li></ul></body></html>
fruits = ["apple" "pear"]
html{ ul{ for fruit in fruits { li{ fruit } } } }
```

`on click { … }` inside a button makes it do something. `local["key"]` remembers a value in the browser.  

An id makes an element a name: `who` is the element, `$who` what was typed into it.  

```wax
greeting = "Type a name"
html{
	input{ id: "who" }
	button{ on click { greeting = "Hello " + $who } "Greet" }
	p{ greeting }
}
```

### Tags and styles  

Tags can be computed from data, and a style sheet and CSS transitions style them.  

Examples: markup, styles, transitions; samples: html, html_dsl, hello_div, computed_tags, keyframes, leaving_list  

### Events  

A click, a key or typed text runs the program's handler, and only what changed is drawn again.  

Examples: "element events", "fine updates"; samples: counter, page_elements, live_region  

### Components  

A component is a piece of page with its own state.  

Examples: components, cleanup, "keyed list"; samples: component_binding, component_totals, keyed_counters  

### Forms and routes  

Fields bind to variables, a form hands its fields over, and routes give a page several addresses.  

Examples: "form binding", routes; samples: form_submit, typed_form, select_binding  

## Servers  

Routes answer requests. One line is all your first server needs:  

```wax
route "/" { "hello" }
```

Instead of text, a route can also answer with HTML:  

```wax
route "/" { b{"bold!"} }
```

The parts of the path arrive as arguments of the declared type, so `/square/7` answers 49:  

```wax
route "/" {a{href='/square/3' 'try three squared'}}
route "/square/:n:int" { n*n }
```

You can share such an app with one click by pressing <a onclick='()=>deploy("native")'>deploy</a>.  

`wax app.wax` (or `wax serve app.wax`) runs a program with routes as a web server; `wax deploy` puts it on the web.  

Examples: forms; samples: server, route_headers, hosting, worker  

# Graphics  

## Paint  

To draw on the canvas  
```wax
use draw
canvas(200, 120)
circle(60, 60, 40, red)
rect(110, 30, 70, 60, blue)
show()
```

```wax
use image
sunset = image(160, 90, (x, y) => rgb(255, 2 * y, 90 + x))
sunset.mirrored.blurred.show()
```

Pictures also load, change: `flipped`, `cropped`, `tinted`, `grayed`, `each_pixel` and save  

```wax
use image
photo = image(./samples/graphics/photo.jpg)
postcard = photo.cropped(20, 10, 120, 90).mirrored.tinted(orange, 0.3)
postcard.show()
```

Every pixel at once on the graphics card: [[#Shaders]].  

Examples: frames; samples: postcard, paint_text, color_swatches, finger_paint, paint_function, window_size, load_jpeg, load_bmp, make_image, circle, filled_circle, mandelbrot_canvas, particles, pga_visual  

## Shaders  

A shader is a small program the graphics card (GPU) runs for every pixel at once. `paint` turns a wax function of the pixel's position into a **shader**: it returns the pixel's color as red, green and blue between 0 and 1.  

```wax
use math
use wgsl
stripes(x, y) := [sine(x / 4), sine(y / 4), 1]
paint(stripes, 64, 32)
```

You write your shaders in the same language that you write your normal programs. It will be compiled to WGSL for the GPU, the web's shader language, inside `shader { … }`. In there `$name` reads the wax variable `name`.  

Examples: shader, "shader mouse"; samples: shader, webgpu, paint_text_gpu, shader_brush, shader_trails, warp_compiled_wgsl_shader, julia, voronoi, sdf_scene, ocean, scene_3d, kaleidoscope, lava_lamp, northern_lights, ringed_planet, manual_3d_object_viewer, gpu_visualizer, aquarium, gaussian_splats, fish, fluid_25d  

## GPU  

Wax parallelizes bulk operations *automatically*: lists of numbers run as [SIMD](https://en.wikipedia.org/wiki/Single_instruction,_multiple_data) loops, and big computations may move to an accelerator such as the graphics card (GPU), if it is heavy enough to pay for the transfer.  

To tune the performance yourself, ask for the GPU explicitly with `@gpu`:  

```wax
xs = [1.0, 2.0, 3.0]
total = sum(@gpu xs.map(x => sin(x) * exp(x) + cos(x * 3)))
```

A heavy `map` over a very long list of floats (sin, exp and the like, from about 300 000 items) runs on the graphics  
card by itself, and says so once. The graphics card computes in single precision, so results are approximate by  
design: a sum of 40 000 cosines may be off by about 40 000 × 2⁻¹¹. Write `@cpu` before a map, or on a  
block or function when every digit counts;  
<!-- `@gpu` asks for the graphics card from about 30 000 items. -->  

[[#Shaders]] above shows how to draw directly on the GPU.  

Examples: ; samples: gpu_map, gpu_arrays, gpu_million, gpu_f16, meshlet_grid, million_trees  

## Raylib and SDL  

Wax calls C libraries directly, so a game library's window is a few `import` lines away: name the functions you use  
from [raylib](https://www.raylib.com) or [SDL](https://www.libsdl.org) and call them as wax functions. These open a  
window of their own, so they run with the native `wax`, not in this page.  

Examples: ; samples: raylib_circle, raylib_mouse_circle, raylib_sleep, sdl_red_square  

# Sound  

## Sound and music  

`use sound` plays notes by name, chords, rhythms and whole songs. A function can also compute the sound itself.  

### Notes and chords  

A note is its name and octave, `C4` the middle C; `+` sounds notes together as a chord, a list plays them one after another. `chord` and `scale` build them by name.  

```wax
use sound
play C4
play(C4+E4+G4, 1s)
play(chord(A3, minor), 1s)
```

As always, to see everything that a module provides, you can use  
```wax
help(sound)
```

To find gems such as  
```wax
use sound
play(scale(D4, dorian), 150ms) 
```


Examples: melody; samples: music, harmony  

### Rhythm  

`tempo` sets the beats per minute and `beat` counts in them, so a whole tune changes speed with one line. A `Pattern` writes a rhythm as text, which play plays: `~` is a rest, brackets squeeze notes into one step.  

```wax
use sound
tempo = 120
play([C4 E4 G4 E4], beat(1/2))
```

Examples: ; samples: rhythm, sound_patterns  

### Songs  

A song is several voices at once: `go` plays a part along with the program and `await` waits for it to end. `at` places parts on the beat clock, and `write_midi` saves a song for other music programs.  

```wax
use sound
tempo = 100
bass = go { play([C3 G2 A2 F2], beat 1) }
play([E4 D4 C4 D4 E4 E4 E4], beat(1/2))
await bass
```

Examples: ; samples: voices, arrangement, midi  

### Computed sound  

`play` also takes a function of the time in seconds and plays its values as the sound wave. For long sounds a function can fill a whole block of samples at a time.  

```wax
use sound
siren(t: float) := 0.3 * sin(2π * t * (440 + 200 * sin(2π * t)))
play(siren, 2s)
```

Examples: ; samples: siren_sound, hum_blocks, stereo_sound  

### Music files  

`play` plays a music file in the background. A relative name is relative to the current folder, so the samples name their files from the repository's root, as here. `sample` reads a WAV to play faster, slower, sliced or looped.  

```wax
play ./samples/sound/tune.mp3
```

Examples: ; samples: play_mp3, sound_kick_samples  

### Effects  

Settings are plain assignments that shape every following note: `wave_shape`, the envelope (`attack`, `decay`, `sustain`, `release` in seconds), `loudness`, the filters (`lowpass`, `highpass`, `bandpass` with `resonance`), delay and reverb. A sound is also a value, sent through a chain of effects.  

```wax
use sound
wave_shape = "square"
attack = 0.02
release = 0.4
melody([C3 G3 C4], 300ms)
room = bus() |> delay(0.3, 0.5, 1)
osc(C3, 1s) |> room
```

Examples: ; samples: synth, filters, signal_graph, sound_pipes, visualizer, gpu_visualizer_warp, sound_features  

# Bigger programs  

## Everyday programs  

Small programs of the kind people write every week: reports from a CSV or a log, a planner, a todo list on the command  
line, a site built from markdown. Each puts the chapters together and runs as it stands.  

Examples: "kitchen sink"; samples: todo_cli, settings_cli, invoice_report, inventory_report, checksum_inventory, log_analyzer, url_report, mail_merge, meeting_planner, open_hours, deadlines, recipe_scaler, name_matcher, config_validator, dependency_resolver, comment_board, site_generator  

## Advanced  

Bigger programs that put the chapters together: a neural net, a ray tracer, a game.  

Examples: "kitchen sink"; samples: neural_net, raytracer, snake, test  

# Proofs  

## Laws  

A law is a rule that must always hold, written beside the function it is about. `law square(-x) == square(x)` speaks  
about every x, not only the ones you try.  

```wax => 9
square(x) := x * x
law square(-x) == square(x)
square(3)
```

A run does not check laws, so they cost nothing. On your computer `wax verify square.wax` does: it looks for a proof,  
and answers Proved, or FAILED with a value that breaks the law.  

Examples: ; samples: laws/  

## Theorems  

A theorem is a statement with its proof after `:=`. `refl` is a proof by computing: both sides come to  
the same. Others go by arithmetic, or in steps as on paper, each `by` the law it follows from.  

```wax => 42
double(n: int): int := n * 2
theorem double_three: double(3) == 6 := refl
double(21)
```

Load a proof, change it, and check it on your computer: `wax verify <file>` refuses a proof that does not hold.  

Examples: ; samples: proofs/  

# Under the hood  

## WebAssembly  

wax turns wax into WebAssembly, which runs in every browser. Code from Rust or C can be called alike.  

Examples: ; samples: wasm_interop, import_compiled, component_reflection  

## Wax reads itself  

The compiler that runs your program is written in wax and compiles itself. `parse` runs its parser on a text, and  
the tree comes back as plain data:  

```wax => "(+ 1 (* 2 x))"
use code
shown(code) as text := match code {
	data($a + $b) => "(+ ${shown(a)} ${shown(b)})"
	data($a * $b) => "(* ${shown(a)} ${shown(b)})"
	_ => text(code)
}
shown(parse("1 + 2 * x"))
```

Examples: data; samples: self_parser, code_as_data  
