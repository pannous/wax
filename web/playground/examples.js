// The tour, in the order of the guide (guide.md), from the basics to the web: each example's first line says what it shows; `value` is what the page shows for it,
// `printed` what it prints (test_in_browser.py --examples checks both in the page, so a broken example fails CI;
// `wait`: milliseconds of timers and listeners before checking; `clicks`: the shown buttons, by text, clicked after
// that, `after`: what timers, tasks and `on exit` print once the program is done; `clicked` the value then and `kept` that every element shown stays: only its text and attributes change;
// `keyed` that every element with a key keeps it: a list item's element moves with its item; `typed`: the text typed
// into the first input before the clicks; `animated` that the clicks started an animation; `clickedPrinted`: all
// printed text after the clicks; `address` the address bar's path after
// them).
// samples.js (made by build.sh) adds samples/<chapter>/*.wax.
const EXAMPLES = {
	hello: { value: '"Hello, world"', code: `// your first program: the value of the last line shows below
"Hello, world"` },
	numbers: { value: "1267650600228229401496703205376", code: `// whole numbers never overflow
2 ^ 100` },
	text: { value: '"Hello, Ada!"', code: `// put a value into a text with \\(…)
name = "Ada"
"Hello, \\(name)!"` },
	constants: { value: "6.283185307179586", code: `// constants such as pi are there from the start
2 * pi` },
	"changing variables": { value: "36", code: `// x op= y is x = x op y, for every operator: +=, *=, ^= …
x = 3
x *= 2
x ^= 2
x` },
	"counting up and down": { value: "2", code: `// ++ and -- change a variable at once, so i++ and ++i are the same
i = 1
i++
i++
i--
i` },
	"typed variables": { value: "4", code: `// a type after the name: our x only ever holds a number
x: number = 3
x = 4
x` },
	let: { value: "2", code: `// let binds a name once, any other name can change
let step = 1
count = 1
count += step
count` },
	swap: { value: "[2, 1]", code: `// several variables assigned at once: a swap in one line
a = 1
b = 2
a, b = b, a
[a, b]` },
	lists: { value: '[3, "apple"]', code: `// a list, how many items it has, and its first item
fruits = ["apple" "pear" "plum"]
[#fruits, fruits#1]` },
	"lazy ranges": { value: '[1000000000000, 500000000000500000000000, 123456789]', code: `// a range of a trillion numbers, counted and summed at once
n = 10^12
r = 1 to n
[count r, sum r, r#123456789]` },
	data: { value: "31", code: `// an object holds named values
alice = {name: "Alice", age: 30}
alice.age + 1` },
	conditions: { value: '"warm"', code: `// if … then … else gives a value
temperature = 25
if temperature > 20 then "warm" else "cold"` },
	matching: { value: '["logo.png", "cat.jpg"]', code: `// a pattern names the parts it wants; find collects every match, at any depth
page = {logo: {type: "image", src: "logo.png"}, body: [{type: "text"}, {type: "image", src: "cat.jpg"}]}
page find {type: "image", src}` },
	loops: { value: "55", code: `// add up the numbers 1 to 10
total = 0
for i in 1 to 10 { total += i }
total` },
	functions: { value: "25", code: `// a function, called with or without parentheses
def square(x): x*x
square(4) + square 3` },
	arguments: { value: '["Hello, Ada", "Hi, Bob", 6, 12, 6]', code: `// default values, named arguments, a list for any number of items, overloads by count
greet(name, greeting = "Hello") := greeting + ", " + name
total(xs: list<int>) := sum(xs)
area(r) := r * r * 3
area(w, h) := w * h
[greet("Ada"), greet(greeting: "Hi", name: "Bob"), total([1, 2, 3]), area(2), area(2, 3)]` },
	"polyglot calls": { value: '[3, 42, 21, 6]', code: `// write functions the way you know them from mathematics, Python, JavaScript, Swift…
plus(a, b) := a + b
def twice(x): x * 2
half = x => x / 2
fun triple(x) { x * 3 }
[plus(1, 2), twice(21), half(42), triple(2)]` },
	"mapping lists": { value: '[[1, 4, 9, 16], [10, 20, 30, 40], [3, 4]]', code: `// a function for every item of a list: named, or written with it for the item
xs = [1 2 3 4]
square(x) := x * x
[xs.map(square), xs.map(it * 10), xs.filter(it > 2)]` },
	closures: { value: '[3, [1, 2, 3, 5, 8]]', code: `// a function remembers the variables around it
global n = 0
tick = () => { n += 1; n }
tick(); tick()
[tick(), sorted([8 3 1 5 2], (a, b) => a < b)]` },
	classes: { value: '["Tom makes a sound", "Rex makes a woof"]', code: `// classes with fields and methods, one built on another
class Animal { name: text; sound() := "a sound"; speak() := name + " makes " + sound() }
class Dog extends Animal { sound() := "a woof" }
[Animal("Tom").speak(), Dog("Rex").speak()]` },
	properties: { value: '[212, 51]', code: `// values computed from fields, classes of any item type, methods added to a type
class Temperature { celsius = 0.0; fahrenheit() := celsius * 9 / 5 + 32 }
class Box<T> { item: T }
squared(n: int) := n * n
water = Temperature(100.0)
[water.fahrenheit(), Box(42).item + 3.squared()]` },
	"welcoming errors": { value: 'playground.wax line 3:1: say 3 == 3 reads two ways: say(3) == 3 or say(3 == 3): say 3 == 3', code: `// an unclear line is an error that offers its readings
say(x) := x
say 3 == 3` },
	ambiguity: { value: "6", code: `// when code could mean two things, wax says which one it took
x=0
for i in 1 upto 4 { x += i }
x` },
	"derived values": { value: "15", code: `// := keeps a value up to date: total follows count
price = 3
count = 2
total := price * count
count = 5
total` },
	signals: { value: "15", printed: "big order: 15\ntotal is now 15\n", code: `// whenever and on change react to a value changing
use signals
price = 3
count = 2
total := price * count
whenever total > 10 { print "big order: \${total}" }
on change total { print "total is now \${it}" }
count = 5
total` },
	listeners: { value: "40", printed: "hot: 35\nt = 35\nt = 20\nt = 40\n", code: `// listeners are values: keep one, remove it later
use signals
t = 20
alarm = whenever t > 30 { print "hot: \${t}" }
on change t { print "t = \${it}" }
t = 35
remove alarm
t = 20
t = 40
t` },
	"signals in lists": { value: "30", printed: "changed to 10\nchanged to 20\n", code: `// a signal tells of its changes wherever it is kept, here in a list
use signals
a = signal(1); b = signal(2)
watch(s) := on change s { print "changed to \${it}" }
for s in [a, b] { watch(s) }
a = 10; b = 20
a + b` },
	"emit and on": { value: '"still running"', printed: "cooling down from 97\n", code: `// send your own event with emit, handle it with on
on overheat { print "cooling down from \${it.degrees}" }
emit overheat{degrees: 97}
"still running"` },
	events: { value: '<button data-warp-click="1">+1</button><button data-warp-click="2">price 10</button><p>total: 0</p>', clicks: ["+1", "+1", "price 10"], clicked: '<button data-warp-click="1">+1</button><button data-warp-click="2">price 10</button><p>total: 20</p>', code: `// click the buttons below the code: total := … follows count and price
count = 0
price = 3
total := price * count
html{ button{ "+1", on click { count += 1 } } button{ "price 10", on click { price = 10 } } p{ "total: " + total } }` },
	timers: { value: '"started"', wait: 3500, after: "tick 1\ntick 2\ntick 3\n", code: `// a timer ticks every second, until the program ends itself
use timers
use units
ticks = 0
on every(1s) {
  ticks += 1
  print "tick \${ticks}"
  if ticks == 3 { exit(0) }
}
"started"` },
	animation: { value: '"done"', canvases: 1, code: `// an animation: each show() draws the next frame
use draw
use color
use units
canvas(32, 16)
for x in 0..32 {
  clear(canvas)
  circle(x, 8, 4, orange)
  show()
  sleep(30ms)
}
"done"` },
	shader: { value: '"done"', canvases: 1, code: `// a WGSL fragment shader: the GPU colors every pixel, values change each frame
use shaders
use units
gradient = shader {
  @fragment fn main(@builtin(position) at: vec4f) -> @location(0) vec4f {
    return vec4f(at.x / 64.0, at.y / 32.0, values.blue, 1.0);
  }
}
for frame in 0..20 {
  paint(gradient, 64, 32, {blue: frame / 20})
  sleep(30ms)
}
"done"` },
	mouse: { value: '"done"', canvases: 1, code: `// move the mouse over the canvas: the dot follows
use draw
use mouse
use color
use units
canvas(48, 24)
for frame in 0..200 {
  clear(canvas)
  circle(mouse_x, mouse_y, 3, if mouse_down then red else blue)
  show()
  sleep(30ms)
}
"done"` },
	"shader mouse": { value: '"done"', canvases: 1, code: `// a shader under the mouse: rings ripple out from the pointer, a press lights them up
// $mouse, $mouse_down and $time are always there; any other $name is your variable, read at each paint
use shaders
use units
glow = 0.4
ripples = shader {
  @fragment fn main(@builtin(position) at: vec4f) -> @location(0) vec4f {
    let away = distance(at.xy, $mouse);
    let ring = 0.5 + 0.5 * sin(away * 0.8 - $time * 6.0);
    let light = 0.35 + 0.65 * $mouse_down;
    return vec4f(ring * light, ring * light * $glow, light * (1.0 - away / 64.0), 1.0);
  }
}
for frame in 0..300 {
  paint(ripples, 64, 32)
  sleep(30ms)
}
"done"` },
	"game of life": { value: "15", wait: 1200, code: `// Conway's Game of Life, a step every half second
use timers
use image
use units
width = 24
height = 12
cells = []
for i in 1 to width * height { cells.add(0) }
glider = [[1, 0], [2, 1], [0, 2], [1, 2], [2, 2]]
for corner in [0, 8, 16] {
  for cell in glider { cells#((cell#2 + corner % 12) * width + cell#1 + corner + 1) = 1 }
}
alive(x, y) := { global cells; cells#(((y + height) % height) * width + (x + width) % width + 1) }
step() := {
  global cells
  next = []
  for y in 0 to height - 1 {
    for x in 0 to width - 1 {
      n = alive(x-1, y-1) + alive(x, y-1) + alive(x+1, y-1) + alive(x-1, y) + alive(x+1, y) + alive(x-1, y+1) + alive(x, y+1) + alive(x+1, y+1)
      next.add(if n == 3 or (n == 2 and alive(x, y) == 1) then 1 else 0)
    }
  }
  cells = next
}
paint(cells, width, height)
on every(500ms) { step(); paint(cells, width, height) }
sum(cells)` },
	"on exit": { value: "42", printed: "working\n", after: "bye\n", code: `// on exit runs when the program is done
on exit { print "bye" }
print "working"
42` },
	tasks: { value: '"done"', printed: "first!\n", after: "late\n", code: `// a task nobody awaits still runs, at the latest when the program is done
use tasks
use units
go {
	sleep(100ms)
	print "late"
}
print "first!"
"done"` },
	channels: { value: '"done"', printed: "got 1\ngot 2\ngot 3\n", code: `// a channel hands values from one task to another
use tasks
use channels
ch = channel()
go { for n in 1 to 3 { ch.send(n) }; ch.close() }
for n in ch { print "got \${n}" }
"done"` },
	markup: { value: '<h2>Alice</h2><p>30 years, likes:</p><ul><li>reading</li><li>hiking</li></ul>', code: `// markup inside html{…} shows as a page
html{ h2{ "Alice" } p{ "30 years, likes:" } ul{ li{ "reading" } li{ "hiking" } } }` },
	"element events": { value: '<button data-warp-click="1">+1</button><button data-warp-click="2">reset</button><p>count: 0</p>', code: `// a button with a click handler: click it
count = 0
html{ button{ "+1", on click { count += 1 } } button{ "reset", on click { count = 0 } } p{ "count: " + count } }` },
	"fine updates": { value: '<style>.done{color:green;}</style><button data-warp-click="1">toggle</button><p class="open">state</p><ul><li>toggled 0 times</li></ul>', clicks: ["toggle", "toggle", "toggle"], clicked: '<style>.done{color:green;}</style><button data-warp-click="1">toggle</button><p class="done">state</p><ul><li>toggled 3 times</li></ul>', kept: true, code: `// after a click only what changed is redrawn
done = false
toggles = 0
html{
	style{ ".done": { color: "green" } }
	button{ on click { done = not done; toggles += 1 }, "toggle" }
	p{ class: (if done then "done" else "open") "state" }
	ul{ li{ "toggled " + toggles + " times" } }
}` },
	components: { value: '<div><button data-warp-click="1">+</button><p>Apples: 1</p></div><div><button data-warp-click="2">+</button><p>Pears: 5</p></div>', clicks: ["+"], clicked: '<div><button data-warp-click="1">+</button><p>Apples: 2</p></div><div><button data-warp-click="2">+</button><p>Pears: 5</p></div>', kept: true, code: `// a component is a function that returns markup; each keeps its own count from one drawing to the next
use markup
def Counter(label, start) as html {
	count = state(start)
	div{ button{ on click { count.value += 1 }, "+" } p{ label + ": " + count.value } }
}
html{ Counter("Apples", 1) Counter("Pears", 5) }` },
	cleanup: { value: '<button data-warp-click="1">hide pears</button><span>apples </span><span>pears </span>', printed: "hello apples\nhello pears\n", clicks: ["hide pears"], clicked: '<button data-warp-click="1">hide pears</button><span>apples </span>', clickedPrinted: "hello apples\nhello pears\nbye pears\n", code: `// on mount and on cleanup run when a component appears and leaves
def Fruit(name) as html {
	on mount { print("hello " + name) }
	on cleanup { print("bye " + name) }
	span{ name + " " }
}
pears = true
html{
	button{ on click { pears = false }, "hide pears" }
	Fruit("apples")
	if pears { Fruit("pears") }
}` },
	"keyed list": { value: '<button data-warp-click="1">rotate</button><ul><li data-warp-key="1">milk</li><li data-warp-key="2">eggs</li><li data-warp-key="3">tea</li></ul>', clicks: ["rotate"], clicked: '<button data-warp-click="1">rotate</button><ul><li data-warp-key="2">eggs</li><li data-warp-key="3">tea</li><li data-warp-key="1">milk</li></ul>', kept: true, keyed: true, code: `// with a key, a list item keeps its element when the list reorders
todos = [{id: 1, text: "milk"}, {id: 2, text: "eggs"}, {id: 3, text: "tea"}]
html{
	button{ on click { todos = todos[1..] + [todos#1] }, "rotate" }
	ul{ for todo in todos { li{ key: todo.id todo.text } } }
}` },
	"form binding": { value: '<label>Name <input value="Ann" data-warp-input="1"></label><p>Hello Ann</p>', typed: "Bob", clicked: '<label>Name <input value="Bob" data-warp-input="1"></label><p>Hello Bob</p>', kept: true, code: `// bind ties an input to a variable: type a name
name = "Ann"
html{ label{ "Name " input{ bind: name } } p{ "Hello " + name } }` },
	styles: { value: '<style>.card{padding:8px;border:1px solid gray;}</style><button data-warp-click="1">dark</button><p class="card" style="color:black;background:white;">a themed card</p>', clicks: ["dark"], clicked: '<style>.card{padding:8px;border:1px solid gray;}</style><button data-warp-click="1">dark</button><p class="card" style="color:white;background:black;">a themed card</p>', kept: true, code: `// styles are data too: a style sheet and inline styles
dark = false
html{
	style{ ".card": { padding: "8px", border: "1px solid gray" } }
	button{ on click { dark = not dark }, "dark" }
	p{ class: "card" style: { color: (if dark then "white" else "black"), background: (if dark then "black" else "white") } "a themed card" }
}` },
	routes: { value: '<div><h1>Users</h1><a href="/users/2">Bo</a></div>', clicks: ["Bo"], clicked: '<div><h1>Bo</h1><a href="/">back</a></div>', address: "/users/2", code: `// each address of the page shows its own block: click the link
users = ["Ann", "Bo"]
route "/" { div{ h1{ "Users" } a{ href: "/users/2" "Bo" } } }
route "/users/:id:int" { div{ h1{ users#(it.id) } a{ href: "/" "back" } } }
route "*" { p{ "no such page" } }` },
	forms: { value: '<div><form method="post" action="/items"><input name="item"><button>add</button></form><ul><li>milk</li></ul></div>', typed: "tea", clicks: ["add"], clicked: '<div><form method="post" action="/items"><input name="item"><button>add</button></form><ul><li>milk</li><li>tea</li></ul></div>', address: "/", code: `// the form sends what you type to the route /items of this same program; here the page plays the server, \`wax serve\` puts it on the web
use router
items = ["milk"]
post "/items" { items.add(request().form["item"]) }
route "/" {
	div{
		form{ method: "post" action: "/items" input{ name: "item" } button{ "add" } }
		ul{ for item in items { li{ item } } }
	}
}` },
	transitions: { value: '<button data-warp-click="1">rotate</button><button data-warp-click="2">remove</button><ul><li data-warp-key="1" data-warp-starting-style="opacity:0;" style="transition:opacity 150ms, transform 150ms;">milk</li><li data-warp-key="2" data-warp-starting-style="opacity:0;" style="transition:opacity 150ms, transform 150ms;">eggs</li><li data-warp-key="3" data-warp-starting-style="opacity:0;" style="transition:opacity 150ms, transform 150ms;">tea</li></ul>', clicks: ["rotate", "remove"], clicked: '<button data-warp-click="1">rotate</button><button data-warp-click="2">remove</button><ul><li data-warp-key="3" data-warp-starting-style="opacity:0;" style="transition:opacity 150ms, transform 150ms;">tea</li><li data-warp-key="1" data-warp-starting-style="opacity:0;" style="transition:opacity 150ms, transform 150ms;">milk</li></ul>', keyed: true, animated: true, code: `// CSS transitions: removed items fade out, the others glide
todos = [{id: 1, text: "milk"}, {id: 2, text: "eggs"}, {id: 3, text: "tea"}]
html{
	button{ on click { todos = todos[1..] + [todos#1] }, "rotate" }
	button{ on click { todos = todos[1..] }, "remove" }
	ul{ for todo in todos { li{ key: todo.id starting-style: { opacity: 0 } transition: "opacity 150ms, transform 150ms" todo.text } } }
}` },
	melody: { value: '"done"', code: `// notes by name: one after another, then together as a chord
use sound
use units
melody([C4 E4 G4], 100ms)
play(C4+E4+G4, 300ms)
"done"` },
	"C libraries": { value: '["stack", "/b/c", 3400449319, "1.3.1"]', code: `// C functions and zlib, compiled to WebAssembly
use c
use z
[strstr("haystack", "st"), strchr("a/b/c", 47), crc32(0, "wasp", 4), zlibVersion()]` },
	"kitchen sink": { value: '"✓ 166 tests passed"', get code() { return SAMPLES.kitchensink; } },
};
