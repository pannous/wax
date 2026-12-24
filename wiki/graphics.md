# graphics  

`use draw` gives a canvas to paint on; `show()` puts it on the screen, natively in a window and in the playground on  
its canvas:  

```wax
use draw
canvas 320 200
clear paper
circle 160 100 40 red
show()
```

The canvas follows the system's theme as the program starts (`dark_mode`: the browser's in the playground, the  
system's appearance natively): `paper` is its blank color, light or dark, and `ink` the color that stands out on it,  
so `clear(paper)` and `label(10, 20, "hi", ink)` read well in both. A named color like `white` stays that color.  

Shapes: `dot`, `rect`, `circle`, `line`, `label(x, y, words, color, size)`; colors `red`, `rgb(…)`, `hsv(…)`,  
`with_alpha`, and `color(0xFF8000)` from a hex code. Without `canvas(…)`, `show()` takes a default size. Under `wax --no-window` the picture is written as a  
PNG instead of a window.  

`label` sets its words in the system's sans-serif font: Helvetica on a Mac, DejaVu Sans or Liberation Sans on Linux.  
`label(…, font: ./my.ttf)` names another font file (natively). When no font is found, label fails with an error saying so.  

## Sizes  

Sizes are properties; writing one resizes it:  

```wax
canvas.width = 320      // the picture's pixels (a new, blank canvas)
window.width = 800      // the window showing it, in points; in the playground the frame of its paintings
print display.width     // the screen's, read only
```

A bare `width` or `height` is `canvas.width` (with a hint naming the three); a variable of that name stays yours.  

## Pixels and shaders  

`paint(pixels, width, height)` shows a list of 0xAARRGGBB numbers. `paint(shader)` renders a WGSL shader to them,  
with the program's `width` and `height` (else the view's size); `$time`, `$mouse`, `$mouse_down`, `$mouse_wheel` (the  
wheel steps turned, up adding; `$wheel` works too) and `$frame` are there, any other `$name` reads wax's value of that name, and `$mouse.x` is the pointer's x (`$mouse_x` works too, with a hint), and `$previous(at)` is the color the shader left at that pixel the frame before (samples/graphics/shader_trails.wax); `hash(cell)` gives a number from 0 to below 1, always the same one for the same cell:  

```wgsl
let kept = max($previous(at.xy).rgb - vec3f(0.01), vec3f(0.0));
```

A value that is a list of more than 4 numbers or of vectors reaches the shader as an array of `vec4f`, as long as it  
is (`$mesh[i]`, `arrayLength(&$mesh)` its count of vectors); numbers and vectors of 2 to 4 numbers are plain values.  

A picture among a shader's values is a texture it samples: `textureSampleLevel(values.photo, bilinear, uv, 0.0)` is  
its color at uv, `textureDimensions(values.photo)` its size. The sampler is `nearest` or `bilinear`, or  
`nearest_repeat` / `bilinear_repeat` to tile the picture.  

A shader with a vertex stage of its own (`@vertex fn …`) draws `$instances` quads instead of the full image: each  
quad's 4 corners are `vertex_index` 0 to 3 (a triangle strip), `instance_index` counts the quads from 0, and each  
quad's colors are blended over the ones drawn before it by their alpha, so particles, sprites or Gaussian splats are  
drawn farthest first (samples/graphics/gaussian_splats.wax).  

### Shaders written in wax  

`paint(f, width, height)` of a wax function `f(x, y)` giving a color `[r, g, b]` compiles f, and what it calls and  
reads, to a fragment shader, once, when the program runs. The same f runs on the CPU where there is no GPU.  
`shader_of(f)` is the WGSL it compiles to (samples/gpu/warp_compiled_wgsl_shader.wax):  

```wax
use wgsl
f(x, y) := [x / 96, y / 54, 0.5]
print shader_of(f)    // fn f(x: f32, y: f32) -> vec3f { … }
```

Inside f a list of 2 to 4 numbers is a vector (`p.x`, `p.xy` its parts), `.+ .- .* ./` work element by element, and  
the `use math` words (`mix`, `smoothstep`, `normalize` …), `if`/`else` and loops with `break` work. The program's  
values f reads are the shader's values. On the GPU every number is an f32. A painted function must give three  
numbers, and it may not call itself.  

A mistake in the WGSL is a wax error at its line and column in the program, underlined like any other  
(probes/gpu/shader_error.wax):  

```text
Error("paint: expected `{`, found \":\" at 7:22")
  7 | 	fn level(band: f32) : f32 {
    | 	                    ^
```

## Input and frames  

`on frame { … }` runs each frame while the window shows. `mouse_x`, `mouse_y`, `mouse_down` are the pointer,  
`mouse_wheel` the wheel steps turned over the window since the start (samples/gpu/ringed_planet.wax zooms with it);  
`key_down` says whether a key is held, `held_key` names it (`held_key == LEFT`); with several held, each compares  
true, so `held_key == LEFT` and `held_key == UP` together steer diagonally (samples/events/arrow_keys.wax), and `held_key`  
alone names the last pressed. `on key { … }` and `on click { … }` hear presses,  
in the native window as on the page (key names: [[html]]). samples/graphics/finger_paint.wax draws with all of them.  

## Saving  

`save` writes the canvas as drawn so far as a PNG: natively that file, in the playground a download.  

```wax
save canvas as: ./painting.png      // also: canvas.save(./painting.png), save(canvas, ./painting.png)
```

## On the GPU  

Natively `use draw` draws on the GPU when a window is open. Heavy maps of float lists move to the GPU on their own, in  
f32 with a one-time notice. `gpu { … }` and `cpu { … }` are functions of a block that say where its heavy maps run:  
`cpu { … }` keeps them exact in f64, and the option `--no-gpu` keeps a whole run on the CPU. `@cpu` written before a  
definition or a statement, as a decorator in Python, is the same call around it:  

```wax
xs = [1.0, 2.0, 3.0]
exact = cpu { sum(xs.map(x => x * x)) }     // 14
fast = gpu { sum(xs.map(x => x * x)) }      // 14, in f32
@cpu
squares(ys: list<float>) := ys.map(y => y * y)
```

samples/acceleration/gpu_map.wax.  

The graphics libraries are GPU-first: every list a `lib/` graphics module builds for paint, a compute shader or a  
shader is a GPU list from the start, `xs: [f32] = …` or `xs: [vec4] = …`, uploaded in one copy, never walked.  

### Fields and passes  

Data that stays on the GPU is a **field**: a grid or a list with a shape and an element type. Wax decides whether a  
field lives in a buffer or a texture from how shaders use it. A field that is sampled or drawn into becomes a  
texture; one updated by atomics or scattered writes becomes a buffer. Where the uses conflict, wax refuses and says  
why, and does not guess.  

A list of shaders is a pipeline, run in the order written, as a list of notes plays as a melody:  

```wax
paint [advect, pressure, show]
```

A shader reads a field by its name. It sees the latest value written earlier in the frame, or else last frame's  
value. A shader that reads and writes the same field therefore steps it forward: wax keeps two copies and swaps  
them each frame, so `$previous` is just a field read before anyone writes it. A read that nothing ever writes is  
refused, with a fix-it naming the shader that should come first.  

A shader reads a field as `$name(at)`: the field's value at the pixel `at`. A shader block without an entry line of  
its own is the body of a fragment shader, with `at` the pixel's position, so a pipeline stays short:  

```wax
spread = shader { return mix($ink(at.xy), $ink(at.xy + vec2f(1.0, 0.0)), 0.5); }
paint [ink, spread, show]
```

A pass that needs values of its own names them beside it: `paint([poisson with {which: 1}, poisson with {which: 2}, show])`.  

A field can be declared as a value, with the numbers it holds at each cell and its size, and drawn by wax  
functions: `velocity: advect` in the list draws the field velocity with `advect(x, y)`, its value at each cell.  
A function reads a field at a cell, `velocity(x, y)`, filtered between cells. The last function paints, as `paint(f)`  
does, at the painting's size:  

```wax
ink = field 1 320 180
soften(x, y) := (ink(x - 1, y) + ink(x + 1, y) + ink(x, y - 1) + ink(x, y + 1)) / 4
show(x, y) := [ink(x / 3, y / 3), 0, 0]
paint [ink: soften, show]
```

Every list of functions shares the fields the program declares, so a frame can draw them in one list and show them in  
another; a list whose last function draws a field too shows nothing: `paint([ink: soften])`, then `paint([show])`.  
A field is read at `ink(x, y)` or at a vector cell, `ink(p)`.  

Computing on the GPU uses the same words as on the CPU: `xs.map(f)`, `xs.reduce(f)`, `xs.scan(f)`, each one a GPU  
kernel translated from the wax function `f`. Reading a field back on the CPU copies it from the GPU.  

This follows Shadertoy's buffers, ISF's persistent passes, Taichi's fields and Futhark's map, reduce and scan.  
