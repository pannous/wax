# Standard library  

<!-- TODO:  This file is not hand written by the author and may not be up to the standards of this project  -->  
<!-- TODO:  This file might be outdated out of sync etc -->  


The part below "Module headers" is made by `scripts/library-page.sh`: each module of `lib/` with the comment its file begins with.  

Guides with example calls and their results: [[library reference|library-reference]].  

## Library folders  

Where a library file lies says who may use it and how it is found:  

| folder | what lives there | how a program gets it |  
|---|---|---|  
| `lib/<name>.wax` | the standard modules | `use <name>`, or no `use` at all: one of its words (`sha256(t)`) brings the module in by itself |  
| `lib/native/`, `lib/math/` and the other folders | modules sorted by topic, C libraries in `native/` | the same |  
| `lib/extra/` | non-standard modules, kept in wax's tree for now (netbase) | only by `use <name>`, never by their words |  
| `lib/host/` | what the library's own modules need of the machine: the window, the sound, the GPU | not meant for programs; their words (`width`, `height`, `held`) never bring them in |  

Why `lib/host/`: its names are common words. In `lib/`, a program naming `width` without defining it would bring in the window module.  

To add a module, put its file `<name>.wax` in the folder that fits; no list names it.  
- `use <name>` finds it at once.  
- Its words work without a `use` once the compiler is built anew: `bash test/wax/test_hello.sh` builds this tree's; the installed wax knows them from its next release on. This is so for every folder but `extra/` and `host/`.  
- `USED_ONLY := ["parse"]` in a module names words that only its `use` brings in.  
- Begin the file with a comment saying what the module does, then run `scripts/library-page.sh`, which puts it on this page.  

<!-- TODO move ALL these (back) into their /lib/ folder !! -->  
library-xml.md  
library-cli.md  
library-collections.md  
library-complex.md  
library-compress.md  
library-config-formats.md  
library-csv.md  
library-diff.md  
library-dogfood-apps.md  
library-fractions.md  
library-functions.md  
library-geometry.md  
library-graphs.md  
library-intervals.md  
library-json-tools.md  
library-map-helpers.md  
library-markdown.md  
library-matrix.md  
library-money.md  
library-numeric.md  
library-path.md  
library-primes.md  
library-reference.md  
library-regex.md  
library-slugs.md  
library-tables.md  
library-template.md  
library-time-patterns-durations.md  
library-unicode.md  
library-uuid.md  

## prelude  

The words every program has without `use`; only those it calls come along. Among them:  

- `first(xs)`, `last(xs)`: also written `xs.first()`, `xs.last()`  
- `mean(xs)`: the arithmetic mean  
- `round_to(x, places)`: x rounded to that many digits after the point, also `round(x, places)`  
- `replace(t, old, new)`  
- `is_digit(c)`, `is_alpha(c)`, `is_alphanumeric(c)`, `is_space(c)`  

<!-- generated below by scripts/library-page.sh -->  

## Module headers  

### agent  

The standard module agent: `use agent`. `agent("summarize this text")` sends the prompt as given to Claude (the  
Anthropic Messages API) and gives its answer as text; `agent(prompt, model: "claude-opus-5-5")` names another model;  
`agent("33/3", int)` asks for a value of that type, written as JSON, and gives it: `x: int = agent("33/3", int) as int`.  
The key is the run option or the variable ANTHROPIC_API_KEY (console.anthropic.com).  

### audio  

The standard module audio: another name of sound, `use audio` is `use sound` (wiki/sound.md)  

### bits  

The standard module bits: `use bits`, whole numbers as the bits of a 64-bit word (or of a narrower width) and as  
bytes, floats as their IEEE 754 bytes: int_bytes(258, 16) is [1, 2], float_bytes(1.0, 32) is [63, 128, 0, 0],  
popcount(255) is 8. Widths are in bits, 8, 16, 32 or 64; the byte order ByteOrder.big (most significant first) or  
ByteOrder.little.  
An int is a signed 64-bit word here: an unsigned 64-bit value of 2^63 or more reads as its negative twin.  

### c  

C functions a program calls through the native wax: one line each, the C function's own shape,  
`name(parameter: type…): result from 'library'` (wiki/c.md), lowered by wax/extensions/c/foreign.wax. The native wax  
loads the library (c: the process, m: libm, sqlite3: libsqlite3) and calls the function. `use c` takes all of them.  
The types (wax/extensions/c/foreign.wax):  
  i32 i64 f32 f64   a number of that width  
  text              a wax text, the host's NUL-terminated copy (a `const char *`); as a result, a `char *` read back  
  handle            a C pointer the program holds as an id (`sqlite3 *`, `sqlite3_stmt *`)  
  out               an out-pointer the call fills (`sqlite3 **`): no argument; the first one's pointer is the result  
  void              no result  
Nothing here is wax's own way of doing a thing: every line is the C function as C has it, for programs that call C on  
purpose; where wax has the word itself, the wax word is the one to use. One line per C function: libm's functions are  
lib/native/m.wax's lines (`use m`). Any other C function is one line in the program itself.  

### callbacks  

The standard module callbacks (wiki/c.md): a wax function C calls back, `qsort(base, n, 8, c_callback(compare,  
["handle", "handle"]))`. c_callback hands C one of a fixed set of C functions (lib/native/callbacks.h trampolines); C  
calling it calls this module's c_callback_fired(slot, arguments…) during the C call that called back: directly in a  
program built natively, else through the native host (wax/extensions/native/host_words.wax callback_answered). Its  
arguments' C types, each "i32", "i64" or "handle" (a pointer, held as a handle as every C pointer is), at most  
CALLBACK_ARGUMENTS; its number or yes/no result goes back to C  

### channels  

The standard module channels (wiki/async.md "Channels"): `ch = channel()` hands values from one task to another  
within one run. A task runs to its end once started (lib/tasks.wax), so `ch.send(v)` leaves the value waiting in the  
channel; `ch.receive()` takes the oldest, running the tasks until one sent a value; `for v in ch {…}` receives until  
the channel is closed and empty. `channel "chat"` is the machine-wide channel of that name: every program that has it  
receives what is sent from then on, as JSON carries it, and a receive waits for another program. Sending on  
a closed channel is an error, and so is waiting when no task is left to send.  

### classical  

`use classical`: every proposition holds or does not (wiki/proposition.md), the axiom a proof of it rests on  

### cli  

The standard module cli (wiki/library-cli.md): command line options parsed from a spec, a list of maps, one an  
option: {name: "count", short: "n", kind: "int", default: 1, help: "how many"}. parse_args(spec, argv) gives every  
option's value in a map, with help: yes for -h or --help (then nothing is checked); a mistake raises "cli: …".  
parse_commands(globals, commands, argv) reads git-style commands. cli_help, cli_commands_help and cli_command_text  
write the help in python argparse's layout.  

### clustering  

The module clustering (`use clustering`, notes/emeans.md): k-means and e-means over points, each a list of  
numbers. kmeans is Lloyd's algorithm. emeans is e-means (Bessa, Mazaré, Szilvasy, Touvron, Picard, Douze, Jégou,  
"e-means: outperforming k-means (in one-tenth the epochs)", arXiv 2611.09501, 2026): mini-batch k-means whose  
centroids are exponential moving averages of counts and sums, with a cosine-annealed step, dead clusters revived by  
splitting a donor, the last epoch's means as the final centroids, and batch size and step from the paper's scaling  
laws. Both start from k points drawn at random; seed(n) makes a run repeat.  
kmeans(points, k) gives a Clustering: `centroids`, `labels` (each point's cluster, 1 to k) and `error` (the mean  
squared distance of a point to its centroid). emeans(points, k) at equal epochs has a lower error than Lloyd's.  
kmeans_steps(points, k, iterations) and emeans_steps(points, k, epochs) give the centroids after each step, for  
animations. seed(n) of random first makes a run repeat.  

### code  

The standard module code: `parse "1 + 2 * x"` reads a text as code, the data `data (1 + 2 * x)` quotes  
(wiki/reflection.md), and a node prints as the code it stands for (wiki/node.md), both by wax's own reader and  
formatter, parse.wasm beside the compiler (wax/extensions/reading/parse.wax)  

### collections  

The standard module collections (wiki/library-collections.md): Stack, Queue, Deque, Set, Counter, PriorityQueue,  
LRUCache and Ring, each a class over a list built from its items, `Queue([1, 2, 3])`, or empty, `Stack()`. A Set and a Counter  
keep the items as given and count each value once, a PriorityQueue gives its smallest item first, the earlier on a  
tie; an LRUCache of a capacity forgets its least recently used key when a new one comes, and a push into a full Ring  
of a capacity drops its oldest item and gives it. Python's and Java's method  
names work as aliases (append, offer, poll, appendleft, popleft, put). OrderedMap(): wax maps keep insertion order, an  
ordered map is of protocol [[map]].  

### collector  

The standard module collector: the garbage collector of the program's own run on the native wax (wiki/library-collector.md).  
`collect()` collects the heap now; `collecting(no)` pauses collecting, so a heap that fills stops the run loudly, and  
`collecting(yes)` resumes it  

### color  

The standard module color (wiki/graphics.md): a Color holds one number 0xAARRGGBB and prints as its name or as CSS  
writes it, #RRGGBB or #RRGGBBAA. The named colors, rgb, hsv, mix, with_alpha and alpha_of; draw paints them, and  
light adds: red + blue is #ff00ff.  

### complex  

The standard module complex (wiki/library-complex.md): Complex(re, im), its arithmetic with + - * / and == taking a  
Complex and a plain number on either side, its length and angle, polar form and the principal exp, log, sqrt, pow,  
sin and cos. Its text writes each part as the number it is, the imaginary one with i: 3+4i, 3-4i, i, -i, 2.5i, 0.  
The words that math already has for plain numbers are complex_… here (complex_abs, complex_sqrt …), and abs(z)  
works too; cadd, csub, cmul and cdiv are other names of + - * /.  

### compress  

The standard module compress (wiki/library-compress.md), in plain wax: DEFLATE (RFC 1951) and its gzip (RFC 1952)  
and zlib (RFC 1950) wrappers. inflate(bytes) reads stored, fixed and dynamic Huffman blocks; deflate(bytes) writes a  
fixed Huffman block of LZ77 matches (hash chains over a 32 KB window), or stored blocks when those are smaller, so  
gzip and zlib read it; compress and decompress are zlib's. Every word takes a text (its UTF-8) or a list of bytes and  
gives a list of bytes, which from_utf8 reads as text: from_utf8(gunzip(gzip("hello"))) is "hello". Corrupt input  
raises, saying what is wrong.  

### constructive  

`use constructive`: the program's proofs are constructive (wiki/proposition.md "Logic with excluded middle"); wax  
verify refuses a proof resting on an axiom of lib/classical.wax, naming it, and its other proofs stand  

### cron  

The standard module cron: `use cron`, the 5-field cron expressions of Vixie cron (crontab(5)): minute, hour, day of  
month, month, day of week, each `*`, a number, a range a-b, a step */n or a-b/n, or a list of those; months JAN-DEC  
and days SUN-SAT by name in any case, 7 Sunday as 0; @yearly @annually @monthly @weekly @daily @midnight @hourly.  
When day of month and day of week are both restricted (neither starts with *), either one matching is enough.  
cron_next("*/15 * * * *", "2026-11-04 10:07") is the Instant 2026-11-04T10:15:00Z; a time is an Instant,  
milliseconds since 1970 or a UTC text "yyyy-MM-dd HH:mm"; the zone (lib/time's zone names, UTC by default) is the  
wall clock the fields are read on: a local time a DST change skips never fires, a repeated one fires once, at its  
first occurrence. An invalid expression raises, naming the field.  

### crypto  

The web's Crypto interface: `use crypto`. randomUUID() is the browser's crypto.randomUUID (RFC 9562 version 4), as  
lib/uuid.wax makes it.  

### csv  

The standard module csv (wiki/library-csv.md, RFC 4180): CSV text as rows of texts or, under its header row, as maps,  
and back. Quoted fields keep commas, doubled quotes and line breaks; lines end in LF or CRLF; csv_text quotes a  
field only when it holds a comma, a quote or a line break, and ends each line in CRLF.  

### diff  

The standard module diff (wiki/library-diff.md): diffs of lists and texts by a longest common subsequence  
(deletions before insertions where both are possible), git's unified diff of two texts and its patch applied back,  
and a similarity ratio. A text's lines are split at "\n", the empty text has none.  

### display  

The screen (wiki/graphics.md "Sizes", wiki/unit.md): `display.width`, `display.height` in pixels, its density  
`display.dpi` a quantity that turns lengths into pixels, `3cm * display.dpi`; read only, the host's primary display  

### draw  

The standard module draw (wiki/graphics.md): `use draw`, a canvas of colored pixels, shapes drawn on it, and show()  
putting it on the screen: natively in a window, with no window (`--no-window`) a PNG in the temporary folder. The  
canvas is color's Picture, shown and saved as image shows and saves one; its colors are color's (rgb, hsv, the named  
colors, with_alpha)  
A color is a number 0xAARRGGBB. paint shows the canvas (the playground's canvas, natively a PNG).  
paper: the canvas before anything is drawn, as paint shows. The named colors: black white gray red green blue yellow  
orange purple.  
cell(v): the pixel a coordinate falls in. rgb(r, g, b): r, g, b from 0 to 255. with_alpha(color, alpha): alpha from 0  
(invisible) to 1 (opaque). alpha_of(color).  
clear_shape, rect_shape, circle_shape: what draw_shape's kind says. pixels_for(width, height): the pixels the canvas  
keeps here: none when they are on the GPU. channel_mix(color, under, a, place): one channel (its place 65536, 256 or 1)  
of color over under, by alpha a from 0 to 255.  

### earthquakes  

The standard module earthquakes (wiki/world.md): the world's earthquakes as the USGS reports them (GeoJSON feeds  
updated each minute, no key). `quakes(4.5).take(3)` gives the last day's quakes of at least that magnitude, then each  
new one as it is reported. A quake is a map: title, place, mag, time (ms since 1970), url, tsunami, alert …  

### encoding  

The standard module encoding (wiki/library-reference.md "Encodings"), in plain wax: texts or byte lists written in  
base64 (RFC 4648), base32 and base32hex (RFC 4648 sections 6 and 7), hex, base58 (the Bitcoin alphabet), ascii85  
(Adobe/btoa) and z85 (ZeroMQ RFC 32): `base64_encode("foo")` is "Zm9v", `base32_encode("foo")` "MZXW6===". Each  
X_decode gives the text the bytes spell as UTF-8, X_decode_bytes the bytes; a character outside the alphabet raises,  
naming its place. base64, base32 and hex regroup the bytes' bits into digits of 6, 5 or 4 bits; base58 changes the  
radix of the whole number; ascii85 and z85 write each 4 bytes as 5 digits of base 85.  

### english  

The standard module english: `use english`. English phrases as plain functions, called with their preposition as a  
label (wiki/argument.md "Named arguments"): `add 4 to: pixels` is `pixels.add(4)`. A list is shared, so the call  
changes the caller's.  

### events  

Named events (wiki/signal.md, wiki/keyword.md emit, listeners): each event's listeners in the order they listen,  
`listen("alarm", data => …, no)` adds one, `emitted("alarm", data)` runs them in that order with the event's data and  
gives the last one's value (ø when none listens), a listener that listens once gone after its first run. A listener  
is a value, so it is removed by itself, `unlisten("alarm", h)`, or by its number within the event, counted from 1.  

### exact_reals  

The standard module exact_reals: `use exact_reals`, every equality decided: exact reals as a field closed under  
roots and powers of ℯ, the decided core of lib/reals.wax, which adds every function value pragmatically (Lean twin:  
Hyper/RealClosure.lean; why == is right: notes/exact-reals-proof.md). A Real is a fraction of two sums of terms  
c·√r·π^a·ℯ^x·α^k…: c a rational of lib/exact.wax, r a whole radicand without square factors, a a rational power of  
π, x any Real, and α a root: a real root of a polynomial over the reals made before it, the one its polynomial has  
between two rational bounds. exact_pi, exact_tau and exact_e are π, τ and ℯ, real(n) and real(x) make one of an int  
or an exact number. + - * / and whole powers ^ stay exact: √3 * √3 is 3, π/2 stays π/2, (√2 + √3)² is 5 + 2√6,  
1 / (1 + π) stays 1/(1 + π). √x and root(x, k) take any root of any real: √(1 + √2) is a root of y² - (1 + √2), and  
its square is 1 + √2 again; x ^ (p/k) is root(x, k) ^ p. exp(x) and exact_e ^ x are ℯ^x for every real x: ℯ^√2,  
ℯ^π, ℯ^(ℯ^√2).  
== is decided, never guessed: by Schanuel's theorem π and the ℯ^x of different x satisfy no equation, so  
sums of different terms differ, and a root is zero in a sum exactly where the greatest common divisor of the sum and  
the root's polynomial has the root (notes/exact-reals-proof.md). < and > compare by rational bounds, refined until  
they tell. text(x) writes it as read: 2π, 3√2, √π, 3/π, 2 + 2π, ℯ², 3π/4, √(1 + √2), ℯ^√2. float(x) is the nearest  
float, digits(x, count) its first count significant digits, exact. sin(x) and cos(x) of a whole number of π/2 are  
exact. The number sets ℕ ℤ ℚ ℝ hold what they hold: √2 ∈ ℚ is no, 2/3 ∈ ℚ yes.  

### exact  

The standard module exact (wiki/number.md): `use exact`. An exact number is one without bounds or rounding, a whole  
numerator over a positive whole denominator in lowest terms (types/exact.wax). exact(n), exact(n, d) and exact("2/3"),  
exact("-1.25"), exact("0.3̅") make one; + - * / ÷ % and the comparisons take an exact number or an int on either side, ^ a  
whole power, and a whole number over another is exact. text(x) is "2/3" or "-5", decimal(x) the decimal with its period  
overlined, "0.3̅"; numerator, denominator, abs, floor, ceil and round (halves away from zero) stay exact; float(x) is  
the nearest float, int(x) truncates toward zero.  

### fast_math  

The standard module fast_math: `use fast_math` rebinds sin, cos, exp, pow and atan2, in the files using it, to  
lib/machine_math.wax's polynomials, for hot loops such as shaders run on the CPU. Their precision is machine_math's,  
said there.  

### fast  

The standard module fast (wiki/fast.md): `use fast`. Decimals are floats, `0.1` the float nearest it, as graphics and  
sound take them: `x = 0.5` holds what `sin` gives. The graphics and sound modules include the same line, so a program  
that uses one is fast too, while the other modules it uses, money's, stay exact.  

### feeds  

The standard module feeds (wiki/world.md): events from the internet as one kind of value, a Feed. `feed.next()` takes  
its events one at a time, ø once the source has ended, `feed.take(n)` the next n. A source module (lib/wikipedia.wax,  
lib/earthquakes.wax, lib/polymarket.wax) makes its feed with streamed, polled or watched and names its URL.  
A stream is read in windows of curl; each window resumes from the last event's id, so nothing is lost between windows.  

### file  

The standard module file (wiki/standard-library.md, wiki/script.md), in plain wax: `use file`. read, write, exists,  
is_folder, write_bytes, list_files, home_expanded and program are the types module's words; this module adds appending, globs,  
a file's lines, temporary files and folders, and removing files: delete_file and delete by C's unlink, remove_file  
to the Trash. The C words run natively; a page, which has no C library, has none of them yet.  
They call the adapter std_io: the file system natively, the page's in-memory files in the browser. A file URL in the  
program also works.  
- write(path, text), read_bytes(path), append_file(path, text), exists(path), list_files(folder)  
- write_bytes(path, bytes): a file's bytes as a list of ints 0 to 255 (a .wasm a wax-written emitter writes)  
- delete(path): the file removed; a missing file is refused, naming the path  

### foreign  

The standard module foreign: the program's side of a C function it calls, a foreign line `getenv(name: text): text from 'c'` (its rule:  
extensions/c/foreign.wax; the section that describes it for the native warp: extensions/c/functions.wax). A text goes to C  
as the address of its bytes and a NUL, the texts of one call one after another in the memory from the Bytes cell, after those  
of the calls it runs within; a text C gives back is copied from where its pointer points, an empty one for NULL. An  
int32 crossing to C is an address of the module's memory, which the native warp gives C as its pointer. A module whose  
foreign lines call C uses it; outside the types module, so only a program that calls C imports C's memmove, free,  
strnlen and memcpy, which a host without C (wasmtime) lacks.  
(the types module's host machinery, in the compiler's folder: core/paths.wax used_path)  

### forest  

The standard module forest: a million trees (or any square of them) on a regular ground, placed from their index,  
culled by chunk. Nothing is stored per tree: a 1000 by 1000 grid, one tree a cell, its shift and species a mix of  
the cell. A view keeps the chunks whose boxes meet the frustum and draws only a budget of them, near ones as whole  
trees and far ones as a few of that chunk's own trees. Near and mid trees can be instanced meshes (meshlets); far  
ones stay billboards, or baked impostors of the same meshes when that atlas entry is there. It is not Nanite: no  
cluster hierarchy. A grove keeps one world bound and cone per draw, so a GPU cull can drop clusters  
(notes/forest.md).  
A spot is a tree's [x, z, height, species]; a sprite the GPU row of a billboard, [x, z, height, flags], its flags the  
species, its detail times SPRITE_DETAIL, plus SPRITE_TREE for a tree; a place is meshlets' [x, z, yaw, scale].  

### fractions  

The standard module fractions (wiki/library-fractions.md): exact fractions, the exact numbers of lib/exact.wax.  
fraction(n, d) is n/d in lowest terms, its denominator positive; + - * / and the comparisons take a fraction and an  
int on either side. parse_fraction("1 1/2") is 3/2, from_decimal("0.125") 1/8, from_float(0.1) the float's binary  
value exactly (3602879701896397/36028797018963968, as Python's Fraction(0.1)); limit_denominator(x, max) the closest  
fraction with a denominator up to max; mixed_text(3/2) is "1 1/2"; continued_fraction(x) its floor terms and  
from_continued_fraction(terms) back; fraction_pow(x, k) an exact whole power. Numerators and denominators have no  
bounds.  

### frames  

The standard module frames (wiki/graphics.md "Input and frames"): `on frame {…}` runs each frame of the window until  
it closes, its paintings shown in it, once where none opens (--no-window); `on click {…}` runs as the mouse button goes  
down; `on exit {…}` runs once the program and its frames are done. The frames start at the run's end (finished), after  
the program  

### functions  

The standard module functions (wiki/library-functions.md): functions over functions. memoize(f) remembers f's  
results by argument; retry(f, attempts, delay) calls f until it succeeds, waiting delay ms, then twice as long, before  
each retry, the last failure raised again; throttle(f, ms) and debounce(f, ms) limit by the wall clock how often f  
runs, a call they drop answering the last result.  

### geometry  

The standard module geometry (wiki/library-geometry.md): points and vectors as lists of numbers ([x, y] or  
[x, y, z]), polygons as lists of [x, y] points (open: the last point is not repeated), geographic points as  
[latitude, longitude] in degrees.  

### gpu_passes  

The standard module gpu_passes (wiki/graphics.md "Fields and passes"): a list of passes is a pipeline, run in the  
order written. Each pass but the last draws into the field of its name, kept on the GPU from frame to frame at the  
painting's size; the last shows in the window. A shader reads a field as `$name(at)`, at the pixel `at`: the latest  
written earlier in the frame, else last frame's, so a shader reading its own name reads what it drew the frame before.  
Passes of program functions carry the fields the program declares (`ink = field(1, 320, 180)`): every list of them  
shares these, made at their size, which its functions read at a cell, `ink(x, y)`; a list whose last function draws  
a field too shows nothing  

### graphs  

The standard module graphs (wiki/library-graphs.md): directed or undirected graphs over any node values, weighted  
(an edge [u, v, weight]) or not ([u, v], weight 1), with breadth- and depth-first orders, the fewest-edges and the  
cheapest path (Dijkstra, A*), topological order, components and a minimum spanning tree; disjoint sets (union-find)  
of the elements 1 to n, disjoint_set(n). Every walk is a loop over  
an explicit queue or stack, so long chains work. Nodes keep the order they first appear in among the edges,  
neighbours the order of their edges, and every result follows that order.  

### hash  

The standard module hash (wiki/standard-library.md "hash"), in plain wax: `use hash`, of a text's UTF-8 bytes or a  
list of bytes 0 to 255. md5 (RFC 1321), sha1, sha224, sha256, sha384 and sha512 (FIPS 180-4) as lowercase hex, and  
sha256_bytes and sha512_bytes as the digest's bytes; crc32, the CRC-32 of  
zlib, gzip and PNG, as a number: `crc32("hello")` is 907060870; hmac(key, message, algorithm) of RFC 2104 with any of  
them, sha256 by default, its algorithm a case of HashAlgorithm: `hmac("key", "message", algorithm: HashAlgorithm.sha1)`  
is "2088df74d5f2146b48146caf4965377e9d0be3a4". sha256 and sha512 are one SHA-2 of 32- and of 64-bit words: sha256's constants are the high  
halves of sha512's; sha384 and sha224 start elsewhere and keep fewer words, sha224's start the low halves of sha384's.  

### html  

The standard module html (wiki/library-dogfood-apps.md "comment_board", wiki/library-template.md): text made safe  
inside HTML and read back. html_escape writes HTML's special characters as entities; html_unescape reads numeric  
character references (&#39; &#x27;) and the common named ones back, anything else staying as written.  

### hyperreal  

The standard module hyperreal (wiki/hyperreals.md): `use hyperreal`. ε (epsilon), the canonical infinitesimal, is  
bigger than 0 and smaller than every positive real; ω (omega) = 1/ε is bigger than every real; ε * ω is 1.  
A Hyperreal is a finite sum of powers of ε (ω being ε⁻¹), each times an exact real of lib/reals.wax: 1 + 2ε + ε²,  
3ω - 1, πε. + - * and whole powers are exact, / by a single term (2ε, ω², a number) too; dividing by a sum (1 + ε)  
would need an infinite series and is refused. Comparing reads the term of the lowest power of ε, the largest one:  
ω - 1000 < ω, 1 + ε > 1, πε < 4ε. hyper(x) makes one of a Real or an int.  

### i18n  

The standard module i18n: `use i18n`. Translations are data, one map per language; a message is a text with {name}  
holes, or a map of plural categories (Unicode CLDR: zero one two few many other) chosen by the value `count`:  
  messages = {en: {cart: {one: "{count} item", other: "{count} items"}}, de: {cart: {one: "{count} Artikel", other: "{count} Artikel"}}}  
  translate(messages, "de", "cart", {count: 3}) is "3 Artikel"  
A language the messages lack, or a message one language lacks, comes from the first language (de-AT reads de first).  
A key no language has is the error `no translation of <key>`, never an empty text; a plural map without the category  
falls back to `other`. Plural categories of whole numbers only (CLDR's v and f operands are not modelled).  
translate(messages, language, key, values). i18n_message(messages, language, key): the message of a key: in the  
language, its base language (de for de-AT), else the first language. i18n_plural_form(forms, category): a plural  
message's form for the category, else its form other. i18n_filled(message, values): the text with each {name}  
replaced by the value named name. plural_category(language, n): the CLDR plural category of a whole number in a  
language: "one", "few", "other", ...  

### idna  

The standard module idna: `use idna`, Punycode (RFC 3492) and internationalized domain names.  
punycode_encode(code points or a text) is the ASCII Punycode, punycode_decode(t) the text back (its code points  
punycode_decode_points(t)). domain_to_ascii("bücher.example") is "xn--bcher-kva.example", domain_to_unicode  
the way back: a pragmatic UTS #46 (non-transitional, so ß stays ß): labels split on . and the dots U+3002, U+FF0E,  
U+FF61, each lowercased and put in NFC (lib/unicode), a label with a code point past ASCII written as xn-- and its  
Punycode. Not done: UTS #46's full mapping table (only lowercasing and NFC), its disallowed code points, the bidi  
rules (RFC 5893) and the CONTEXTJ/CONTEXTO rules (RFC 5892); a label of more than 63 characters raises  

### image  

The standard module image: pictures (color's Picture, Colors row by row from the top left) loaded, made, changed,  
shown and saved. `image("photo.jpg")` reads a BMP, a baseline JPEG or a PNG; `image(64, 48, pixel)` makes one from a  
function of the column and row. Each change gives a new picture: flipped, mirrored, cropped, tinted, grayed, blurred,  
each_pixel. paint shows one in the window, with no window (`--no-window`) as a PNG in the temporary folder; save  
writes a .bmp, by any other name a PNG  

### ini  

The standard module ini (wiki/library-config-formats.md): `use ini`, INI configuration text read into a map and  
written back. parse_ini(t) gives a map: each [section] a map of its keys, the keys before any section at the top  
level beside them.  
- a line is a [section], a key = value or key: value pair (the first = or : splits), blank, or a comment starting  
  with ; or #; anything else is refused naming its line  
- comments are whole lines only: a value keeps a ; or # inside it (url = http://x/#top)  
- keys, values and section names are trimmed; keys keep their case; values stay texts, no numbers or booleans guessed  
- a value wholly inside matching "…" or '…' loses those quotes, no escapes inside, so spaces at its ends can be kept  
- a key twice in one section, or a section twice, is refused, as Python's strict configparser, never merged  
- a section name is taken whole: [a.b] is the section "a.b", no nesting  
to_ini(m) writes the top-level values first, then each map as a [section]; a map deeper down is refused  

### intervals  

The standard module intervals (wiki/library-intervals.md): an Extent runs from lo to hi, half-open [lo, hi) by  
default, closed [lo, hi] made by closed_extent; its ends are numbers (time Instants once wax has them).  

lo is always included, each extent decides its own hi end: a point p is in e when lo <= p and p < hi (or p == hi for  
a closed one). Two extents overlap when they share a point: [1, 3) and [3, 5) don't, [1, 3] and [3, 5) do (in 3). A  
half-open extent with lo == hi is empty and overlaps nothing; a closed one is the point lo. An intersection's hi end  
is that of the extent ending first (closed only if every extent ending there is); extent_union joins overlapping or  
touching extents and refuses disjoint ones (merge_intervals gives the list). The gaps of subtract_intervals are  
half-open up to each busy start and start at each busy end.  

### jpeg  

The standard module jpeg: a JPEG file's pixels, in plain wax (lib/image reads pictures with it). jpeg_picture(bytes)  
is its Picture: width, height and pixels, Colors row by row from the top left. It reads baseline JPEGs, what cameras  
and most programs write: 8-bit, Huffman coded, gray or YCbCr at any sampling (4:4:4, 4:2:2, 4:2:0), with or without  
restart markers. A progressive, lossless, arithmetic-coded or CMYK one is refused, saying so.  

### json_tools  

The standard module json_tools (wiki/library-json-tools.md): tools over JSON values, that is ø, bools, numbers,  
texts, lists and maps with text keys of them. JSON Pointer (RFC 6901): json_pointer_get(doc, "/a/0"), also in its  
URI fragment form "#/a/0". JSON Patch (RFC 6902): json_patch(doc, ops). JSON Merge Patch (RFC 7396):  
json_merge_patch(target, patch). A JSON Schema (2020-12) validator: json_validate(doc, schema) is the list of  
errors, each led by the JSON Pointer of its place, empty for a valid doc. Nothing changes its input: every tool  
first copies what it is given into fresh maps and lists.  

### json  

The standard module json (wiki/json.md): `use json`. parse_json(t) reads JSON, and JSON5's freedoms too: // and /* */  
comments, 'single' quotes, trailing commas, bare keys and numbers such as +1 and .5. JSON is YAML's flow style, so  
the reading is yaml's flow reader on a cursor of C comments. An object reads as a map<text, any>, an array as a  
list<any>. to_json(x), also `x.json`, writes ø, bools, numbers, texts, lists, maps and instances of a class  
compactly: `{a: 1}.json` is {"a":1}, a key written as text; ∞ and NaN have no JSON form.  
parse_json(t) is also written `json.parse t`.  

### keys  

The standard module keys (wiki/graphics.md, Input and frames): the keys are one enum Key, each case spelled as a  
window or the playground's canvas names the key (`Key.up == "ArrowUp"`), Key.none for no key; `held_key() == Key.left`  
while the arrow is held, `on(Key.escape, { … })` runs as the key goes down. A key's code is its character's, the arrows  
and modifiers above them (lib/host/native/window.wax key_code)  

### laws  

A law run on values (wiki/law.md "Checking a law"): wax verify compiles each law the program states into a list of  
trials, one for each choice of its binders' values, every binder taking the values of its type  
(wax/extensions/law_runs.wax), and law_tried prints its verdict as wiki/proof.md writes it. The words are the rules',  
brought in unsaid where they write them (core/pipeline.wax standard_brought), so a program that runs no law carries  
none  

### list  

The standard module list (wiki/standard-library.md "list"): words over lists every program gets without a `use`,  
`zip(a, b)` or `a.zip(b)`. The types module's own list words (index_of, sorted, sum, min, max, last) are not  
repeated here.  
`use list` is needed only for the qualified `list.zip(a, b)`; `unique(xs)` or `xs.unique()` needs no `use`.  
- unique(xs), zip(a, b), enumerate(xs), product(xs), take(xs, n), drop(xs, n), flatten(xs), chunk(xs, n),  
  window(xs, n), median(xs), flat_map(xs, f), max_by(xs, f), min_by(xs, f), zip_with(a, b, f), sum_by(xs, f),  
  interleave(a, b), take_while(xs, f), drop_while(xs, f), argmin(xs), stdev(xs), last_n(xs, n), index(xs, x)  
- partition(xs, f): [kept, rest]: the elements f holds for, and the others  
- group(xs, by): {key: [elements]}: the elements by the text of the value `by` gives each: group(words, by: w => w[0])  
- tally(xs): {element: how often}  
- rotate(xs, n): the elements moved n places to the left  
- dedupe(xs): without runs of equal neighbours  
- scan(xs, start, f): the running results of f: scan([1, 2, 3], 0, (a, b) => a + b) is [1 3 6]  
- argmax(xs): the index (from 0, like xs[i]) of the greatest element, the first of equal ones  
- pairwise(xs): the neighbours: pairwise([1, 2, 3]) is [[1 2] [2 3]]  
- split(xs, at): [the first n, the rest]  
- cartesian(a, b): every pair of an element of a and one of b  
- mode(xs): the most frequent element, the first of equally frequent ones  
- variance(xs): the population variance and standard deviation  
- index_where(xs, f): the position (from 1, like index_of) of the first element f holds for, 0 when none does  
- fill(n, value): n copies of value: fill(3, 0) is [0 0 0]  
- minmax(xs): [smallest, greatest]  
- extend(xs, ys): Python's list methods: extend appends each of ys in place, index is the position from 0  
- concat(xs, ys): JavaScript's concat: a new list of xs then ys  

### logic  

The logic a program gets by `use logic` (wiki/proposition.md, notes/OLD/coc-t6a6.md): the connectives as propositions of  
their own, and the one door the theory leaves open. True and False are the kernel's own words (kernel/logic.wax  
logic_declared), not declared again here: false_elim and negated speak of the same False programs write.  

### machine_math  

The standard module machine_math: the C library's sin, cos, exp, pow and atan2 as polynomials of plain wasm  
arithmetic, named fast_sin … fast_atan2, for hot loops such as shaders run on the CPU: 10^7 calls of sin or atan2  
take ~0.6 s through the C library, ~0.05 s so. Each takes and gives floats; the largest error against the C  
library, measured on 20001 points:  
  fast_sin, fast_cos   1e-11 for |x| ≤ 1000 (grows with |x|: the reduction by τ loses the digits of x / τ beyond 2^52)  
  fast_exp             8e-14 relative, from x = -700 to 700  
  fast_pow             1e-14 relative, base > 0; a negative base takes whole exponents only (others give nan)  
  fast_atan2           3e-12 radians  

### map  

The standard module map (wiki/library-map-helpers.md, wiki/standard-library.md "map"): maps combined, filtered and  
turned around, and paths into data of maps inside maps and lists. Every function gives a new map; only popitem  
changes the map it is given. A path is a list of map keys and 0-based list positions:  
get_path({a: [{b: 5}]}, ["a", 0, "b"]) is 5.  
merge(a, b) or a.merge(b), map_values(m, f), invert(m) (the values become the keys: {a:1 b:2} → {1:"a" 2:"b"}),  
pick(m, wanted) (only the entries of the given keys that m has), omit(m, unwanted) (the entries of m without the given  
keys), from_pairs(pairs) ([["a", 1] ["b", 2]] → {a:1 b:2}), entries(m) (the opposite of from_pairs), filter_values(m, f)  
(the entries whose value f holds for), get_or(m, key, fallback) (the value of key, or fallback when m has none),  
find_key(m, f) (the first key whose value f holds for, ø when none). These are standard functions of every program, no  
`use` needed; `use map` only for the qualified map.merge(a, b). Python's dict methods: items(m) are the entries,  
setdefault(m, key, fallback) keeps the default for a missing key and gives the key's value, popitem(m) is the last entry as [key value], removed from m in place (Python's dict.popitem).  

### markdown  

The standard module markdown (wiki/library-markdown.md): markdown_html(t), Markdown to HTML in CommonMark's output  
form. Blocks: ATX headings, paragraphs, fenced code (its info word the language class) and indented code, block  
quotes, bullet and ordered lists (nested by indentation, loose when a blank line parts their items), thematic  
breaks, GFM tables with alignment, and HTML blocks passed through (a line starting with a tag, up to a blank line).  
Inline: *em* and _em_, **strong** and __strong__, ~~strike~~, `code`, [links](url "title"), ![images](url),  
<autolinks>, inline tags passed through, hard breaks (two spaces or a backslash at a line's end), backslash escapes  
and the entities written as such. Not covered: setext headings, reference links, lazy continuation lines and  
CommonMark's finer delimiter rules.  

### markup  

The standard module markup (wiki/html.md): a web page built by plain calls. A tag is a function whose block holds  
what stands in the element, `div { h1 { "Fruit" }; p { "hello" } }`; its attributes are named arguments,  
`a(href: "/about") { "About" }`, `input(name: "age", type: "number")`. The block is code: a loop or an if in it makes  
the elements it runs, `ul { for fruit in fruits { li { fruit } } }`, a text or number it ends in is the element's  
text, and a list it ends in is its content in that order, `p { ["Fresh ", b { "pears" }, " today"] }`.  
`on click { … }` in an element's block is its handler, the event's data its `it`.  
`html { … }` is the page; its named arguments are the page's facts, `html(lang: "en", title: "Shop") { … }`.  
The page is drawn by running its blocks, and drawn anew after each handler, so it shows the program's values as  
they are then. `state(0)` in a component is a value the component keeps from one drawing to the next, by its place  
in the page, or by its key under `keyed(item) { … }`. `to_html(page)` is the page's HTML, which a page shown as  
text is too. `press(page, "+1")`, `fill(page, "name", "Ann")` and `submit(page)` act on the page as a visitor does.  

### math  

The standard module math (wiki/math.md, wiki/standard-library.md "math"), in plain wax: whole numbers (gcd, digits,  
bases, bits, divisors), the primes (wiki/library-primes.md): the primes up to a number, the next prime, prime factors;  
the circle's functions: sine, cosine, their inverses, degrees, rounding; and the long names of the C words  
(square_root for sqrt).  
It is used with `use math`, together with the C library libm.  
- gcd(a, b), lcm(a, b), clamp(x, low, high), sign(x), factorial(n), is_prime(n), is_even(n), is_odd(n), is_square(n),  
  divisors(n), prime_factors(n), to_radians(degrees), to_degrees(radians), bit_or(a, b), from_base(t, base)  
- round(x, decimals: n): x rounded to n decimal places, `round(x, n)` too: round(3.14159, 2) is 3.14  
- round_even(x): the nearest whole number, a half to the even one: round_even(2.5) is 2, round_even(3.5) is 4  
- lerp(a, b, t): the value a fraction t of the way from a to b, mix(a, b, t) too, which also takes two vectors  
- smoothstep(low, high, x): 0 up to low, 1 from high on, a smooth rise between: smoothstep(0, 2, 1) is 0.5  
- normalize(v): the vector of length 1 along v: normalize([3, 4]) is [0.6, 0.8]  
- floor, sine and the like, clamp and smoothstep take a vector too, each of its numbers: floor([1.5, 2.5]) is  
  [1, 2]; cross(u, v) is the vector at right angles to both, reflect(v, n) is v mirrored at the plane whose  
  direction n has length 1: reflect([1, -1], [0, 1]) is [1, 1]  
- digits(n): the decimal digits of a whole number: digits(1234) is [1 2 3 4]  
- choose(n, k): the number of ways to choose k of n (the binomial coefficient)  
- mod_pow(base, exponent, modulus): base^exponent % modulus without the huge power  
- percent(part, whole): part as a percentage of whole: percent(1, 4) is 25  
- isqrt(n): the whole square root, rounded down  
- to_base(n, base): the digits of n in a base up to 36: to_base(255, 16) is "ff"  
- bit_count(n): the one bits of whole numbers ≥ 0 (`&`, `|` and `xor` of whole numbers combine bits):  
  bit_count(6) is 2  
- bit_and(a, b): two's-complement bits of any whole numbers, by a + b = (a xor b) + 2 * bit_and(a, b):  
  bit_and(-129, 127) is 127  
The C names still work after `use math`, each with a note naming the word here (modules STD_ALIASES):  
- square(x), square_root(x), cube_root(x), power(base, exponent), exponential(x), natural_log(x), binary_log(x),  
  decimal_log(x), sine(x), cosine(x), tangent(x), arc_sine(x), arc_cosine(x), arc_tangent(x), arcsin, arccos, arctan,  
  hyperbolic_sine(x), hyperbolic_cosine(x), hyperbolic_tangent(x), ceiling(x)  
- logarithm(x, base): the logarithm of x to any base: logarithm(8, 2) is 3  
- angle(x, y): the angle of the point (x, y) from the x axis, in radians: C's atan2(y, x)  
- hypotenuse(a, b): the length of the long side of a right triangle with sides a and b  
- whole_part(x): x without its fraction, toward zero: whole_part(-2.5) is -2  
- remainder(a, b): what remains of a after taking out b as often as it fits, with the sign of a (C's fmod)  

### matrix  

The standard module matrix (wiki/library-matrix.md), in plain wax: a matrix is the list of its rows. Linear systems,  
inverses and determinants by one Gauss-Jordan elimination with partial pivoting; a singular matrix is refused where  
a solution is asked for.  
m[i][j] (m#i#j) reads and writes an element, printing and equality are those of lists. Locals are `var`: a  
program's own m or row stays apart from them. Words: matrix(r, c, f), filled_matrix(r, c, v), zeros(r, c), ones(r, c),  
random_matrix(r, c), identity(n), rows(m), cols(m), shape(m), transpose(m), matrix_add(a, b), scale(m, k),  
map_matrix(m, f), dot(u, v), matmul(a, b).  

### memory  

The standard module memory: linear memory by its bytes (samples/wasm/wasm_interop.wax). `memory.slice(at, end)` reads  
the bytes at…end-1, `memory.copy(bytes, at)` writes them from at on; addresses are byte offsets from 0  

### meshlets  

The standard module meshlets: clusters of triangles, a coarser regular grid, and which clusters a camera keeps.  
This is not Nanite and not the three.js meshlet renderer: there is no cluster hierarchy, no streaming, and no GPU  
draw. The cone test follows meshoptimizer's published bounds (MIT, Arseny Kapoulkine) as three.js uses it in  
MeshletDrawingPipeline (MIT); the code here is new. Coarsening is only a stride-2 heightfield (notes/meshlets.md).  
A point is [x, y, z], a triangle three points; a plane is [nx, ny, nz, d], inside where n·p + d >= 0; a place is  
[x, z, yaw, scale]: a point p of a tree becomes (x, 0, z) + scale · R(yaw) · p, world y up.  

### money  

The standard module money (wiki/library-money.md): exact amounts of an ISO 4217 currency, never floats. A Money is  
whole minor units (cents) and a currency code: money_of(12.34, "EUR") is Money(1234, "EUR"), its text "EUR 12.34". A  
number given as an amount or a factor is read as the decimal it is written as (12.34 is 1234/100 exactly), one finer  
than the currency's minor unit refused unless a rounding mode is given. `+` and `-` refuse two currencies.  
money_allocate(m, ratios) and money_split(m, n) share an amount by largest remainders, the parts always summing back  
(100 cents by [1, 1, 1] are 34, 33, 33). money_parse reads "€1.234,56" or "$1,234.56", money_format writes the "en"  
style €1,234.56 or the "de" style 1.234,56 €. No exchange rates.  

### mouse  

The standard module mouse (wiki/graphics.md, Input and frames): the pointer over the window's painting, in its pixels,  
whether its button is down and the wheel steps turned since the start. The window's events are taken in as a frame is  
painted or window_open is read  

### music  

The standard module music: another name of sound, `use music` is `use sound` (wiki/sound.md)  

### net  

The standard module net (wiki/standard-library.md net, part of `use script`): fetch(url) gets what a URL answers,  
post(url, body) sends a text there, natively by curl (lib/host/native/requests.wax), in a page by the browser. An answer of  
status 400 or more raises, naming what it said. post(url, body, headers) takes the headers as a map,  
post(url, body, {"x-api-key": key}): the map's pairs are the request's headers.  

### numerals  

The standard module numerals (wiki/number.md): the English number words, `one plus two` is 3. A program's own name of  
one of these words is the program's.  

### numeric  

The standard module numeric (wiki/library-numeric.md): roots, integrals, interpolation and polynomials over floats.  
A polynomial is the list of its coefficients from the constant up: [c0, c1, c2] is c0 + c1·x + c2·x².  

### ordering  

The standard module ordering: `use ordering`, texts in natural order, their digit runs compared as numbers:  
natural_sort(["a10", "a2", "a1"]) is ["a1", "a2", "a10"]  

### os  

The standard module os (wiki/script.md, part of `use script`): the environment, the command line, the commands a  
program runs and its standard input, in plain wax over C's libc and WASI. Programs start through process's run, a  
command line through sh.  
It goes through the adapter std_io; the browser has no environment (env gives ø) and no command line (args gives []).  
- env(name)  
- args: the command line arguments after the program file: `wax run prog.wax a b` gives ["a" "b"]  
- exec(words): `exec sh "crontab -l"`: the command (a sh template, its argument vector) run without a shell, what  
  it printed; natively only, the browser runs no processes  

### path  

The standard module path (wiki/library-path.md): file paths as plain text, POSIX style, no file system. A path's  
parts are split at "/", a leading "/" makes it absolute.  

### pga_draw  

The standard module pga_draw: the objects of pga drawn in perspective on draw's canvas. sketch(x, color) draws a  
point, a line or a plane of space (a Multivector of grade 3, 2 or 1), a Sphere, a Circle, or each one of a list;  
draw's own words, canvas(width, height), clear and show(), come with `use draw` beside it.  
Spheres and circles are not PGA objects (pga is R(3,0,1), which has no round ones): a Sphere is a center point and a  
radius, a Circle a center point, the plane it lies in and a radius. meet gives the intersections PGA has (line ⋏ plane  
a point, plane ⋏ plane a line) and the round ones as lists, empty where nothing meets: sphere ⋏ plane [the circle],  
sphere ⋏ line [the two points], one where they touch.  
coplanar(l, m) says whether two lines meet or are parallel, closest(l, m) gives their nearest points, distance(p, x)  
a point's from a line or plane, place(p) its coordinates rounded to three places; caption writes the legend or names  
a point on the picture. The camera orbits the origin: orbit(yaw, pitch) turns it, zoom(pixels_per_unit) scales the  
picture; z is up.  

### pga  

The standard module pga (wiki/3d.md "Algebra"): `use pga`, Clifford algebras of any metric and the projective  
geometric algebras of the plane and of space built on them. A Multivector holds the squares of its basis vectors  
(metric, e0 first) and one coefficient per basis blade (parts), the blade of index m being the product of the basis  
vectors whose bits m sets, in ascending order: in the plane's metric [0, 1, 1], parts[3] is e01.  
+ - and * (the geometric product) and == take a Multivector or a plain number on either side; the other products  
are words: wedge (outer, a meet in PGA), regressive (a join in PGA), inner (the symmetric inner product), contract  
(the left contraction). The PGA words are one verb with overloads: point, line, plane, join, meet, reflect, rotor,  
translator, motor, apply, coordinates, arrow, ray, span, collection. The glyphs ⋏ ⋎ ↦ ↣ ⟇ ⊔ spell meet, join,  
arrow, ray, span and collection; ∧, ∨ and → keep their meanings and, or and maps-to.  
Conventions those of bivector.net: the plane's point (x, y) is x·e20 + y·e01 + e12, its line a·x + b·y + c = 0 is  
a·e1 + b·e2 + c·e0; space's point is e123 + x·e032 + y·e013 + z·e021, its plane a·x + b·y + c·z + d = 0 is  
a·e1 + b·e2 + c·e3 + d·e0. The dual is the right complement, e_m ∧ dual(e_m) = I, which needs no metric and so works  
in the degenerate PGA metrics.  

### PHP  

PHP's words, for programs ported from PHP: `use PHP` (foreign-spellings)  

### png  

The standard module png: a PNG file's pixels, in plain wax (lib/image reads and saves pictures with it).  
png_picture(bytes) is its Picture, the pixels Colors row by row from the top left; png_bytes(picture) is a picture as  
a PNG, RGBA so a transparent pixel stays transparent. It reads every non-interlaced PNG: gray, gray with alpha, RGB,  
RGBA and palette pictures (a palette's transparency too), 1 to 16 bits a sample, a 16-bit sample kept to its high  
byte. An interlaced (Adam7) one is refused, saying so.  

### polymarket  

The standard module polymarket (wiki/world.md): prediction markets as the world's odds, read from Polymarket's public  
Gamma API (no key). `markets(5)` the five busiest by the day's volume, `price("slug")` a market's yes price (0 to 1,  
the crowd's probability), `prices("slug").take(3)` the price now, then each change of it. A market is a map:  
question, slug, outcomes, volume24hr, endDate …  

### polynomials  

The standard module polynomials: `use polynomials`, polynomials over any field. A polynomial is the list of its  
coefficients from the constant up, [c0, c1, c2] is c0 + c1·x + c2·x², each of one type T with + - * / and ==: exact,  
Real or a class of your own. The zero polynomial is []. trimmed(p) drops zero leading coefficients, evaluate(p, x) is  
p's value at x, derivative(p) its derivative, remainder(p, q) what is left of p divided by q, gcd(p, q) their monic  
greatest common divisor, resultant(p, q) the product of p's leading coefficient to the power of q's degree and of q at  
each root of p.  
A field's zero is any of its elements minus itself, so no function needs it given.  

### powershell  

PowerShell's object pipeline over lists of records (maps): `use powershell`. A cmdlet Verb-Noun is the word  
verb_noun, its parameters the arguments, and the pipe | a dot, as wax chains a list's words:  
  Get-Process | Where-Object CPU -gt 5 | Sort-Object CPU -Descending | Select-Object Name, CPU -First 3 | Format-Table  
  processes.where_object(p => p["cpu"] > 5).sort_object_descending("cpu").select_object(["name", "cpu"]).select_first(3).format_table()  
A property is named by its key; PowerShell's case-insensitive names are wax's exact keys.  

### primitive  

The standard module primitive: the words of a `@primitive` file (wiki/primitive.md) beside print, write and exit  

### process  

The standard module process: a program started by its argument vector, without a shell, natively. run(["ls", "-l"])  
waits for it and gives its exit status, what it printed and what it said on stderr; folder: names the folder it  
starts in, seconds: a cap after which it and the processes it started are stopped and run raises, merged: yes puts  
what it says on stderr into its out, in the order said, as sh's 2>&1, input: a text it reads as its standard input,  
else it reads the program's. A failing program is no error, its status says so; one killed by a signal has 128 + the  
signal, as sh gives it. start(words) runs one beside the program: exited(child) is ø till it ends, then its Ran,  
waited(child) waits for that, stop(child) kills it and the programs it started; start's captured: no shares the  
program's outputs with it. Started by posix_spawnp, its input and outputs temporary files, which run writes and reads.  
`run("ls | wc -l")` hands a command line to sh and gives its `{status out err}` as run(words) does. run(["git",  
"status"]) gives `{status out err}`: its exit status, what it printed and what it said on stderr, without their  
trailing line ends. `seconds: 5` stops it, and every program it started, after five seconds and raises. A program no  
folder of the PATH has raises. `server = start(["python3", "-m", "http.server"])` runs the program beside this one;  
`captured: no` lets it print where this program prints. exited(child) gives ø while the started program runs,  
then its `{status out err}`. waited(child, seconds: ø) waits for the started program and gives its `{status out err}`;  
`seconds:` caps the wait as run's does. stop(child) kills the started program and every program it started.  

### R  

R's words, for programs ported from R: `use R`. sapply, lapply and vapply are map; c(1, 2, 3) gathers its arguments  
into a list (wiki/argument.md), as R's c combines values into a vector  

### random  

The standard module random (wiki/random.md, wiki/standard-library.md "random"): pseudo-random numbers by splitmix64  
in plain wax, not for secrets. A Random is one generator, `rng = Random(seed: 42)`, giving the same numbers after  
the same seed; the words without a generator (random, random_below, choice, shuffle, sample, normal …) share one,  
seeded from the clock until seed(n) makes a run repeat. `random()` is a float from 0 up to 1, random(a, b) one from  
a up to b, of two whole numbers a whole number from a to b, both ends included (a die: random(1, 6)), of a range  
one of its numbers (random 1..6), of a list one of its items (random of xs), of an enum one of its cases (random Suit).  
choice(xs) picks one element of xs, shuffle(xs) is a new list in random order while xs keeps its order, sample(xs, k)  
draws k elements; seed(n) gives the same numbers after the same seed: seed(42); [random_below(100), random()].  

### reals  

The standard module reals: `use reals`, every real number a program names, kept exact as far as it goes (lib/  
exact_reals.wax holds the part where every equality is decided; Lean twin Hyper/RealClosure.lean; why == is right:  
notes/exact-reals-proof.md). A Real is a fraction of two sums of terms c·√r·π^a·ℯ^x·α^k…: c a rational of  
lib/exact.wax, r a whole radicand without square factors, a a rational power of π, x any Real, and α a root: a real  
root of a polynomial over the reals made before it, the one its polynomial has between two rational bounds, or a  
function value, sin(x), cos(x) or log(x) of a real x. exact_pi, exact_tau and exact_e are π, τ and ℯ, real(n) and  
real(x) make one of an int or an exact number. + - * / and whole powers ^ stay exact: √3 * √3 is 3, π/2 stays π/2,  
(√2 + √3)² is 5 + 2√6, 1 / (1 + π) stays 1/(1 + π). √x and root(x, k) take any root of any real: √(1 + √2) is a root  
of y² - (1 + √2), and its square is 1 + √2 again; x ^ (p/k) is root(x, k) ^ p. exp(x) and exact_e ^ x are ℯ^x for  
every real x: ℯ^√2, ℯ^π, ℯ^(ℯ^√2); any other positive real to any power is ℯ^(y·log(x)), written x^y: 2^√2, π^ℯ.  
sin, cos and tan of a whole number of π/2 are exact, of any other real a function value: sin(π^ℯ/7); log(ℯ^x) is x,  
log(2) a function value, and ℯ^log(2) is 2 again.  
== is decided, never guessed, for reals without function values: by Schanuel's theorem π and the ℯ^x of different x  
satisfy no equation, so sums of different terms differ, and a root is zero in a sum exactly where the greatest  
common divisor of the sum and the root's polynomial has the root. Function values satisfy equations their terms do  
not show, sin(1)² + cos(1)² is 1: a sum holding one is zero where it is formally zero, else where its bounds agree  
with 0 to MOST_DIGITS digits, which is not proven. < and > compare by rational bounds, refined until they tell.  
text(x) writes it as read: 2π, 3√2, √π, 3/π, 2 + 2π, ℯ², 3π/4, √(1 + √2), ℯ^√2, sin(1). float(x) is the nearest  
float, digits(x, count) its first count significant digits, exact. The number sets ℕ ℤ ℚ ℝ hold what they hold:  
√2 ∈ ℚ is no, 2/3 ∈ ℚ yes.  

### regex  

The standard module regex (wiki/library-regex.md): regular expressions in plain wax, one engine everywhere. The  
syntax is POSIX extended with the classes everybody writes: . [abc] [^a-z] * + ? {n} {n,} {n,m} | (group) (?:group)  
^ $ \d \w \s (and \D \W \S outside brackets) \b, a backslash taking any other character literally. A pattern is  
parsed into a tree, compiled into a small program and run by backtracking, the leftmost match first and the  
alternatives in their order (as Perl and JavaScript do). No look-around, no backreferences. The words are  
matches(subject, pattern), first_match(subject, pattern), find_all(subject, pattern) and  
replace_all(subject, pattern, replacement).  

### router  

The standard module router (wiki/html.md "Routes"): a program's routes, `get "/users/:id" { … }`, and the request  
each one answers. A route pattern "/users/:id" matches the path "/users/7", the parameter id being 7; "*" matches any  
path (the not-found page). A parameter may declare its type: ":id:int" matches digits only, ":price:float" a decimal  
number, ":name:text" any part. The last part may be optional (":tab?", ø when absent) or take the rest of the path  
(":path*" zero or more parts, ":path+" one or more, joined by "/"). A route's body sets the answer's status and  
headers, `status 418` and `header "X-Wax" "brewed"`; its value is the answer, a text as text, anything else as JSON.  
web serves the routes over HTTP, wagi answers one request a WAGI host hands over.  
A parameter given as ":name:text" comes as text even when it is digits; one without a declared type is a number when  
it is digits ("/users/7" gives id 7), else its text. "*" unnamed takes the rest of the path too. A parameter's regular  
expression (":id(\\d+)") matches any part here. The first route that matches the path answers.  
route_segments(path). route_matches(pattern, path).  
route_segment(pattern, path, name): the part of the path the parameter `:name` of the pattern stands for, as text; ø  
when the pattern has none.  
route_parameter(pattern, path, name): the parameter `:name` without a declared type: a number when it is digits, else  
its text.  
route_part_name(part): the name of the parameter a pattern part declares (":id:int", ":id(\\d+)", ":id?" -> "id"), ""  
for a fixed part.  
route_part_type(part): the type a parameter declares (":id:int" -> "int"), "" when it declares none (nor with a  
URLPattern mark or group).  
route_part_mark(part): how often the last part of a pattern may come (URLPattern): "?" at most once, "*" any number,  
"+" at least once, "" exactly once.  
route_number(segment, dots): whether a path part is all digits, with at most `dots` decimal points among them.  
route_fits(kind, segment): whether a path part fits the declared type of its parameter.  

### scene  

The standard module scene (wiki/3d.md): `use scene`, a 3d scene declared as the things in it,  
`scene("{car, tree, tree, house}")`, every other choice assumed: each thing's natural size in meters, its upright  
orientation, where it stands, which member of a family it is, the camera that sees them all.  
- coordinates are wgpu's (wiki/3d.md): x right, y up, z toward the viewer; meters; the ground is y = 0  
- a thing is a kind of KINDS (its size [width, height, depth] in meters, its color [r, g, b] in 0…1) or a family  
  of FAMILIES: `tree` is a palm, an apple or a pine tree, picked at random (`use random`; seed(n) repeats it)  
- things stand side by side along x, SCENE_GAP meters apart, the row centred on x = 0, each facing +z; a thing's  
  position is the centre of its footprint on the ground  
- a kind's shape is a few boxes, each given in fractions of its size; what a renderer draws is a triangle list,  
  scene_triangles, three corners [x, y, z] a triangle  
- an unknown thing is refused, never guessed  

### script  

The standard library module script (decision use-script, card unix-words): `use script` is the scripting set at  
once, the os, file and net words with the shell's Unix words, whose results are wax lists, maps and texts  

### semver  

The standard module semver (wiki/library-semver.md, semver.org 2.0.0): `use semver`. semver("1.2.3-rc.1+b5") reads a  
Version: its major, minor and patch, its prerelease ["rc", "1"] and its build ["b5"]. Versions compare by the  
precedence of section 11, the build ignored: semver_compare(a, b) is -1, 0 or 1, and `<`, sort, max and semver_sort follow it.  
satisfies(version, range) with npm's ranges: ^ ~ >= > <= < =, the wildcards x X *, comparators joined by spaces (and)  
and || (or); a prerelease satisfies only a range naming a prerelease of its own major.minor.patch.  

### shaders  

The standard module shaders (wiki/graphics.md "Pixels and shaders", wiki/dsl.md "Raw block"): `glow = shader { … }`  
makes a Shader of a braced block of WGSL, kept as written. A block that defines no `fn` of its own is the body of a  
fragment shader, `at` its pixel. `paint(glow)` renders it at the window's size and shows it, `paint(glow, width,  
height)` at that size, each call a frame. Inside the block `$name` is a hole: `$time`, `$frame`, `$size`, `$width`,  
`$height`, `$mouse`, `$mouse_down`, `$mouse_wheel`, `$key` and `$previous(at)` are always there; any other name reads  
the program's value of that name as it is at each paint, unless the map given to paint, `paint(glow, width, height,  
{speed: 2})`, or kept with the shader, `fast = glow.with({speed: 2})`, has one; a name none of them has is an error. A picture among the values is a texture the shader samples.  
Fields: `paint({ink: stroke, blur: spread}, show)` draws each field with its shader in the order written, then shows  
the last shader; a shader reads a field as `$ink(at)`, the latest drawn this frame, else last frame's.  
`hash(cell)` in any shader is a number from 0 to below 1 that stays the same for a cell, unless the block defines its own.  
`computed(kernel, arrays, workgroups)` runs a compute shader over lists of numbers and gives them back.  

### shell  

The standard module shell (wiki/script.md, part of `use script`), in plain wax: the basic Unix commands as words with  
wax results, lists and texts instead of printed output. `~` is the home folder in every path, as in every file word. ls, pwd, cat, echo,  
mkdir, cp, mv, touch, head, tail, wc, grep, sort_lines, unique_lines, find_files, file_size, which and rm run  
natively and on a page's files where its host has them.  

### shown_frames  

The standard module shown_frames: `shown_frames(f)` runs f each frame of the window for up to `milliseconds`, or once  
when none opens (--no-window, no video device), so a paint loop paints one picture headless. After each frame the  
frame event is emitted (lib/events.wax): `listen(FRAME_EVENT, …)` runs once a frame, as keys takes the presses  

### signals  

The standard module signals (wiki/signal.md): listeners on plain variables, fields and `:=` values. `on set x {…}` runs  
after each write of x, `on change x {…}` after a write that changed its value, `whenever c {…}` each time the condition c  
comes to hold after a write, `once c {…}` the first time only. `it` is the new value. `alarm = whenever c {…}` keeps  
the listener, `remove alarm` ends it.  

The compiler gives each listener the names its expression reads and calls `announced` after each write of one  
(extensions/listeners.wax). A signal, `x = signal(0)`, is a value that tells its writes itself, wherever it is kept:  
`x = 6` is its set, and a plain copy of it shares it.  

### slugs  

Slugs and case conversions (wiki/library-slugs.md): `use slugs`. ASCII folding (with a German mode), URL slugs, the  
case conversions that keep acronyms whole, word-aware truncation.  

The words of a case conversion are the runs of letters and digits, split again inside a run before an upper-case  
letter that follows a lower-case letter or a digit ("parseURL" → parse URL, "v2Beta" → v2 Beta) and before the last  
upper-case letter of an acronym that a lower-case letter follows ("HTTPServer" → HTTP Server). Digits stay with the  
letters before them: "parseURL2Text" → parse URL2 Text.  

### sorted  

The standard module sorted (wiki/library-collections.md "Sorted maps and sets"): `use sorted`. A SortedMap keeps its  
keys in order, numbers by value and texts by their characters, each with its value; a SortedSet keeps its items so.  
sorted_map([[980, "Bea"], [1200, "Ada"]]) and sorted_set([3, 1, 2]) make them. set, add and remove give a new  
collection and leave the receiver; a missing get is ø. rank(k) is the key's 1-based place, 0 when it is absent; at(i)  
the i-th smallest key; between(lo, hi) the keys from lo to hi. A key is found by halving, in log n steps.  

### sound  

The standard module sound (wiki/sound.md): `use sound`, also `use music` and `use audio`. Notes, chords and scales  
as values, the synth's settings, waves and their envelope, effects and buses, melodies and Tidal's mini-notation,  
sounds played and saved, samples, MIDI and a spectrum. Frequencies and durations are numbers (Hz, seconds) or  
quantities (440Hz, 0.5s, 250ms). Under tests and --mute nothing sounds.  
play(440Hz, 0.5s), play(C4), play([[C4 E4 G4]]) (a chord: a list inside the list; play([C4 E4 G4]) plays one note after  
another), play(note("C#4")), melody([C4 E4 G4]) (one note after another), beep, tone(frequency, seconds, "square").  
Frequencies and durations are read by si_amount as plain numbers. The samples are made here and played by the host  
word sound_samples: natively a WAV file in the temporary folder (wax-sound/sound.wav), played only when wax may reach  
the user, and in the browser WebAudio. Loaded when a program calls one of its words.  
beat_seconds(beats). bar_seconds(bars). sample_offset: the samples cross to the host as whole numbers >= 0: amplitude  
+ 32768, a stereo sound's interleaved left, right. loudest_sample.  
scale_letters: a note letter's semitone above C is its place here, from 0.  
midi_hertz(n): the frequency of MIDI note n (C4 is 60) at the tuning, equal-tempered, to a hundredth of a Hz as tables  
write it (C4 = 261.63): a note name lowers to it. midi(pitch): the MIDI note nearest a frequency: midi(C4) is 60,  
midi(440Hz) 69.  
note_names: the name of the note nearest a frequency, with sharps: note_name(Eb4) is "D#4". note_name(pitch).  
note(name): the frequency of a note name: note("A4") is 440, note("C#4") a semitone above C4, note("Eb5") one below  
E5.  
transpose(pitch, semitones): a pitch (or list of them) semitones higher, lower when negative: a note stays that note  
(transpose(C4, 12) == C5), any other frequency is multiplied (transpose(300Hz, 12) is 600). transposed(frequency,  
semitones).  
chord_intervals: the semitones of a chord's notes above its root, and of a scale's up to its octave: chord(C4,  
major7), scale(D4, dorian) (a kind word the program doesn't define is its text). scale_intervals. chord(root, kind).  
scale(root, kind). transpose_each(root, intervals).  
decibels(level): the gain factor of decibels: loudness = -6 dB is about half.  
wave(shape, p, dt = 0.0): one wave at phase p (0 to 1) of its period, from -1 to 1, a sample advancing the phase by  
dt; the jumps of square and sawtooth are band-limited, sharp without dt.  
step_smoothing(p, dt): the correction of a wave's upward jump of 2 at phase 0 within a sample of it (PolyBLEP): a  
sharp jump has harmonics above half the sample rate, which fold back as an inharmonic buzz (880 Hz beep at 22050  
samples a second).  
sample_time(i): the seconds at sample i: a float source, so the samples' math runs in f64, not in ratios.  
ramp(steps, seconds): how far a ramp of seconds has come after steps samples: 0 to 1.  
envelope(i, n): the level of sample i of n (ADSR): 0 at both ends.  
phase(f, i): the cycles a wave of frequency f has run at sample i, its vibrato included: the integral of f * (1 + c *  
sin(2 pi r t)). tremolo_gain(i): the gain of the tremolo at sample i: 1 at the start, 1 - tremolo at its lowest.  
voices_of(pitches). chord_samples(pitches, duration, shape): the samples of frequencies sounding together.  
echo_floor: below this share of the level the echoes and the room's tail are cut off. max_echoes. reverb_seconds.  
reverb_delays: the delays (seconds) and the feedback of the four parallel combs of the reverb (Schroeder).  
reverb_feedback. effects_on(). echoes_of(feedback): the number of repeats until a feedback has died below echo_floor.  
dry_at(amplitudes, i). panned(samples): the samples for the speakers: mono in the middle, else interleaved left,  
right, the far side quieter by the pan. sound(samples).  
tone(pitch, duration, shape): one wave shape: tone(440Hz, 0.5s) (a sine), tone(220Hz, 100ms, "square"). beep().  
pitches_of(x): a frequency, or a list of them sounding together (a chord).  
play ./song.mp3: a music file in the background (wav, mp3, ogg, flac, aiff, m4a); stop(sound) stops it.  
stop(one: Sound): play gives the sound's handle, a Sound shown as ♪ 2 s: h = play(C4, 2s); stop(h) stops that one  
alone, stop(sound) every sound made. stop(made: Recording).  
fade(one: Sound, gain, seconds = 0.05): a playing sound's gain ramps to gain (1 as played, 0 silent) over the seconds,  
sample by sample: h = play(C4, 4s); fade(h, 0, 2) fades it out over 2 seconds; fade(sound, 0, 2) every sound made.  
save sound writes the fade too. fade(made: Recording, gain, seconds = 0.05).  
play(signal, seconds): a signal computed while it plays: hum(t) := 0.3 * sin(2 * pi * 220 * t); play(hum, 2s);  
play([left, right], 2s) in stereo calls hum for every sample, t its time in seconds, a block ahead of the speaker;  
returns the handle when the last is queued.  
sound_queued(): play returns at once, its sound queued behind those before it: sound_queued() is how many seconds its  
voice still sounds, wait(sound) waits for them (a program's end does too). wait(made: Recording).  
sound_at(seconds): `at 2 beats play C4`, `at 1 bar { ... }`: the statement's sounds start that many seconds after the  
voice's first sound, exactly so in save sound; the voice goes on where it stood. sound_at_end().  
melody_samples(notes, seconds): one note (or chord) after another: melody([C4 E4 G4]), melody([C4 E4 G4], 250ms).  
Plain seconds: the unit check reads a quantity parameter in a loop as unsupported.  
pattern_note(word): a pattern item is [0, items] (a group) or [1, frequencies] (a sound, no frequencies: a rest).  
pattern_euclid(item, k, n): k notes over n steps as evenly as possible: step i sounds when (i * k) mod n < k.  
pattern_end(text: text, from: int, stops: text). silence(n).  
midi_send(status, data1, data2 = 0, port = ""): MIDI: midi_on C4, midi_off C4, midi_send(144, 60, 100) to the first  
output device (or the browser's Web MIDI output), midi_outputs() their names; channels count from 1, velocity 1 to  
127. midi_on(pitch, velocity = 100, channel = 1). midi_off(pitch, channel = 1). midi_outputs().  
midi_receive(): the next message [status, data1, data2] waiting at the input, ø when none (fails where there is no  
MIDI input).  
write_midi(path, notes): a Standard MIDI File of notes [start, pitch, length, velocity] (seconds, frequency or note,  
seconds, 1 to 127) at 120 beats a minute, and the notes of such a file the same way: write_midi("tune.mid", [[0, C4,  
0.5, 100]]). read_midi(path).  
spectrum_window: the samples a spectrum looks at: 512 at 22050 Hz are 23 ms, bands 43 Hz apart are still told apart.  
band_frequency(i, count): the middle frequency of band i of count. nearest_band(frequency, count): the band whose  
middle frequency is nearest in pitch.  

### splats  

The standard module splats: Gaussian splats as a capture keeps them, in the .splat file web viewers read  
(antimatter15/splat): a record of 32 bytes each splat, its position and its scale (three little-endian f32 each),  
its color and opacity (red, green, blue, alpha: a byte each) and its rotation, the unit quaternion [w, x, y, z] a  
byte each component (q · 128 + 128). splats("tree.splat") is the list of its Splats, save(splats, file) writes one  

### storage  

The standard module storage: `use storage`, values kept under names. `storage["score"] = 42` keeps a value in the  
program's database, <program>.database.sqlite beside the program (the run option program), else in memory, and  
`storage["score"]` reads it back in a later run; `database` and `local` are other names of storage. `session["k"]`  
keeps a value while the run lasts. `keys(store)` lists the names, `delete(store, name)` forgets one,  
`stored_value(name, default)` gives the kept value or keeps the default the first time, and `transaction { … }` lands  
every database write of its block or, when the block fails, none.  

### strsim  

The standard module strsim: how alike two texts are, by their characters, as Rust's strsim crate measures it.  
levenshtein("kitten", "sitting") is 3, the fewest single-character insertions, deletions and substitutions that turn  
one into the other; jaro_winkler("martha", "marhta") is about 0.961, from 0 (nothing alike) to 1 (equal), a shared beginning  
counting extra. levenshtein("form", "from", swaps: yes) is 1: two letters swapped are one edit.  

### symbolic  

Symbolic evaluation (wiki/shell.md "Symbolic mode", wiki/evaluation.md): an assignment stays its expression until its  
value is asked for, and symbolic_steps gives the evaluation step by step:  
  z = y*y; y = x+x; x = 3; then z shows  y*y  (x+x)*(x+x)  (3+3)*(3+3)  6*6  36  
- a table maps each symbolic name to its expression, as written; a step replaces every name of the table at once, its  
  expression grouped in ( ) unless atomic (a number, a name, a quoted text)  
- once no name is left, a step evaluates every innermost group at once, a call `f(…)` with its name; the last step  
  evaluates what is left; the evaluator is the caller's, a function from a text to its value  
- an assignment that names itself, `x = x+1`, takes the old expression in at once, so no name ever stands for itself;  
  one that would still (`a = b` after `b = a`) is refused  
- quoted texts are left alone: no name and no group inside quotes  

### tables  

The standard module tables (wiki/library-tables.md): texts measured as a terminal shows them, and rows written as  
aligned tables. display_width counts each code point 2 when it is East Asian Wide or Fullwidth (CJK, kana, Hangul,  
fullwidth forms) or an emoji, 0 when it is a combining mark, a zero-width or a control character, else 1; the ranges  
are a pragmatic subset of Unicode's East Asian Width and emoji data. table_text(rows) writes rows (lists, or maps  
whose keys are the headers, in the order first seen) in a style, plain, box or markdown; a column of numbers aligns  
right unless align says otherwise.  

### tasks  

The standard module tasks (wiki/task.md, wiki/async.md), in plain wax: `go { … }` makes a Task of the block,  
`await job` (or `finish job`) runs it to its end and gives its value, an error inside it raised by the await. A task  
runs when it is awaited, its value kept, so a second await gives the same value without running it again.  
`pause job` (or `stop job`, which says so) holds it (an await resumes it), `cancel job` ends it without a result:  
awaiting it raises "job was cancelled", while a task already done keeps its value. `once_finished(job, act)` runs act  
when it is done.  
A task nobody awaits runs at the program's end, unless it is paused or cancelled.  
Not yet (they need the host's threads): tasks that overlap, a task giving the others their turn at its sleep.  

### template  

The standard module template (wiki/library-template.md): Mustache templates (mustache.github.io: interpolation,  
sections, inverted sections, comments, partials and set-delimiter; no lambdas). {{x}} is HTML-escaped, {{{x}}} and  
{{& x}} are not; {{a.b}} looks a name up through the contexts, {{.}} is the current one; {{#x}}…{{/x}} hides for ø,  
no or an empty list (Mustache's falsey: an empty text still shows), repeats for a list and enters any other value;  
{{^x}}…{{/x}} shows only for those; {{! …}} is a comment, {{> name}} the partial of that name, {{=<% %>=}} changes the delimiters.  
A section, comment, partial or delimiter tag alone on its line takes the line with it (the spec's standalone rule).  

### terminal  

The standard module terminal: `use terminal`. clear_screen() wipes the terminal and puts the cursor at the top left,  
so a program redraws a frame in place (ANSI's erase-display and cursor-home sequences, then print's line end)  

### tests  

The standard module tests (wiki/keyword.md "test"), its word working without its `use`: `test 1 + 1 == 2` is a soft  
check, which every run checks, counts and goes on from. Its value is the summary so far, "✓ 2 tests passed" or  
"1 of 2 failed", so a program that ends in test lines ends with the summary.  

### text  

The text words beyond the types module's (wiki/string.md): a spelled number, quotes and escapes, and a Cursor that  
reads a text piece by piece.  
Standard functions of every program, `repeat(t, 2)` or `t.repeat(2)`, no `use` needed (`use text` only for the  
qualified `text.repeat(t, 2)`).  
- repeat(t, n), pad_left(t, width), pad_right(t, width), lines(t), capitalize(t), center(t, width), title(t),  
  truncate(t, width), remove_prefix(t, prefix), remove_suffix(t, suffix), is_palindrome(t), word_count(t),  
  kebab_case(t)  
- format(template, values): format("{} has {} items", ["cart", 3]): each {} takes the next value  
- words(t): the words between runs of spaces  
- slug(t): lower case letters and digits, the rest as single dashes: "Hello, World!" → "hello-world"  
- is_blank(t): only spaces, tabs and line breaks, or nothing  
- is_upper(t): has letters, all upper (or lower) case; is_lower(t)  
- snake_case(t): "helloWorld", "Hello World", "hello-world" → "hello_world"  
- camel_case(t): "hello_world" → "helloWorld"  
- indent(t, n): each line indented by n spaces  
- is_numeric(t): a whole or decimal number, optionally signed: "12.5", "-3"  
- between(t, opening, closing): the text between the first opening and the next closing after it, "" when either is  
  missing  
- wrap(t, width): the words in lines of at most width characters  
- class Cursor { source, at, c_comments }: a reading position in a text: peek(), advance(), rest(), at_end(),  
  looking_at(mark), skip(mark), take_while(test), skip_while(test): `Cursor("ab12").take_while(is_letter)` is "ab";  
  a cursor of C comments (JSON5's) skips // and /* */ comments with its blanks  

### time  

The standard module time (wiki/library-time-patterns-durations.md): instants, durations and date patterns, in UTC.  
An Instant is milliseconds since 1970: `"2026-10-07" as Instant`, now(). A Duration is milliseconds:  
`"1h30m" as Duration`, `"PT1H30M" as Duration`; `d as text` writes it short ("1h 30m"), format(d, long: yes) in words  
and format(d, iso: yes) in ISO 8601. format(i, Pattern("yyyy-MM-dd HH:mm")) writes an instant in a pattern and  
parse(t, Pattern(…)) reads one: a run of one letter is a field (yyyy year, yy its last two digits, MMMM month name,  
MMM its first three letters, MM month 01-12, M 1-12, dd day 01-31, d 1-31, EEEE weekday name, EEE its first three  
letters, HH hour 00-23, H 0-23, mm minute, ss second, SSS millisecond); any other character, and text in 'single  
quotes', is itself. relative_time(t, now) says "3 minutes ago", "in 2 days" or "just now".  
The calendar runs over clock() (milliseconds since 1970, UTC): day_number(ms), date_of(ms) (Howard Hinnant's  
civil_from_days: the proleptic Gregorian date of a day number), weekday(ms) (ISO weekday: Monday 1 … Sunday 7), today(),  
add_days(ms, n), days_between(from, to), two_digits(n), days_from_date(year, month, day) (Howard Hinnant's  
days_from_civil: the day number of a proleptic Gregorian date), is_leap_year(year), days_in_month(year, month).  
A text as Instant is midnight UTC for a date, an RFC 3339 date-time is read too. format(time: Instant, pattern: Pattern)  
and parse(t: text, pattern: Pattern) write and read a time in a pattern, Pattern("dd.MM.yyyy"); format(d: Duration,  
long = no, iso = no) styles a duration: format(d, long: yes) "1 hour 30 minutes", format(d, iso: yes) "PT1H30M".  

### timers  

The standard module timers (wiki/signal.md "Signals from outside"): `on every(500ms) { … }` runs its block at each  
period. A handler never runs in the middle of main: the timers run once the run's main is over, each at its beat, and  
keep the run going until one ends it with exit(code).  

### toml  

The standard module toml (wiki/library-config-formats.md): TOML text read into maps and lists, and written back.  
parse_toml(t) gives a map: [tables] and [[arrays of tables]] by their dotted names, bare, quoted and dotted keys,  
"basic" (with backslash escapes) and 'literal' strings, integers (1_000), floats, true and false, arrays (also over  
several lines) and inline tables; a date or time stays the text it is written as. A key twice is refused, naming  
its line. to_toml(m) writes a map's plain values first, then each map as a [table] and each list of maps as  
[[tables]]; a whole float keeps its .0 so that it reads back a float.  

### ui  

The standard module ui (wiki/standard-library.md "ui"): `use ui`, then `c = slider(-2 to 2)` is a UI value. Its start  
is the middle of the range; `slider(-2, 2)` is the same, and `slider(-2 to 2, -0.8)` starts at a value in the range.  
A value outside is refused. The playground shows a control and reruns the program with the new value.  

### uncertain  

The standard module uncertain (wiki/number.md "Uncertain values"): `use uncertain`. `x ± r` is a worst-case  
interval, `(5 ± 1) + (2 ± 1)` is 7.0 ± 2.0; `x ± r * σ` a Gaussian of r standard deviations, independent ones added  
in quadrature, `(5 ± σ) + (2 ± σ)` is 7.0 ± 1.4σ. Each shows only the digits its spread justifies, two significant  
digits of the ± part. < and > answer yes only when certain; possibly_less and possibly_greater when some of it is.  

### unicode_data  

Written by scripts/gen-unicode-tables.py (Unicode 17.0.0), do not edit: the tables of lib/unicode.wax, texts of  
decimal numbers it reads when it loads. ccc: runs (gap from the last run's end, length, class). decompositions:  
entries (gap from the last code point, 1 when compatibility, its code points) split by ;, a run of keys each one  
code point at one distance written "gap flag *count distance". exclusions: CompositionExclusions.txt. folding:  
CaseFolding.txt's C and F mappings as the rows types/characters.wax searches (CASE_ROW_DIGITS), then the characters  
of those to several. letters: runs (gap from the last run's end, length) of the code points of categories L*  

### unicode  

The standard module unicode (wiki/library-unicode.md): the normalization forms of UAX #15 and full case folding,  
Unicode 17.0.0 (the version of lib/unicode_data.wax). nfc(t), nfd(t), nfkc(t), nfkd(t), unicode_normalize(t, "NFC"),  
is_normalized(t, "NFKD"): full canonical or compatibility decomposition applied recursively, marks put in canonical  
order by their combining class, then canonical composition with its blocking rule, skipping the full composition  
exclusions (CompositionExclusions.txt, the singletons and the non-starter decompositions, derived from the tables).  
Hangul syllables decompose and compose by arithmetic (UAX #15, Unicode 3.12), not by tables. casefold(t) is the full  
case folding of CaseFolding.txt's statuses C and F ("Straße" to "strasse", "İ" to "i̇"); the Turkic mappings (status  
T) are not applied. is_unicode_letter(c) tells a letter of any script, letters(t) lists those  
of a text. codepoint_numbers(t) and text_of_codepoints(ns) go between texts and code point numbers.  
The tables are built when the module loads, from lib/unicode_data.wax (scripts/gen-unicode-tables.py writes it).  

### uniscript  

The standard module uniscript: `use uniscript`, linked only into the programs that use it. unicode_upper(t) and  
unicode_lower(t) are the full default case mappings, locale-independent (UnicodeData.txt and SpecialCasing.txt's  
unconditional mappings): "straße" is "STRASSE" in upper case, "İ" is "i̇" in lower case, as `upper` and  
`lower` give them.  

### units  

The standard module units (wiki/unit.md): `use units`. A unit is a value, the quantity of one of it, so `5km` is  
5 * km, and `90km/h` or `9.81m/s²` are a quotient and a power of units. A quantity keeps its amount in SI base units  
and shows in the unit it was written in: `3km + 500m == 3500m`, `print 120min` prints 120min. Quantities of different  
dimensions neither add nor compare (a DimensionError). `q in h` and `q.to(h)` are the quantity shown in  
hours, `q / 1h` the plain number of them. `quantity("5 km")` and `quantity(5, "km")` read a unit given as data, by its symbol or its long name  
(meter, meters). Temperatures count from a zero of their own (°C, °F, K): they convert and compare, and add only in  
one unit. `°` is π/180, so `sin(30°)` takes degrees.  
A quantity carries its unit as data: the amount in SI base units (exact where the text is), its dimension and the unit  
it shows in. Units written in the program stay static: checked at compile time, plain numbers at run time.  
unit_names: the units by name, their SI amount and dimension: the dimension packs the powers of length, mass and time  
as length + 256*mass + 65536*time, so multiplying quantities adds dimensions. unit_scales. unit_dimensions.  
class Quantity. same_dimension(q, o, action): o when it measures what q measures, else the loud DimensionError.  
bound_of(x, bound): the bound of an amount with tolerance by name (inside Quantity, `amount.low` would call its method  
low). quantity_text(q): "5km": the amount in its own unit; a Gaussian amount keeps its sigma apart from the unit,  
"12.00 ± 0.60σ m". unit_product(first, second): `m·m` is `m²`.  
unit_factor(u): one unit by name, a power of one (`m²`, `s^2`) or a product of them (`m·kg`, `kg*m`): [its SI amount,  
its dimension]. unit_measure(u): a unit as written, `km/h` or `m/s²`: [its SI amount, its dimension].  
quantity(amount, u): `quantity(5, "km")`: amount of the unit u. quantity(t): `quantity("5 km")`, `quantity("2.5km/h")`:  
read from text. exact_decimal(t): "-2.5" as the exact -5/2 (`as number` would read a float).  

### url  

The standard module url (wiki/library-url.md): `use url`. Percent-encoding of a text's UTF-8 bytes and query strings  
(RFC 3986): url_encode("é") is "%C3%A9", query_map("a=1&b=x+y") is {a: "1", b: "x y"}, query_text({a: "1"}) "a=1".  
parse_url(t) reads a Url, url_text writes it back, resolve_url(base, reference) resolves a relative reference  
(section 5.2, strict). A part a URL lacks is "", its port 0. IP addresses as bytes, 4 for IPv4 and 16 for IPv6  
(ip_bytes, ip_text in RFC 5952's canonical form, cidr_contains), and a pragmatic e-mail check (is_email).  

### uuid  

The standard module uuid (wiki/library-uuid.md, RFC 9562): `use uuid`. uuid() is a random version 4 UUID as  
lowercase text, 8-4-4-4-12 hex digits, made of the host's randomness: its version nibble 4, its variant bits 10.  
is_uuid(t) says whether a text is one in that form (any version, either case), uuid_parsed(t) gives its 16 bytes.  

### version  

The standard module version (wiki/use.md "versions"): `use version`. version("1.2.3") is a version as written,  
compared part by part as whole numbers, so 1.9 < 1.10.0, a missing part counting as 0, so 1.2.0 == 1.2; a leading v  
is no part, version("v1.2") is 1.2. Semantic versions with prereleases and npm ranges: the module semver.  

### wagi  

The standard module wagi (wiki/standard-library.md wagi): a program's routes (lib/router) answering one request the  
WAGI way (Spin's wagi executor, Akamai Functions): the request comes in the environment (REQUEST_METHOD, PATH_INFO,  
QUERY_STRING), the answer goes CGI-style to the standard output: its status and headers, a blank line, the body.  
A text answers as text, anything else as JSON, as `wax serve` answers. A route's `status 418` and `header "name"  
"value"` are wagi_header calls: the answer carries them. `wax build` of a WAGI program (detected, no option word)  
makes its routes answer this way.  
wagi_header(name, value). wagi_variable(name). wagi_query(query). wagi_request(). wagi_json_text(t).  
wagi_holds_pairs(value): a map (`{n: 1, k: 2}` in a route) is a list of pairs; ["a", "b"] holds none.  
wagi_json_fields(value). wagi_json(value). wagi_reply(status, content_type, body).  
wagi_answer(value): the route's value with the status and headers it set.  
wagi_failed(message): page·submitted throws "no route answers ..." for a request no route takes.  

### web  

The standard module web (wiki/html.md "Routes"): a program's routes (lib/router) served over HTTP/1.1 through C's  
sockets. serve() serves them on the port a built server is started with, `--port <n>`, else 8080; serve(0) on one the  
system chooses, printed as it serves; on every address of the machine, or the one given, `--address 127.0.0.1`. One request at a time, each connection closed after its answer; a route answers  
as router says, a text as text, anything else as JSON, with the status and headers it set; after a form's POST the  
browser is sent back to the form's page.  

### wgsl_translation  

The standard module wgsl_translation (wiki/graphics.md "Shaders written in wax"): the fragment shader a wax function f(x, y) giving  
a color [r, g, b] translates to, with the functions of the program it calls and the values it reads. On the GPU every  
number is an f32; a list of 2 to 4 numbers is a vecNf, `.+ .- .* ./ .^` its element-wise math, `p.x` and `p.xz` its  
components; a Complex is a vec2f whose + - * / ^ are the complex ones. The translator reads the code as the compiler  
lowers it, `f.kernel` (wiki/reflection.md), so every spelling a program writes reaches it as one of the forms of  
Code. A form WGSL has none of is an error naming the function and the form.  

### wgsl  

The standard module wgsl (wiki/graphics.md "Shaders written in wax"): a function `f(x, y)` of the program giving a color,  
three numbers [r, g, b] from 0 to 1 or a Color, is a fragment shader. `paint(f, width, height)` paints it, on the CPU where no graphics card can, and  
`shader_of(f)` is its WGSL.  

### wikipedia  

The standard module wikipedia (wiki/world.md): the edits of every Wikimedia wiki as they happen, from Wikimedia's  
public event stream (server-sent events, no key). `for edit in changes("enwiki").take(5) { print edit.title }`; an  
edit is a map: title, user, wiki, type (edit, new, log, categorize), bot, comment, timestamp, server_name …  

### window  

The standard module window (wiki/graphics.md "Sizes"): `window` is the window the paintings show in, `window.width`  
and `window.height` its size in points, `window.width = 800` resizes it; the size follows one its user drags  

### xml  

The standard module xml (wiki/library-xml.md): a non-validating XML 1.0 reader into Elements, path queries in the  
manner of ElementTree, the text of an element and a writer, parse_xml(to_xml(e)) giving e again.  
An Element has a name, its attributes in document order, its children (elements and text pieces, an element without  
a name being a text piece) and its own direct text. The declaration, comments, processing instructions and a  
DOCTYPE are skipped; CDATA is literal text; the entities are XML's five and &#n; / &#xh;. A text run of only blanks  
between tags is dropped. A path is steps parted by /: a name or *, // for any depth below, and predicates [n]  
(1-based among the parent's matching children), [@attr] and [@attr='v']. Malformed XML is refused with its line  
and column.  

### yaml  

The standard module yaml (wiki/library-config-formats.md): the YAML people write for configuration, read into maps  
and lists and written back. parse_yaml(t) reads one document, parse_yaml_all(t) every document between --- lines.  
Read: block maps and sequences (also `- key: value` items), one-line [flow] and {flow}, plain, 'single' and "double"  
quoted scalars, | literal and > folded blocks, # comments, and the core schema: null and ~ for ø, true and false,  
ints and floats; any other scalar is text. A key twice is refused, naming its line. to_yaml(m) writes block style,  
quoting a text only where it would read as something else.  
