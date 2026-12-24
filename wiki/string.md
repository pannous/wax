The exposed string type is near identical to the internal string type:  
Both are a lightweight classes pointing to utf8 arrays, together with some meta information such as length.  

### Slices  

`line[7 .. 11]` is the text of `line`'s characters from 7 up to 11, a view of `line` that shares its bytes: a slice,  
a part split from a text and a trimmed text cost no copy, however long the text. A slice is a text like any other: it  
compares, joins, prints and keys a map as a copy would, and the text it is cut from stays unchanged.  

### different aspects of Unicode  

Strings can be queried for their length in bytes, chars, graphemes and codepoints:  
```
text="你好👋"
print size of text in bytes
print length of text in chars
print count codepoints in text
```

`size`, `length`, `count` and `#` are identical and count code points (`size "👍🏽"` → 2, a thumb and its skin tone);  
bytes are named: `text.bytes`, `byte_size(text)` <!-- decision P40; `byte count of text` was dropped, rust-cleanup-drops -->.  

A [[char]] is a text of one code point; `t.graphemes` lists the graphemes, the characters as a reader sees them, a letter with its marks:  
```wax
s = "שָלוֹם"
count s            // 6 code points: each letter's vowel point is one more
count s.graphemes  // 4 graphemes
```

### iteration  

One can similarly iterate over a strings bytes chars graphemes and codepoint as such:  

`for x in text: ...` an untyped x is each character (code point), otherwise name the unit:  

```wax
n = 0
for each byte in "你好" { n += 1 }
n    // 6, three UTF-8 bytes per character
```

`for each byte in t` walks `t.bytes`, and so for any such word: `for each line in t` walks `t.lines`. A word `t` has no list of  
is just the loop's name.  

```text
text="你好👋"
for each byte in text: print byte
for each char in text: print char
for each grapheme in text: print grapheme
for each codepoint in text: print codepoint
```
Note that for extremely long texts, getting the different representations can become computationally expensive, but it is done only once internally.  

Other built in iterator types:  
```
for each word in text: print word
for each line in text: print line
```

custom iterators could be implemented such as:  

```
for paragraph in text: print it 
for Page in text: print it
for letter in text: print it
for syllable in word: print it
for letter in text: print it
for icon in text: print it
```

with the following [[dispatch]]  
`paragraphs of text:= split text by "<p>"  // heuristics;)`  

that's it because `for` loops over any list  
(here returned by [[plural]] aware [[property]] [[selection]] 'in')  

# Full Unicode support  
The text words know all of Unicode: `upper "straße"` is "STRASSE". The Unicode tables (about 1 MB) are linked into a  
program only when it uses a word that needs them.  

## templates interpolation  
template string are those which contain dynamic content which can be evaluated ad hoc or later.  
Double-quoted text interpolates holes with braces or parentheses :  
```text
"Hello \(friend)"                  // canonical (Swift) form
"It took ${time - start} milliseconds"  // accepted, the normalizer hints "\(time - start)"
"costs $5, not $friend"             // a bare $ is text: "only the one with the curly braces must interpolate the other is text like dollar money"
```
A hole names a value: an unknown name in it is an error, never its own spelling.  
In `sql "…"` and `sh "…"` templates `$name` and `${expr}` are parameters, never pasted text (Footguns: injection).  
Whether a string is a template is checked at construction together with the length at no additional costs.  
Since unicode offers multiple quotation brackets some of them can be used for special templating behavior.  

To avoid accidental interpolation use single quotes '$100' or special quotes “no $interpolation”  

## Reading a text step by step: Cursor  

A `Cursor` is a reading position in a text, for scanners and parsers. `take_while` reads while a test holds,  
`peek` shows the next character without reading it, `advance` reads one:  

```wax
c = Cursor("ab12 cd")
c.take_while(is_letter)   // ab
c.take_while(is_digit)    // 12
c.skip(" ")               // yes
c.looking_at("cd")        // yes
c.advance()               // c
c.rest()                  // d
```

`skip_while(is_space)` reads blanks and gives how many, `at_end()` tells whether all is read, and `at` is the index of  
the next character.  

## Joining, repeating and showing texts  

`text + anything` and `number + text` join the other value's text form: `"a" + 3` is "a3", `1 + "x"` is "1x". `"3" + 3` is "33" with a warning that "3"  
spells a number (an error under `use strict`); a function is no text and joining one is an error. A text times a  
number repeats it, `"ab" * 2` is "abab"; text times text is a type error, and `3 times "ab"` is the explicit repeat.  

`upper` and `lower` know all of Unicode (`upper "straße"` is STRASSE), `reverse` reverses a text as it does a list,  
and `names.upper` is `upper names`. `letters of "a1 b!"` is ["a", "b"]: the Unicode letters; `characters` is another  
name for `chars`. A single emoji is one character, however many code points it takes.  

A text inside a container prints double-quoted (`print ["ab"]` shows ["ab"]), a text printed alone prints bare  
(`print "a"` writes a). After a print, `result` is the printed value.  

`«…»` quotes its content as unevaluated wax data: `«x + 1»` is the expression itself. Quoted code's `.json` is the  
operator-as-key form, `(data a * (b + 1)).json` gives `{"*":["a",{"+":["b",1]}]}`; what JSON cannot say (a function,  
∞, NaN) is an error, never `{}`.  
