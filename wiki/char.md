# char  

character is a [[protocol]], an abstract thing which can have different default implementations:  

character is a grapheme, a codepoint or a 32-bit number,  

In Wax a `char` is a text of one unicode character; its number is its `codepoint`, a 32-bit number: `ord('a')` is 97.  
This is different to c, where char is an ascii [[byte]].  

See [[string]] for character sequences  

# a character as text  
As in Python, a character is just a text of length one. Length does not mean byte length though, but codepoint count.  
Use `byte_size` for the byte count: `byte_size("aβc")` is 4.  

# the characters of a text  

`"abc".chars` is the list of its characters, `["a", "b", "c"]`; its type is `list of char`.  
A one-character text is a character (`'a' == "a"`). Texts print in double quotes whatever their length: `["a" "bc"]` → `["a", "bc"]`.  

# counting characters  

because there are many different aspects in the size of characters sequences, Wax has different  
ways of counting and [[iteration]] :  
count bytes of "abc" == 3  
count chars of "aβc" == 3  
count graphemes of "⚠️βć" == 3  

# graphemes  

We intentionally boycott control codes that influence the color/appearence of characters, like  
🫲 ≈ 🫲🏻  
⚠️ ≈ ⚠ + ef b8 8f  

These can appear in Wax [[string]]s. `#` counts and indexes codepoints, so a character made of several codepoints  
counts as several; `t.graphemes` lists the [[grapheme]]s, the characters as a reader sees them.  

# direct access  

Internally [[byte]] chars are known and used for optimization:  

Bracket indexing is as a general rule close to metal:  

"abc"[1]='B' manipultates the byte sequence blindly, whereas  
"abc"#2='β' sets the [[character]] unicode safely.  

`s[1] = "β"` works too, with the hint "prefer s#2 over s[1]".  

Likewise  
"aβc"#2 == 'β' is safe but  
"aβc"[3] can yield unexpected results.  

Remember: in Wax, [[char]] is a unicode character ( [[codepoint]] ), different from an 8-bit [[byte]].  
<!-- internals: texts are stored as utf-8; the representation shows only through bare-metal byte indexing.  
history: C's char was an ascii byte with an ill-defined 0x80-0xFF latin range -->  
