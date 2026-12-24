# Unicode normalization  

The normalization forms NFC, NFD, NFKC, NFKD (UAX #15) and full case folding, Unicode 17.0.  

```wax
use unicode
```

## Examples  

Each result was printed by running `use <module>`, the lines before the last, then `print(…)` of the last line; texts print without quotes.  

```wax
nfc(text_of_codepoints([101, 769])) == "é"
```
→ `yes`  

```wax
codepoint_numbers(nfd("é"))
```
→ `[101, 769]`  

```wax
casefold("Straße") == casefold("STRASSE")
```
→ `yes`  

```wax
nfkc "ﬁ ①"
```
→ `fi 1`  

Source: [lib/unicode.wax](https://github.com/pannous/wax/blob/main/lib/unicode.wax). Back to the [[library reference|library-reference]].  
