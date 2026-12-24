# Library reference  

Guides to library modules, each with its `use` line and example calls; every result shown was printed by running the call (`use <module>` then `print(call)`). The full word list of every module is [[standard library|standard-library]].  

- [[UUIDs|library-uuid]]: `use uuid`  
- [[Matrices: solve, inverse, determinant|library-matrix]]: `use matrix`  
- [[Primes|library-primes]]: `use math`  
- [[Date patterns and durations|library-time-patterns-durations]]: `use time`  
- [[Map helpers|library-map-helpers]]: `use map`  
- [[Paths|library-path]]: `use path`  
- [[Numerics|library-numeric]]: `use numeric`  
- [[Diffs and patches|library-diff]]: `use diff`  
- [[Complex numbers|library-complex]]: `use complex`  
- [[Slugs and case conversions|library-slugs]]: `use slugs`  
- [[Intervals|library-intervals]]: `use intervals`  
- [[CSV|library-csv]]: `use csv`  
- [[JSON tools|library-json-tools]]: `use json_tools`  
- [[Tables|library-tables]]: `use tables`  
- [[Unicode normalization|library-unicode]]: `use unicode`  
- [[Money|library-money]]: `use money`  
- [[Graphs|library-graphs]]: `use graphs`  
- [[Geometry|library-geometry]]: `use geometry`  
- [[Fractions|library-fractions]]: `use fractions`  
- [[Collections|library-collections]]: `use collections`  
- [[Semantic versions|library-semver]]: `use semver`  
- [[URLs and addresses|library-url]]: `use url`  
- [[Compress|library-compress]]: `use compress` (deflate/inflate, gzip/gunzip, compress/decompress for zlib)  
- [[Functions over functions|library-functions]]: `use functions`  
- [[YAML, TOML and INI|library-config-formats]]: `use yaml`, `use toml`, `use ini`  
- [[Markdown|library-markdown]]: `use markdown`  
- [[Templates (Mustache)|library-template]]: `use template`  
- [[XML|library-xml]]: `use xml`  
- [[Regular expressions and capture groups|library-regex]]: `use regex`  
- [[Command line options and commands|library-cli]]: `use cli`  
- [[The collector|library-collector]]: `use collector`  
- [[Dogfood apps|library-dogfood-apps]]: recipe_scaler, meeting_planner, name_matcher, comment_board (fractions, intervals, unicode, html)  
- Encodings: `use encoding` has base64, hex, base32, base58, ascii85 and z85: `base64_encode("foo")` is "Zm9v".  

Samples combining them, in [samples/modules](https://github.com/pannous/warp/tree/main/samples/modules): csv_report.wax (csv, tables), free_slots.wax (intervals, time), config_patch.wax (map, diff), slug_paths.wax (slugs, path). Whole programs in [test/apps](https://github.com/pannous/wax/tree/main/test/apps), checked against [test/apps/expected](https://github.com/pannous/wax/tree/main/test/apps/expected): recipe_scaler.wax (fractions, tables), meeting_planner.wax (intervals), name_matcher.wax (unicode, tables), comment_board.wax (html); see [[dogfood apps|library-dogfood-apps]].  

## Temporary files  

`temp_folder()` and `delete_file(path)` are in the file module (`use file`):  

```wax
[exists(temp_folder()), temp_folder().ends_with("/")]
```
→ `[yes, no]`  

```wax
p = temp_folder() + "/warp_wiki_example.txt"
write p "x"
[exists(p), delete_file(p), exists(p), delete_file(p)]
```
→ `[yes, yes, no, no]`  


`temp_folder()` is `$TMPDIR` without its trailing `/`, else `/tmp`. `delete_file` gives yes when the file was there  
and is removed.  
