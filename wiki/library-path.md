# Paths  

File paths as text, POSIX style: join, parts, normalizing, relative paths and glob matching (*, ?, **, [abc]); nothing touches the disk.  

```wax
use path
```

## Examples  

```wax
path_join "docs" "intro.md"
```
→ `docs/intro.md`  

```wax
dirname "/usr/local/bin/wax"
```
→ `/usr/local/bin`  

```wax
stem "archive.tar.gz"
```
→ `archive.tar`  

```wax
extension "archive.tar.gz"
```
→ `.gz`  

```wax
normalize_path "a/./b/../c"
```
→ `a/c`  

```wax
relative_path "/a/b/c" "/a/d"
```
→ `../../d`  

```wax
glob_match "src/**/*.wax" "src/lib/math.wax"
```
→ `yes`  

Source: [lib/path.wax](https://github.com/pannous/wax/blob/main/lib/path.wax). Back to the [[library reference|library-reference]].  
