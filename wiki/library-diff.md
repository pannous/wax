# Diffs and patches  

Diffs of lists and texts by longest common subsequence, git-style unified diffs, applying them back (refusing a mismatched patch, naming the hunk), and a similarity ratio like difflib's.  

```wax
use diff
```

## Examples  

```wax
diff [1, 2, 3] [1, 3, 4]
```
→ `[Keep(1), Delete(2), Keep(3), Insert(4)]`: each edit a case of `enum Edit { Keep(item), Delete(item), Insert(item) }`  

```wax
unified_diff "a\nb\nc" "a\nx\nc"
```
→  
```
--- a
+++ b
@@ -1,3 +1,3 @@
 a
-b
+x
 c
```

```wax
patched("a\nb\nc", unified_diff("a\nb\nc", "a\nx\nc"))
```
→  
```
a
x
c
```

```wax
similarity "kitten" "sitting"
```
→ `0.6153846153846154`  

Source: [lib/diff.wax](https://github.com/pannous/wax/blob/main/lib/diff.wax). Back to the [[library reference|library-reference]].  
