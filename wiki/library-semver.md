# Semantic versions  

Versions as [semver.org](https://semver.org) 2.0.0 writes them, compared by precedence, and npm's version ranges.  

```wax
use semver
```

`semver(t)` reads a Version: its major, minor and patch numbers, its prerelease and its build identifiers; a leading  
`v` is allowed. Versions compare by precedence: a prerelease comes before its release, numeric identifiers count by  
value and come before words, and the build is ignored. `semver_compare(a, b)` is -1, 0 or 1, and `semver_sort` sorts  
texts by it. `satisfies(version, range)` takes npm's ranges: `^` (no change of the first number that isn't 0), `~`  
(patch changes), `>=`, `>`, `<=`, `<`, `=`, the wildcards `x`, `X` and `*`, comparators joined by spaces (all hold)  
and by `||` (one set holds). A prerelease version satisfies only a range that names a prerelease of its own  
major.minor.patch.  

## Examples  

```wax
semver("v1.2.3-rc.1+b5").prerelease
```
→ `["rc", "1"]`  

```wax
semver_sort ["1.0.0", "1.0.0-alpha.1", "1.0.0-alpha", "0.9.9", "1.0.0-beta"]
```
→ `["0.9.9", "1.0.0-alpha", "1.0.0-alpha.1", "1.0.0-beta", "1.0.0"]`  

```wax
[satisfies("1.4.0", "^1.2.3"), satisfies("2.0.0", "^1.2.3"), satisfies("0.3.0", "^0.2.3")]
```
→ `[yes, no, no]`  

```wax
satisfies "2.5.0" "1.2.7 || >=2.0.0 <3.0.0"
```
→ `yes`  

```wax
satisfies "1.2.4-beta.2" ">=1.2.3-beta.1"
```
→ `no`: the prerelease is of another version than the range names.  

Source: [lib/semver.wax](https://github.com/pannous/wax/blob/main/lib/semver.wax). Back to the [[library reference|library-reference]].  
