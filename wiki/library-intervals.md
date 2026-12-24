# Intervals  

Extents [lo, hi) or closed [lo, hi] over numbers <!-- time Instants: not yet, wax has none -->: overlap, intersection, union, merging, free slots (subtract) and an IntervalSet with stabbing queries.  

```wax
use intervals
```

## Examples  

```wax
extents_overlap(extent(1, 3), extent(3, 5))
```
→ `no`  

```wax
merge_intervals([extent(5, 7), extent(1, 3), extent(2, 4)]).map(e => e.text())
```
→ `["[1, 4)", "[5, 7)"]`  

```wax
subtract_intervals(extent(0, 10), [extent(2, 3), extent(8, 12)]).map(e => e.text())
```
→ `["[0, 2)", "[3, 8)"]`  

```wax
interval_set([extent(0, 10), extent(5, 20)]).stabbing(7).map(e => e.text())
```
→ `["[0, 10)", "[5, 20)"]`  

```wax
total_length([extent(1, 3), extent(2, 6)])
```
→ `5`  

Source: [lib/intervals.wax](https://github.com/pannous/wax/blob/main/lib/intervals.wax). Back to the [[library reference|library-reference]].  
