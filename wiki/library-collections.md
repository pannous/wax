# Collections  

Classes over a list: Stack, Queue, Deque, Set, Counter, PriorityQueue, LRUCache and Ring (a push into a full ring drops its oldest item and gives it), with Python's and Java's method names as aliases (append, offer, poll, appendleft, popleft, put).  

```wax
use collections
```

## Examples  

Each result was printed by running `use <module>`, the lines before the last, then `print(…)` of the last line; texts print without quotes.  

```wax
s = Stack()
s.push(1)
s.push(2)
[s.pop(), s.size()]
```
→ `[2, 1]`  

```wax
q = Queue([1, 2, 3])
q.enqueue(4)
[q.dequeue(), q.size()]
```
→ `[1, 3]`  

```wax
c = Counter(["a", "b", "a", "c", "a"])
[c.get("a"), c.most_common()]
```
→ `[3, "a"]`  

```wax
pq = PriorityQueue([5, 1, 3])
[pq.pop(), pq.pop()]
```
→ `[1, 3]`  

```wax
Set([1, 2, 3]).intersection(Set([2, 3, 4])).items
```
→ `[2, 3]`  

```wax
r = Ring(3)
for x in [10, 20, 30] { r.push(x) }
[r.push(40), r.to_list()]
```
→ `[10, [20, 30, 40]]`  

## Sorted maps and sets  

`use sorted`: a SortedMap keeps its keys in order, numbers by value and texts by their characters, each with its  
value; a SortedSet keeps its items so. `sorted_map(entries)` and `sorted_set(items)` make them. `set`, `add` and  
`remove` give a new collection and leave the receiver; a missing `get` is ø. `rank(k)` is a key's place from 1, 0 when  
it is absent; `at(i)` is the i-th smallest key; `between(low, high)` the keys from low to high.  

```wax
use sorted
board = sorted_map [[980, "Bea"], [1200, "Ada"], [1500, "Cal"], [90, "Fay"]]
[board.at(4), board.get(1500), board.rank(980), board.between(900, 1300)]
```
→ `[1500, "Cal", 2, [980, 1200]]`  

Source: [lib/collections.wax](https://github.com/pannous/wax/blob/main/lib/collections.wax), [lib/sorted.wax](https://github.com/pannous/wax/blob/main/lib/sorted.wax). Back to the [[library reference|library-reference]].  
