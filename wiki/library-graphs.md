# Graphs  

Directed or undirected, optionally weighted graphs over int or text nodes, with BFS/DFS, Dijkstra and A*, topological sort, components, minimum spanning trees and disjoint sets (union-find); iterative, so long chains work.  

```wax
use graphs
```

## Examples  

Each result was printed by running `use <module>`, the lines before the last, then `print(…)` of the last line; texts print without quotes.  

```wax
dijkstra_path(graph_of([["home", "a", 4], ["home", "b", 1], ["b", "a", 2], ["a", "work", 1], ["b", "work", 5]], yes), "home", "work")
```
→ `["home", "b", "a", "work"]`  

The cheapest path, ø when there is none; `path_cost(g, path)` gives its cost, 4. A one-character text is a character and prints in double quotes like any text ([[char]]).  

```wax
topological_sort(graph_of([["fetch", "build"], ["build", "test"], ["build", "docs"], ["test", "release"]], yes))
```
→ `["fetch", "build", "test", "docs", "release"]`  

```wax
connected_components(graph_of([[1, 2], [2, 3], [4, 5]], no))
```
→ `[[1, 2, 3], [4, 5]]`  

```wax
bfs(graph_of([["a", "b"], ["a", "c"], ["b", "d"]], no), "a")
```
→ `["a", "b", "c", "d"]`  

`disjoint_set(n)` holds the elements 1 to n, each its own set at first; `unite(a, b)` joins two sets and says whether  
they were apart, `connected`, `size_of` and `components` read them.  

```wax
people = disjoint_set 5
for pair in [[1, 2], [2, 3], [4, 5]] { people.unite(pair[0], pair[1]) }
[people.components(), people.size_of(1)]
```
→ `[2, 3]`  

Source: [lib/graphs.wax](https://github.com/pannous/wax/blob/main/lib/graphs.wax). Back to the [[library reference|library-reference]].  
