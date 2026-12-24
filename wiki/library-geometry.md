# Geometry  

Points and vectors as number lists, polygons as lists of [x, y], geographic [lat, lon]: vector math (vec_...), polygon area and centroid, point in polygon, segment intersection, convex hull, haversine distance and bearing.  

```wax
use geometry
```

## Examples  

Each result was printed by running `use <module>`, the lines before the last, then `print(…)` of the last line; texts print without quotes.  

```wax
polygon_area [[0, 0], [4, 0], [4, 3], [0, 3]]
```
→ `12`  

```wax
point_in_polygon [2, 1] [[0, 0], [4, 0], [4, 3], [0, 3]]
```
→ `yes`  

```wax
convex_hull [[0, 0], [2, 1], [4, 0], [2, 3], [1, 1]]
```
→ `[[0, 0], [4, 0], [2, 3]]`  

```wax
round_to(haversine_km([52.52, 13.405], [48.137, 11.575]), 1)
```
→ `504.3`  

```wax
segment_intersection [0, 0] [4, 4] [0, 4] [4, 0]
```
→ `[2, 2]`  

```wax
perimeter(rectangle([0, 0], 4, 3))
```
→ `14`  

```wax
regular_polygon([0, 0], 1, 6).count
```
→ `6`  

Source: [lib/geometry.wax](https://github.com/pannous/wax/blob/main/lib/geometry.wax). Back to the [[library reference|library-reference]].  
