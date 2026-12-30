`wax fast app.wax` builds with whole numbers wrapping at 64 bits and no run-time checks, unless a type says otherwise ([[cli]]).  

# Decimals that are floats  
`use fast` makes the decimals and roots of a file floats: `x = 0.5` is a float and takes what `sin` gives.  
The graphics and sound modules do the same for the files that use them: audio, color, draw, forest, gpu_passes, image,  
meshlets, music, pga, pga_draw, scene, shaders, sound, splats and wgsl.  

```wax
// game.wax
use draw
use "prices.wax"
class Ball { x = 0.5 }
ball = Ball()
ball.x = sin(1.0)      // fine: decimals are floats here, draw makes them so
print total()          // 0.3

// prices.wax has no such use, so its decimals stay exact
total() := 0.1 + 0.2
```

It holds file by file: a second file of a game that wants floats writes its own `use fast` or `use draw`.  
Without it, a list of decimals given to a function that takes floats still works, but compiles more slowly:  
write `use fast` or the type, `rows: list<list<float>> = [[0.1, 0.2]]`.  
In a `wax fast` build every decimal is a float.  
