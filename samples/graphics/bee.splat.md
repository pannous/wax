# bee.splat  

A Gaussian-splatting capture of a Japanese honeybee (Apis cerana japonica), read by gaussian_splats.wax: 49754  
splats in the .splat layout lib/splats.wax reads (32 bytes each, 1592128 bytes).  

## Source  

Japanese Bee by YUMA株式会社 (SuperSplat user yyouzhen).  

- Scene: https://superspl.at/scene/ae58ed2c  
- Author: YUMA株式会社 — https://superspl.at/user/yyouzhen  
- Licence: Creative Commons Attribution 4.0 International (CC BY 4.0)  
  https://creativecommons.org/licenses/by/4.0/  

Read on that scene page: the page shows "CC BY 4.0" with the title Attribution, its HTML has  
`<link rel="license" href="https://creativecommons.org/licenses/by/4.0/">`, and the published scene record has  
`"license": "by"`. The page names the author YUMA株式会社. The capture is a focus-stacked photogrammetry scan  
(Sony macro, Agisoft Metashape, Lichtfeld Studio), published as SOG (splat-transform v2.5.2): 978285 splats,  
11482650 bytes, spherical harmonics of degree 3.  

Attribution: "Japanese Bee" by YUMA株式会社, https://superspl.at/scene/ae58ed2c, CC BY 4.0.  

## Changes  

Decoded from that SOG (PlayCanvas SOG v2: positions, scales, quaternions, DC color and opacity) into the .splat  
layout. The higher-order spherical harmonics are not kept: .splat stores one color. Splats with opacity below  
0.05 were dropped (928043 remained). Those were binned in a grid of cubes, and the splats of each cube merged into one:  
its middle, color and covariance are theirs, weighted by opacity × area (the product of the two longer axes), and its  
opacity is their summed weight over its own area, at most 1. The cube's size was chosen so that about 50000 remain; merged  
splats with opacity below 0.05 were dropped.  

## Full model  

The published scene is all 978285 splats. `scripts/bee-full.sh` downloads that SOG (the file the scene player  
loads, `https://d28zzqy0iyovbz.cloudfront.net/ae58ed2c/v1/meta.json`) and writes `data/splat-speed/bee-full.splat`,  
every Gaussian, in the SOG's order, no opacity cut and no binning. The file is gitignored (31305120 bytes).  
`gaussian_splats.wax --full` reads it, or pass the path. Same licence and attribution as above.  
