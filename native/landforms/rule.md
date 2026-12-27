# Rule: landforms from elevation

A landform, 1 to 11, for each pixel of a zone. It depends on whether the pixel lies above or below its surroundings, near and far, and on its slope. After Weiss (2001) and Jenness (2006), as CoRE Stack has it in `computing/terrain_descriptor/terrain_utils.py` (revision d5cdc25d). That code runs in Earth Engine only. The local code clips a finished map and has no rule of its own.

## Input

| | Unit and range | Missing |
|---|---|---|
| Height of each pixel | whole centimetres, -100,000 to 1,000,000 | any other number, and every place off the map |
| Zone | 1 inside, anything else outside | |
| Width (east) and height (south) of the pixels of each row on the ground | whole millimetres, above 0 | refused |

FABDEM has heights in metres as 32-bit floating point. All of Chintamani lies within 0.006 cm of a whole centimetre, which is the precision of those numbers. So whole centimetres restore the heights and lose nothing. SRTM has whole metres. For another source, rounding moves a height by up to 0.5 cm.

## Steps

1. **Rings.** A place `x` columns and `y` rows away is on the ring from `r` to `R` when `r² < x² + y² ≤ R²`, in pixels. The small ring goes from 5 to 10 (236 places) and the large one from 62 to 67 (2,012 places). All places count the same. A place without a height, or off the map, is left out. CHOICE `clip`: with it, places outside the zone are left out as well. CoRE Stack does that.
2. **Position.** The height less the mean of the heights on the ring, in whole micrometres, a half going up. A pixel without a height, or with no height on the ring, has no position, and neither has a pixel outside the zone. The small and the large ring give one position each. Without `clip`, the rings see heights outside the zone, but only pixels of the zone have positions and count in step 3.
3. **Mean and deviation** of each position over all pixels of the zone that have it. `n` values with sum `s` and squares `q` have the variance `(n q - s²) / n²`: divided by `n`, not by `n - 1`. CHOICE of the caller: the zone. See below.
4. **Limit** `k`, in thousandths. CHOICE: a fixed number (Weiss has 1,000), or the one of CoRE Stack: 3 less the logarithm to base 10 of one and the deviation of the heights of the zone in metres, and at least 0.3. It is rounded down to a thousandth. For that, a power `10^(e/1000)` is rounded down to a millionth, and `e = 3000 - k` is the first step whose power is at least one and the deviation, or 2,700.
5. **Place on the scale.** The index is 100 times the distance from the mean in deviations, and a half. A pixel is *low* when its index is at most `-k/10`, *high* when it is at least `k/10`, and *middle* otherwise. In whole numbers, with `d = 1000 (n t - s)` and `v = n q - s²`: low when `-d ≥ (k + 5) √v`, high when `d ≥ (k - 5) √v`. Squares are compared, with the sign, so nothing is rounded. When all positions are equal, all are *middle*.
6. **Slope** from the four neighbours, inside the zone or not: the squared tangent is `((east - west) / 2 widths)² + ((south - north) / 2 heights)²`. The limits are 5, 6 and 20 degrees, and a slope equal to a limit belongs above it. The squared tangents of these angles lie between `p` and `p + 1` units of 10⁻¹², with `p` = 7,654,266,245, 11,046,900,270 and 132,474,331,431. A slope between these two numbers is *undecided*. Without all four neighbours there is no slope.
7. **Class.**

| Small ring | Large ring | Class |
|---|---|---|
| low | low, middle, high | 1, 2, 3 |
| middle | low | 4 |
| middle | middle | below 5°: 5; below 20°: 6; from 20°: 8 |
| middle | high | below 6°: 7; from 6°: 8 |
| high | low, middle, high | 9, 10, 11 |

CoRE Stack writes twelve rules, each over the ones before. Exactly one holds for each pixel, so the order does not matter.

Codes that are no landform: 13, the slope decides and is undecided; 14, a pixel of the zone lacks a height, any height on one of the rings, or a slope that decides; 15, outside the zone. CoRE Stack leaves 0 where a position is missing.

## Examples

- A hill of 1 m on level ground, with a ring of its four neighbours: 1,000,000 micrometres. Each neighbour has the ring 100, 0, 0, 0 cm and the position -250,000.
- Heights 0 and 18 m: deviation 9 m, the logarithm of 10 is 1, limit 2,000. Heights 0 and 10 km: limit 300.
- Pixels of 30 m, neighbours 6 m apart in height to the east and west: tangent 0.1, squared 0.01. That is above 5° (0.00765) and below 6° (0.01105), so 6 in the middle of both scales, and 7 on a high place.

## The zone decides classes

The same pixel is low in one zone and middle in another. CoRE Stack's `terrain_raster.py:70` maps the function over the watersheds, so each one has its own rings, mean, deviation and limit. Each clip keeps every pixel that the outline touches, so a pixel on a divide has a class in each of its watersheds. `mosaic()` (`terrain_raster.py:72`) keeps the last of them. A map made with the tehsil as one zone is another map: with SRTM, 11.5% of the pixels of Chintamani differ. With the tehsil as the zone, rings that see beyond it change 2.0%.

A small watershed can have pixels without any place on its large ring. Chintamani has 111, in two watersheds.

CHOICE for the team: is a landform meant to be relative to its watershed? Then the same hill has two classes on the two sides of a divide. The alternatives are the tehsil, or rings that see beyond the zone.

## Differences from the published method

- Weiss uses fixed limits of one deviation, and slope limits of 5° only. The limit that depends on relief, the limits of 6° and 20° and the split into 11 classes are CoRE Stack's or its source's. *(From memory of both papers, not checked here.)*
- Jenness rounds the index to a whole number by adding a half and cutting off. CoRE Stack adds the half and does not cut. For whole limits the result is the same. For others the half moves both limits by 0.005 deviations to the low side. The rule keeps the half.

## Earth Engine

Read from the code and from the documentation as I know it, then compared with published numbers. *Settled*: by data that we have.

| Question | Answer | Basis |
|---|---|---|
| Weights | `Kernel.circle(R, …, 1)` and `circle(r, …, -1)` are added, so 1 on the ring and 0 inside | code |
| Normalised? | The sum is scaled to add up to 1. A weighted mean does not change | code, documentation |
| Is distance `R` inside? | Yes, on both circles | documentation |
| Missing pixels | left out of the mean; a ring without any gives none | settled by the 111 gaps |
| Zone | each watershed alone, with all pixels that its outline touches | settled: exactly the 111 published gaps, and 166 with pixels by their centre |
| A pixel in several watersheds | the class of the last one | code: `mosaic()`. We take the order of `india/watersheds.json` for that of the asset: 99.37% agree, against 99.19% otherwise |
| Do these pixels count whole? | taken as whole | open |
| Grid of the rings | taken to be that of the exported map, 0.0002695 degrees | open |
| Slope, neighbours | four | settled with Earth Engine's slope of SRTM |
| Slope, distances | on a sphere with a radius of 6,371,010 m, and by the cosine of the latitude | settled, same slopes |
| Slope, grid | the default one of the input: 30 m in EPSG:3857 counted from its origin, with distances on the ground | settled by the published map |
| Grid of mean and deviation | `reduceRegion` without a scale takes the grid of its input, 30 m of EPSG:3857 | code (`terrain_utils.py:9`), documentation; 99.52% agree, against 99.37% on the grid of the exported map |
| `bestEffort` | takes coarser pixels above 10 million. The largest watershed here has 61,455 | no effect here |
| Variance by `n` or `n - 1` | `n` | documentation; no visible effect |
| Division by a deviation of 0 | 0, so all are middle | documentation, open |
