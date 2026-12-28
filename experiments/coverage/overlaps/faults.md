# Overlaps: what looks wrong in CoRE Stack

At `d5cdc25d`. "Known" was looked up in `reference/findings/findings.csv` and in the issues of our fork. The issues upstream were not searched. The runs use the project's own functions, taken from the checkout: [faults.py](runs/faults.py). Nothing was posted.

## Not known before

### 1. Repairing a shape that crosses itself drops a part of it

`computing/local_compute_helper.py:111` repairs with `buffer(0)`, and nothing says that area is lost.

```
figure of eight, equal halves   area kept 0.500   make_valid 1.000
a square with a loop            area kept 0.959   make_valid 1.000
```

A watershed under such a polygon of basalt, which covers half of it, gets 25% basalt. Most local layers read their shapes through this function. Tried to refute: the other direction of the ring gives the same loss. In Chintamani no watershed and no village shape crosses itself, and the one water body that does (5829484) loses 3 · 10^-12 of its area. So we know of no figure that is wrong today, only that a broken shape passes without a message. The aquifer and zone files are not here. [#773](https://github.com/fplaunchpad/core-stack-backend/issues/773) is about code that does not repair.

### 2. The stored area of a watershed is from a sphere, and full cover is 99.6%

`computing/misc/soge_vector_local_compute.py:67-70` divides an area in EPSG:6933 by the stored `area_in_ha`. In Chintamani one block over all 114 watersheds gives

```
pct_area_soge from 99.623 to 99.628
```

The stored area is 0.38% above that on the ellipsoid in all 114. A sphere with a radius of 6,371,007 m, the one with the area of the earth, gives it to a few metres of radius. By the formula it is 0.42% too large at 8° north, 0.14% at 28.6°, and right near 35°. The same area is the base of the hectares of overlap with villages (`stats_generator/utils.py:2304`). Where it was worked out is not in the checkout.

If the stored area does not belong to the shape, the share can pass 100: 134% for a made-up watershed with 50 ha stored and 96 ha drawn. Known and different: [#155](https://github.com/fplaunchpad/core-stack-backend/issues/155), pixels on a sphere with the radius of the equator. Small, and the class is not affected.

### 3. Adding a year to the farms leaves the older years on a smaller cropped area ([#1003](https://github.com/fplaunchpad/core-stack-backend/issues/1003))

`computing/farm_boundaries/lulc_intersection.py:119-187` divides by the area cropped in any year up to the one asked, and `compute_year_LULC_values` (`:196`) writes only the rows of that year. It is called for one year at a time by `update_existing_parquet` (`farm_boundary.py:200`). A farm of three pixels, of which one, two, three and one are cropped in 2017 to 2020:

```
year by year (lulc_intersection)    1.0      1.0      1.0   0.3333
all at once (et_intersection)       0.3333   0.6667   1.0   0.3333
```

Both write the column `crop_intensity`. The first says that the farm was fully used from 2017 to 2019. It is the fault of [#21](https://github.com/fplaunchpad/core-stack-backend/issues/21) in another place; that issue is about the Earth Engine layer of watersheds. Tried to refute: the function reads all years from 2017, but none after the one asked, and the older rows are not touched. We ran the calculation; the writing of the file was read. The update of ET for one year has the same limit (`et_intersection.py:1521`), and there the intensity also corrects the ET.

### 4. A zone that has several polygons can lose to a smaller one

`local_compute_helper.py:1540-1548` and `et_intersection.py:360-369` compare single polygons and not zones. Zone 4 on 30% and 30% of the area, zone 13 on 40%:

```
resolve_aez_code   13
_get_aez_zones     [13, 4, 4]
zone 4 with 0.18% in 20 pieces of 0.009%: [13]
```

The first decides which typical land use the plains and slopes are compared with. Whether the zone file has codes with several polygons is not known here. It is like [#400](https://github.com/fplaunchpad/core-stack-backend/issues/400) for aquifers, and other code than [#145](https://github.com/fplaunchpad/core-stack-backend/issues/145).

### 5. A rock that is not in the list disappears from the shares

`aquifer_vector_local.py:153-156` looks up 15 fixed names. With 70% `Unclassified` and 30% `Basalt` the layer has 30% basalt and nothing else, and all shares are 0 for `basalt` in small letters. Unknown yields stop the run (`:197-206`), unknown rocks do not. On Earth Engine they are counted under `None`, by our reading. A blank name on 70% next to 30% alluvium gives the class `Hard-Rock` (`:166-170`). Whether the source has such names is not known.

### 6. Aquifer polygons that overlap can pass the test for the known share

`aquifer_vector_local.py:360-373`. The same 40% of a watershed twice gives a known share of 0.80, so the test of 0.5 is passed and well depth is given, though 60% is not known. The comment there expects sums only "a little past 1". In the layer, 60% twice gives `Basalt` 120%. Whether the source has overlaps is not known. Village shapes do: two of Chintamani are the same.

### 7. Smaller points

- **A farm in a pixel without data takes the value next door.** `et_intersection.py:473-515` has no lower limit for the part with data. Of 1,444 farms that fill one empty pixel, with corners of 8 decimals, 1,419 get the value of a neighbour, of which they hold less than 1 mm. The intensity code drops such slivers (`:692`).
- **Ties.** Equal halves are decided by the last digit: with 50% alluvium and 50% basalt the class is `Hard-Rock` in either order of the file. With two equal largest values among 17 rows, `sort_values` did not take the first in 89 of 200 cases; among 10 rows always. So a tie is not decided by any rule.
- **A blank text in `Lithology_` or `Recommende` stops the aquifer layer**: `could not convert string to float: ''` (`aquifer_vector_local.py:100-103`). Only made-up input.

## Known, and seen here

| Fault | Known as |
|---|---|
| Yield of the whole watershed used for well depth on Earth Engine | [#272](https://github.com/fplaunchpad/core-stack-backend/issues/272) |
| Rock without a yield is left out, and unmapped land is not reported locally | [#383](https://github.com/fplaunchpad/core-stack-backend/issues/383) |
| Class by the largest polygon and not by the rock | [#400](https://github.com/fplaunchpad/core-stack-backend/issues/400) |
| Only the last polygon of a village counts | [#585](https://github.com/fplaunchpad/core-stack-backend/issues/585) |
| Farm intensity stops at the first missing map | [#883](https://github.com/fplaunchpad/core-stack-backend/issues/883) |

## Refuted

- **Shares from areas in square degrees are wrong.** In Chintamani they are at most 2 · 10^-5 from the ellipsoid, 0.002% of a watershed, and no largest village changes. For a tehsil 1° high at 37° a place can be off by 0.7%, which matters only near a limit or a tie.
- **Rounding errors of Shapely make or lose overlaps.** On 1,130 real pairs none appears or disappears.
- **Pixels next to each other overlap or leave a gap from rounding.** The code works out a common border in the same way from both sides. A farm with corners exactly as computed got nothing from its neighbours in 1,444 of 1,444 cases.
- **The holes of watersheds are lost.** The 21 holes of Chintamani are taken off by all functions that we ran.
- **Hairline gaps between watersheds change the area of a tehsil.** Closing them adds 10^-8 of it.
