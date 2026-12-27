# Land cover on terrain

From the pixels of a watershed to three labels with their shares: the terrain with five shares, and the land cover of its plains and of its slopes with seven each. It follows CoRE Stack's `computing/lulc_X_terrain`. The rule was drafted in [`terrain_draft.txt`](../../experiments/reuse/terrain_draft.txt). It is the third pipeline, built to see [what the library gives](../../experiments/reuse/terrain.md). Landforms are taken as given.

```
bash native/terrain/build.sh                # needs the Vox compiler in .tools/vox and z3
native/build/terrain-vox/edges              # checks with a known answer
cd native/build && python3 ../terrain/centres.py terrain/centres.json 8 > terrain-vox/zone8.txt
../../.tools/venv/bin/python ../terrain/compare.py terrain-vox/run terrain-vox/zone8.txt \
  whole/data/pixels terrain/landform.bin terrain/coarse terrain-scout/published       # 45 s
bash ../terrain/lean/compare.sh             # against the definitions in Lean, needs lake
python3 ../terrain/breaks.py                # deliberate mistakes, about 2 minutes with 6 at once
terrain-vox/run maps whole/data/pixels terrain/landform.bin terrain/coarse 2023,2024,2025 \
  terrain-vox/zone8.txt 8 lowest both count 400 area OUT.csv
```

The files of pixels and `centres.json` come from [`reference/terrain`](../../reference/terrain/README.md). `run.ml` explains the arguments.

| File | What it has |
|---|---|
| `terrain_spec.ml` | The definition: kinds, one class for three years, groups, the code of a pixel, areas, shares, nearest centre, gap, slack |
| `terrain_laws.ml` | What follows from it |
| `terrain_zone.ml` | The maps, and the zone of the codes of one side |
| `terrain_labels.ml` | `right`, the contract from the maps to the labels, `promises`, what follows from it, `labels_from`, the total program on given zones, and `terrain_labels`, which fills the zones in |
| `terrain_meaning.ml` | The definitions said once more in other words, in both directions: what is accepted, asked for, safe and refused |
| `run.ml`, `centres.py`, `build.sh` | Reads files and writes the table. Not proved |
| `edges.ml`, `breaks.py`, `compare.py` | Tests |
| `lean/` | A test that asks this program and `Envspec.Terrain` the same questions |

## What the caller chooses

- The tie of three years with three classes: the smallest number, the latest year, or no class.
- The divisor of a side: that side alone, or plains and slopes together.
- Whether land without a class in any year is in the divisor.
- The least area for a label of land cover, and `size`, the area that is compared with it.
- The centres: 1 to 100 for each label, in whole hundredths of a percent, and the terrain labels whose plains or slopes get a label. Each of these has to be in the table of the terrain.
- The maps: landforms for the terrain, and landforms with three years of land cover for the sides, each with its own areas. They can be the same map. With areas of 1, pixels are counted.

Fixed: landform 3 is a ridge and 9 a valley, as in the draft; the first of equally near centres; shares rounded down to a hundredth of a percent.

## What is proved

`terrain_labels rule centres maps size` gives an outcome with `right rule centres maps size outcome`.

`labels_from` is total. It takes the two zones as input, whatever they hold, and says when there is an answer: exactly when the input is accepted and both zones have their codes. `terrain_labels` fills the zones in and calls it.

**Status 0.** The input is accepted. Each place of the two zones, also beyond the maps, has the code that `code` gives for the four values there (`every_place`), and the four maps agree on what is outside. All areas are those of `Zone.area` on these zones and on the map of landforms, the shares are those of these areas, and the labels are the nearest centres of these shares. From this, `promises` gives for each label:

- The parts and the divisor fit in the watershed. The area of the watershed is the sum over the fifteen codes, and the same for plains and slopes.
- The shares are at least 0 and together at most 10,000, when there is land to divide by.
- The label is one of the centres. No centre is nearer, and none before it is as near.
- The gap is -1 exactly when there is one centre. Every other centre is farther by at least the gap, and `gap_is` names one that is farther by just that.
- When a label is `safe`, its lead over every other centre is more than the slack. The slack is the one of `program_safe` in [`Terrain.lean`](../../spec/Envspec/Terrain.lean). That the two formulas are the same is read, not proved.

**What `safe` means.** Two numbers are rounded: the shares, down, and the centres, to the nearest whole hundredth of a percent. `safe` says that this rounding cannot have changed the answer. It holds under two conditions: the centres given are the exact ones rounded to the nearest, and the areas are exact. It says nothing about errors in the maps or in the areas. The terrain label is safe when its lead is more than the slack (`labels_are`). It decides whether a side gets a label. So the flag of a side is set exactly when (`side_told`)

- the watershed is not above the least area, or
- no land has a landform, or
- the terrain label is safe, and no label is asked for, or there is no land to divide by, or the side's own lead is more than its slack.

This is also the flag when the side has no label. The formula is `safeSide` in Lean, and `side_safe` proves there that the label is then that of exact shares and exact centres, and that there is none when the program gives none. `lean/compare.sh` compares the two formulas on many cases: a test, not a proof. The terrain without a landform has no label, and its flag is set.

**Status 1**, exactly when the input is not accepted: maps of different shape or outline, rows without an area or areas without a row, more than 40,000 square kilometres on either map, no centre or more than 100, a centre with the wrong number of coordinates or one that is not from 0 to 10,000, or a list with a number that is not a label of the terrain table. `then_accepted` and `only_accepted` say this in both directions. **Status 2**, exactly when the input is accepted and a zone does not hold its codes. The zones are then the ones that were given. It has not been seen from `terrain_labels`. In both cases every number is -1, no label is safe, and the arrays have their 5 and 7 places (`refusal_is`).

About the definition, apart from the code: counting votes and a rule by cases give the same class (`usual_cases`); a class of two years is the class, for each tie, and two years that differ follow the tie when the third has none (`two_differ`); exchanging landforms 5 and 6 exchanges the two sides; every landform and class is listed once more by kind and group, and every part by its place in the row of shares; the divisor is the watershed without what is meant to be left out (`divisor_is`); a share is the largest whole number that is not above the exact one, in exact arithmetic; the distance has one square for each share; the slack covers what rounding can take from one share, at the ends of the ranges (`slack_covers`); nothing overflows for input that is accepted.

## What the contracts do not say

- That the centres, kinds and groups are good choices, or the zone of centres the right one. A mistake made in the definition, the laws and the code can pass.
- That `size` is the area of the pixels. The two are not compared: the published area of a watershed and the sum of its pixels differ by up to 0.53% for Chintamani, so a check for equal numbers would refuse good data. The runner uses the sum of the pixels inside.
- That the maps are those of the watershed, the years are in order, and the landform of a 10 m pixel is that of its 30 m pixel. The two maps can be of different places.
- That a label is given only where the side has land. With plains and slopes together as the divisor, slopes of no area have shares of 0 and get the nearest centre to that, as in CoRE Stack.
- That `terrain_labels` answers. `fill` is not proved, so it could stop, or give a wrong zone and with that status 2.
- Anything when the program does not end: it can run out of memory.
- That a label that is not safe is wrong.

Trusted: the Vox compiler, Z3, and the primitives `Iarray.Refined.get` and `Int.Refined.div`. No proof is assumed anywhere, in these files or in those of the library that are used. `areas/input.ml`, which calls `Iarray.init`, is outside the proof, but what it fills in is checked by proved code.

## What the runner checks

It is not proved. It refuses, and writes no table: a file of maps whose length is not that of its index; a landform other than 1 to 11, 254 (outside) and 255 (none); outlines that differ, which the proved program finds; fewer or more than three years, or years that are not in order; a watershed that is there twice or has no landforms of 30 m; a table of centres whose first line does not have the zone asked for, the numbers of centres in the file and the unit of 1 / 10,000; any number that is not a whole decimal one.

It accepts these without a word, and the labels can then be wrong:

- maps of another place, or landforms and land cover of different places, when the sizes and outlines fit; `landform.bin` has no names in it;
- names of watersheds that are exchanged in an index, and years that are listed in another order than the maps have;
- an index with fewer watersheds, when its files fit; the table then has fewer rows;
- areas of rows that are wrong, such as ten times too large, or 0;
- centres in another order, or other numbers, when the first line fits. The labels are numbers in the order of the file;
- classes of land other than 1 to 13. They count as no class.

## Differences from CoRE Stack

- Only the local version is followed (`lulc_on_plain_cluster_local.py`, `lulc_on_slope_cluster_local.py`). It takes the last three years. The Earth Engine version takes the most frequent class of all years from the first to the last (`lulc_on_plain_cluster.py:80`, `lulc_on_slope_cluster.py:76`).
- The project leaves a pixel out when its first year has no data, and keeps it when only the second or third has none ([#968](https://github.com/fplaunchpad/core-stack-backend/issues/968)). No choice here does that. `leave` leaves a pixel out when no year has a class, `count` leaves none out.
- A pixel whose classes are all above 13 is in the project's divisor, with no share. `leave` leaves it out.
- The project compares the published `area_in_ha` with 400. The runner compares the area of the pixels. For Chintamani this gives the same watersheds.
- The project accepts one or two years. Here there are three.
- With nothing to divide by, the project gives label -1 and shares of 0. Here the shares are -1.

## Differences from the draft

- A number above 13 is no class and has no vote. In the draft it has one: 14, 14 and 6 give no class there and trees here.
- Land without a class in any year has the codes 12 and 13. The draft gives 11 and 9. With `count` the figures are the same. CoRE Stack leaves such land out, and that is `leave`. A tie without a class stays 11 and is always in the divisor.
- The shares of a side are given also when it gets no label. Then only the label, the gap and the slack are -1.
- Centres, their number and the terrain labels with plains and slopes are data. The area that is compared with the least one is an argument.
- Terrain and land cover can be counted on separate maps.
- Sides and ties are names and not numbers. The class for three years is written with the block for the most frequent value.

## Tests

`compare.py` ends with an error when anything differs.

- 114 watersheds of Chintamani, 2023 to 2025, against the published layers: all labels of terrain, plains and slopes are the same, where there is none too. Published terrain shares are at most 0.01 points away, which is the rounding, with pixels counted as 1. Published shares of land cover are not compared here: see [`reference/terrain`](../../reference/terrain/README.md).
- The same 114 against `second.py`, for the terrain on pixels of 30 m and of 10 m, by area and by number, with other ties, divisors and years, and with least areas of 500, 501, 999 and 1,000 ha, where labels go away one after another, with `count` and `leave`. Labels, shares, divisors, areas, gaps, slacks and `safe`: none differs. Chintamani has no land without a class, so `count` and `leave` are the same there.
- 2,880 made-up watersheds with up to nine pixels in a row and six rows, through files of maps, with all choices and some with exactly the least area: none differs. Nor do 4,000 random ones with one pixel in a row. The same for the centres of zones 1 and 5, with 2,880 and 2,400 each.
- 34 changed files, tables and choices are refused.
- With the published choices everything is safe for the 114. The closest is plains of 2_31872: gap 61,735, slack 19,551.
- `lean/compare.sh`: 114,588 pixels and 12,000 random watersheds, with codes, parts, shares, labels, gaps, slacks and the flags of sides: no answer differs.
- `edges`: 50 checks, among them equal centres, the least area, 15 refusals, zones with a wrong code, a watershed whose terrain label is not safe, empty maps, 40,000 rows, rows of 40,000 pixels and exactly 40,000 square kilometres. It also runs with a stack of 512 kB.
- `breaks.py`: 115 deliberate mistakes, 57 of them made in the definition and in the code together, are rejected. One is accepted, as stated: which of two equally near second centres the slack is for. 19 mistakes in the runner are noticed by `compare.py` with made-up files alone.

`second.py`, `compare.py` and the program come from the same draft. A wrong idea in the draft shows no difference.

## Lines

Without blanks and comments, by [`count.py`](../../experiments/reuse/count.py). The library, `areas/` and `arith.ml` are not in this table, and no line of them is changed.

| File | Definition | Law | Proved code | All |
|---|---|---|---|---|
| `terrain_spec.ml` | 129 | 0 | 45 | 174 |
| `terrain_laws.ml` | 39 | 330 | 88 | 457 |
| `terrain_zone.ml` | 43 | 78 | 115 | 236 |
| `terrain_labels.ml` | 62 | 54 | 335 | 451 |
| `terrain_meaning.ml` | 39 | 241 | 12 | 292 |
| All proved | 312 | 703 | 595 | 1,610 |

Not proved: `run.ml` and `centres.py`, 132. Tests: `edges.ml`, `breaks.py` and `compare.py`, 533, and `lean/`, 125.
