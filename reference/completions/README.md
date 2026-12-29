# A plain program for the last step of eight calculations

It follows the words of `native/completions/rule.md` and nothing else. The rule names three other rules, and these are followed too: `native/source/AREA_SOWN.md` (the area sown and the usual area), `experiments/pipelines/D/rule.md` (limits, threshold, classes, rates) and `native/landforms/rule.md` (range of heights, rings, zone). It is a test for other programs: it is not verification and proves nothing. All numbers are whole numbers or fractions until a result is given out.

- `completions.py`: `trees` (entry 106), `single_cropped` (116), `kharif_sown` (58), `number_of_label`, `number_of_class` and `numbers_of_units` (7), `deforestation` (193), `distance_to_value` (203), `distance_to_feature` (222), `index_of_position` (121). `Refused` is raised where there is no figure.
- `examples.py`: the worked examples of the rule and the tables of `AREA_SOWN.md`, 89 checks. All agree.
- `made_up.py SEED [COUNT [ENTRY]]`: made-up inputs, with counts of what they reach. 300 of each calculation take 5 seconds. With an entry, only that calculation is made.

`kharif_sown` answers with `percent` (in hundredths) and `class`, or with `reason` (and `year` for `large`). Beside these stand `area sown`, `usual area, sum of 8 years`, `common land` and `all land`, in square centimetres. The first two are `None` when there is no common land. The usual area is the sum divided by 8.

Run with `.tools/venv/bin/python`. Only the standard library is used, and no code of other folders. Distances and means over rings are taken place by place, so the program is for small maps.

## Where the words left room

In the order of how much they can change an answer:

1. **A pixel without forest at the start whose state at the end is not known** (193, fitted map). "Without forest" gives 0 and "with a state that is not known" gives -1. Read: 0, as such a pixel cannot lose forest, whatever its end is.
2. **Water on another code of the soil** (7). Water needs no group, so 100 or `holds all` is possible. Read: `no group`, as the three reasons are looked at first. In `units` this is -1 in place of 100 or 0.
3. **A single year with a vote** (222). "Every class has one vote" holds there as well, so a tie answered with `none` would leave the pixel out. Read: no tie. The example shows it: the third pixel is marked with `none`.
4. **What stands for no height** (121). The rule for this figure does not say. Read: as for the landforms, any number outside -100,000 to 1,000,000.
5. **The position to the nearest** (121). A half is not named. Read: up, as for the landforms.
6. **The mean of all positions of the zone** (121). Read: of the pixels that have a position, for each ring on its own. One ring can give an index where the other gives none.
7. **The labels of Dynamic World** (7). Only snow (8) has its number in the words. Read: 0 water, 1 trees, 2 grass, 3 flooded land, 4 crops, 5 shrub, 6 built-up, 7 bare, as published.
8. **`differs`** (7, point 5). The table of retentions is not in the words. This program does not have it and never answers `differs`.
9. **Years beyond the eighth that are not the season** (58). Read: a gap or a large area in them does nothing, but a bad map or other pixels outside refuse the figure.
    - **The two areas beside `large`** (58). The rule asks only for the common land and all land beside an answer. Read: the area sown and the usual area are given too, as `AREA_SOWN.md` has them missing only without common land. The rule has no limit for them, and the sum of eight years can be beyond 64 bits on the largest maps.
    - **A map without pixels** (58). Read: `no common land`, with 0 for both lands.
10. **Other limits of the landforms** (121). Read: a ring without any place gives no index and is not refused, and the number of rows and columns has no limit. A number of sizes that is not the number of rows is refused.
11. **`ahead`** (193). It changes none of the four maps. Read: it is part of the input, so a value outside 1 to 100 is refused.
12. **An unknown kind of tie, or two maps for roads** (222). Not looked at.

Maps without rows, or with rows without pixels, are accepted everywhere.

## What the made-up inputs reach

Every name in the list of `made_up.py`, which has all branches, limits, ties and refusals of the program, with 300 cases of each calculation for the seeds 1 to 6. With 5,000 cases, entry 7 has every label and every class with every season and every soil.

Entry 58 in 2,000 questions of seed 1 (`made_up.py 1 2000 58`, 9 seconds):

| Answer | Times |
|---|---|
| class 0, 1, 2 | 730, 123, 306 |
| `no common land` | 264 |
| `large` in one of the eight years, in a later season | 50, 50 |
| `never`, with land sown in the season, without | 113, 114 |
| refused, 25 for each of ten reasons | 250 |

| Question | Times |
|---|---|
| a pixel missing in no year, in all years | 968, 496 |
| in one of the eight: the season, another year | 253, 683 |
| only in a season after the eight | 262 |
| only in later years that are not the season | 248 |
| in two to seven years | 505 |
| the season is one of the eight, is after them | 822, 928 |
| common land of no, one, two and more pixels | 264, 401, 305, 780 |
| just below, at and just above 75, 85 and 100 percent, each | 41 or 42 |
| sown: 1 square centimetre below 5,000 square kilometres, exactly that, 1 square centimetre more, one pixel more, one pixel more but not on the common land, each | 50 |

Not reached: maps with 40,000 rows and as many columns, more than 16,777,216 pixels of forest, years or `gap` beyond 64 bits, large watersheds with the rings of CoRE Stack. The rings from 5 to 10 and 62 to 67 are used on three small maps in each run.
