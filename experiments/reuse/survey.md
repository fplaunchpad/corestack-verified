# How much of each next pipeline would the library give?
27 December 2026. An estimate for all 351 calculations of the [catalogue](../../reference/catalogue/README.md), at CoRE Stack revision d5cdc25d. **Almost nothing can be taken unchanged. About 40% needs only blocks that we have in some form, once those are made more general.** The judgements are by one model and are not verified. They are in [survey.py](survey.py), entry by entry, and the result is in [survey.csv](survey.csv).

Outside the first pipeline there are 330 entries:

| What the entry needs | Entries | Share |
|---|---|---|
| Only blocks that fit unchanged | 2 | 1% |
| Only blocks that we have, some to be made more general | 134 | 41% |
| Some blocks that we have and some that are missing | 83 | 25% |
| Only missing blocks | 60 | 18% |
| Something the library cannot cover | 48 | 15% |
| Only a rule of its own | 3 | 1% |

Counted by need, 9% of the needs are met unchanged, 53% after a change, 31% are missing and 7% are outside.

## The blocks today
Lines are definition / law / proved code, from [count.py](count.py).

| Block | Gives | How general |
|---|---|---|
| Areas (Vox, 48 / 147 / 90) | area of each code in a zone, nothing lost | any map with codes 0 to 14. Only `meaning` is tied to 13 classes |
| Crops (59 / 42 / 62) | sown area, intensity | tied to four classes, except the share of two areas (`is_share`), which is general and rounds down |
| Runoff (97 / 215 / 212) | daily runoff, mean over land parts | tied to its formula. Products, quotients and range checks are general within bounds. The weighted mean is not a block of its own |
| Balance (92 / 228 / 50) | sums that are missing when a part is, periods, running total | period length is an argument. Limits fit depths of water |
| Drought (87 / 64 / 108) | weekly classes, dry spells | limits, four weeks and three indicators are fixed |
| Join (209 / 56 / 404) | dates 2017 to 2098, class and soil codes, units | dates start at 1 July 2017. Tables are written out |
| Lean, general (128 / 402) | missing values, windows, calendar, ordered limits, runs, areas, "ever in these years" | general, for any input |
| Lean, first pipeline (520 / 1719) | the same stages with exact numbers | tied to them |

The mean over the values present, and "ever in these years", exist only in Lean. 29 entries of the second row above rely on them.

## By area
Entries by what they need. The last four columns are shares of the needs in percent.

| Area | Entries | Read | Unchanged | More general | Partly | Missing | Outside | U | G | A | X |
|---|---|---|---|---|---|---|---|---|---|---|---|
| Runoff, balance, wells | 26 | 7 | 7 | 10 | 2 | 3 | 3 | 29 | 45 | 19 | 7 |
| Drought | 30 | 10 | 6 | 9 | 8 | 4 | 3 | 16 | 51 | 29 | 4 |
| Evapotranspiration | 15 | 1 | 0 | 7 | 1 | 0 | 6 | 0 | 68 | 10 | 23 |
| Land cover map | 28 | 7 | 0 | 5 | 3 | 5 | 15 | 4 | 39 | 27 | 30 |
| Change of land cover | 9 | 2 | 0 | 7 | 0 | 2 | 0 | 9 | 73 | 18 | 0 |
| Cropping intensity, crop grid | 5 | 2 | 0 | 4 | 1 | 0 | 0 | 33 | 58 | 8 | 0 |
| Terrain, land cover on terrain | 10 | 6 | 0 | 3 | 4 | 3 | 0 | 26 | 30 | 43 | 0 |
| Surface water bodies | 10 | 3 | 0 | 4 | 1 | 5 | 0 | 9 | 36 | 55 | 0 |
| Water rejuvenation, zones | 12 | 2 | 0 | 2 | 2 | 5 | 3 | 0 | 35 | 52 | 13 |
| CLART | 5 | 4 | 0 | 1 | 3 | 1 | 0 | 0 | 56 | 44 | 0 |
| Hazards, forest fire | 22 | 8 | 0 | 9 | 3 | 0 | 10 | 2 | 68 | 15 | 15 |
| Forest additionality | 22 | 4 | 1 | 7 | 8 | 4 | 1 | 12 | 48 | 38 | 2 |
| Tree health, fringe, grassland | 13 | 9 | 0 | 4 | 6 | 3 | 0 | 14 | 41 | 45 | 0 |
| Plantation | 20 | 2 | 0 | 10 | 2 | 2 | 6 | 2 | 59 | 22 | 17 |
| Soil health, soil type | 4 | 2 | 0 | 1 | 3 | 0 | 0 | 8 | 58 | 33 | 0 |
| Farm boundaries | 12 | 5 | 0 | 2 | 6 | 4 | 0 | 3 | 58 | 39 | 0 |
| Other layers | 19 | 7 | 1 | 6 | 7 | 4 | 1 | 14 | 40 | 43 | 2 |
| Shared helpers | 14 | 2 | 0 | 6 | 3 | 5 | 0 | 20 | 40 | 40 | 0 |
| Reports: indicators | 37 | 11 | 0 | 24 | 8 | 5 | 0 | 16 | 61 | 23 | 0 |
| Reports: text | 38 | 4 | 0 | 21 | 12 | 5 | 0 | 13 | 57 | 30 | 0 |

U unchanged, G more general, A missing, X outside. Three entries need only a rule of their own and are in no column. The first two rows and cropping intensity include the first pipeline.

For the second pipeline, change of land cover, the missing block is the most frequent of three years. The areas should fit without a change, because its codes are at most 15. We read its definition and not its code.

## Third and fourth pipeline
| Rank | Candidate | U / G / A / X | For | Against |
|---|---|---|---|---|
| 1 | Terrain with land cover | 35 / 29 / 35 / 0 | Land cover is here. The reports use it. Eight findings are already listed for it. It adds three of the five blocks below | The landform map has to be fetched and is taken as given |
| 2 | Water areas by season, with the report figures | 30 / 57 / 13 / 0 | Land cover is here, `Water.lean` states most of it, and the reports name it more often than any other candidate | The outlines of the water bodies are taken as given or need connected patches |
| 3 | Drought causality | 67 / 0 / 33 / 0 | All inputs are here. Small: counting combinations and the top three | So close to the drought stage that it says little about reuse |
| 4 | Soil health | 10 / 50 / 40 / 0 | Small, used in the reports, adds percentiles | No public source for the soil maps is named in the code |
| 5 | Plantation suitability | 2 / 59 / 22 / 17 | Weighted scores and ordered limits, good for making the limits general | Many global maps, and a third of the entries reduce images |
| 6 | CLART | 0 / 56 / 44 / 0 | Small, meant for choosing recharge sites | Matches rock names by words. Earth Engine only for the last steps, not used in the reports |
| 7 | Hazards | 2 / 66 / 16 / 16 | Many simple counts over limits | Half of the entries reduce images or call R |
| 8 | Tree health, then forest fringe | 7 / 43 / 50 / 0 and 12 / 38 / 50 / 0 | Share the codes of change | Need patches and distances, and tree maps from a classifier. Fringe needs the output of tree health |

All of surface water, with rivers, census and villages, is 8 / 38 / 54 / 0. The landforms from elevation are 0 / 29 / 71 / 0. The code publishes a layer for each candidate. We did not ask the server which exist for Chintamani, or whether the files in the project's storage are public. Do this first.

## Five missing blocks
With them, the entries that lack no block go from 160 to 236 of 351 (255 with all of geometry). No other five do better by these judgements.

1. **Overlaps of polygons** (27 of the 49 entries that need geometry). For zones z and shapes k, `overlap z k` is the area of their intersection. It is at least 0, and for shapes that do not meet it adds up to at most the area of z. The geometry can stay outside: the library takes the table and checks these two facts. The other 22 need distances, buffers, centroids or repair of shapes, which it does not give. Aquifers, groundwater blocks, villages, water bodies, farms.
2. **Join and group by key** (35, 11 areas). `group k rows` is the rows with key k in order, every row is in one group, and `join a b` pairs rows with equal keys and lists the rows without a partner. Reports, villages, employment works, census, facilities.
3. **Best with a stated tie** (23, 10 areas). `best score xs` is an x with the least score, and of those the first in a given order. No x scores less. None for an empty list. Terrain clusters, largest overlap, wettest year, nearest facility, crop of a farm.
4. **Most frequent value** (23, 12 areas). `mode xs` is a value that is present with the most occurrences, by the tie rule given as an argument (lowest, middle year, most severe). Missing values do not vote, and all missing gives missing. The code has at least four tie rules. Land cover over years, water months, trees, soil classes, drought type.
5. **Moving a raster to another grid** (17, 9 areas). Target pixel t takes the source pixel that holds its centre, or the most frequent value of the source pixels whose centres it holds. Outside the source it is missing. Terrain, soil, tree and drought maps.

Next are logarithms and roots (21, 12 areas), neighbourhoods (15) and trends (10, eight of which lack nothing else). Ordered limits (59 entries), code tables (54) and means over present values (41) are needed by more entries than most of the new blocks, so making them general in Vox comes first.

## What the library cannot cover
48 entries (14%): 43 reduce collections of satellite images in Earth Engine, 2 apply trained classifiers and 7 use fits from a statistics library, with overlaps. We can state what such a step should return, and check it on samples. We cannot prove what Google runs, or that a classifier is right. 100 entries have only Earth Engine code, and 40 of the 48 are among them. The other 60 can be proved only as new code. 45 entries name a land cover map among their inputs, and those rest on its classifier.

## Checks
- 98 entries were read in the source, 1 to 11 in each area. They look slightly better covered than the rest (71% of needs against 63% for all), so the choice was not random.
- Missing values: of 39 read entries without that label in the catalogue, 20 have a rule for missing values in the source.
- A script compared the needs with the catalogue's labels. We corrected four entries and left the other differences.
- count.py passes its tests on small texts, and agrees with `cloc` on all but four of 82 files. Those four are Python with programs in strings, which `cloc` takes for comments.

## The first pipeline
Lines without blanks and comments. Not counted: the generated retention table, copied libraries, the page, and `join_entry.ml`, which was added during this survey.

| Part | Definition | Law | Proved code | Unproved | Tests |
|---|---|---|---|---|---|
| Areas | 48 | 147 | 90 | 502 | 172 |
| Crops | 59 | 42 | 62 | 36 | 61 |
| Runoff | 97 | 215 | 212 | 110 | 150 |
| Balance | 92 | 228 | 50 | 20 | 62 |
| Drought | 87 | 64 | 108 | 25 | 80 |
| Join | 209 | 56 | 404 | 87 | 243 |
| Used by several | 0 | 0 | 58 | 0 | 53 |
| **Vox and OCaml** | **592** | **752** | **984** | **780** | **821** |
| Lean | 648 | 2121 | | | |

Proved code includes functions in proved files that have no contract, and the calls of laws inside code.

## Limits
- One model judged all entries, without a second judge. The catalogue's own labels were wrong in 10 of 40 entries, and we have no error rate for ours. Trust the order of size, not the last digit. The ranks are a judgement too.
- Every need counts the same, though areas and unit changes differ much in size. Shares of needs are not shares of lines.
- 70 entries have a rule of their own, which is always new and is not counted.
- Which pixels lie in a zone is taken as given, as in the first pipeline. If it counted, most areas would lack it.
- CoRE Stack computes with floating point and often rounds to the nearest. The library uses whole numbers and rounds down.
