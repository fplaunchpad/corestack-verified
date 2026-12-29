# Eight calculations taken to their last step

Other pipelines prove these calculations up to one last sum, share, product or root. The programs here call them as they stand and give the finished figure. The rule, with the worked examples and what is left to the team, is in `rule.md`.

    ./build.sh                                          # proofs, runner and examples: about 40 s
    python3 breaks.py                                   # 178 planted mistakes: about 3 minutes
    python3 second.py 300                               # made-up inputs against a second program
    echo "target 1 4 0 0 0 30000 0 9 9 9" | ../build/completions/run     # jobs are described in job.ml

`build.sh FOLDER PART` checks one part again: `base land sown curve plant forest relief link`. Builds go to `native/build/completions`. Warning 228 names a step that Vox takes without a proof. It is an error in all files but those of the Vox library. A file can turn a warning off for itself, so `build.sh` also searches the files of this folder for `external`, `assume`, `Obj`, `magic`, `Marshal`, `unsafe`, extensions, and every attribute but `[@def]`, `[@def transparent]` and `[@@decreases ...]`, and stops when it finds one. This is a search in the text and no proof, and it does not look at the files of the other pipelines. Vox reports one slow proof (warning 222) in `position_index.ml`; it uses a tenth of its limit.

## What is proved

For each entry the type of the program says that the answer is the figure of the definition on the inputs. The second statement says the same in other words, on the values of the input. `told.ml` calls each program and gives its answer a type in the words of the second statement, for any fault, year and pixel:

- 106, 116, 58, `of_label`, `of_land`: the second statement, with the refusals.
- 121: the refusals, and each index in squares from its position. That the positions are those of the heights is in the first definition, `is_result`; `pixel_index` says it a second time, and `told.ml` does not repeat it.
- `units`: for any unit the answer behind its number.
- 203, 222: for any pixel a target at its distance, and for any other target that it is not nearer. The mask of 203 too.
- 193: the refusals, no classes and the threshold. For the densities it gives the first definition, `defined`. The four laws `test_...` and `application_...` of `density.ml` hold for every answer with it, but `told.ml` does not repeat them.

Entry 58 compares the common land of the season, as [`AREA_SOWN.md`](../source/AREA_SOWN.md) says. These laws of `sown_percent.ml` are about it. `told.ml` does not repeat them:

- `in_order`: the land sown in any year is at most the common land, and that at most all land.
- `no_common_says`, `common_says`: the answer is `no common land` when, and only when, no pixel has data in all these years.
- `only_common_counts`: two inputs with the same pixels in common, and the same of these sown in each year, have the same percent or reason. So the values of other land have no influence but on the area of all land.
- `no_gap_says`: when every pixel inside has data in all these years, the common land is all land, and the land sown is the area of the classes 8, 10 and 11 on the whole map.

A refusal is said twice as well. Each entry has a list of what can be wrong, with its place: a row, a value, a ground area, a year. `refused_says` gives one of them for each input that is refused, and `accepted_says` shows that an input with an answer has none.

| Entry | Program | From | To | Calls | Second statement |
|---|---|---|---|---|---|
| 106 trees | `Trees.trees` | land cover map, ground areas | cm2, m2, area without data | `Areas.Kernel`, `Rounding` | `on_pixels`: number of pixels with 6 or 13 in each row, times the area of one, without a bound; the land without data counted on its own |
| 116 single cropped | `Single.single` | the same | the same | the same | the same with 8 and 9 |
| 58 percent sown | `Sown_percent.sown_percent` | eight maps or more, ground areas, the season | percent and class, or the reason for none; the areas of the common land and of all land | `Two_codes.both` with `Areas.Kernel`, `Drought_kernel` | `says`: the pixels with data in all nine years written out, as numbers of pixels times the area of one; both areas, the percent, the class by 75 and 85 percent; each reason for none, and that no earlier year gives another; `one_answer`: one input has one answer. What the common land does is said below |
| 7 curve number | `Curve_number.of_label`, `of_land`, `units` | cover and soil | the number, or the reason for none | `Join_kernel`, the runoff table | `only_one`: no other whole number fits the retentions; `soil_order`, `cover_order`, `label_order`; `water_says`; `label_says`, `land_says`: every code of the maps in words, with the season; `unit_says`: the answer behind each number of `units` |
| 193 density | `Density.density` | the columns of `native/deforestation` | mm2 for each pixel, two maps for each stage | `Threshold`, `Classes`, `Tables`, `Spreading.density` | `test_fitted`, `test_predicted`, `application_fitted`, `application_predicted`: counts of pixels on the input columns, and which class stands in; `threshold_says`; `no_classes_says`: no pixel was lost |
| 203 distance to a value | `To_target.to_target` | map, value, width | mm for each pixel | `Near.nearest_rows` | `reached`: a pixel with the value lies at that distance, to less than 1 mm; `nearest`: none is nearer; `mask_says`, `sizes_say`: the mask and the shape |
| 222 distance to a feature | `To_feature.to_feature` | roads, orders, or three land cover maps; ground areas | mm for each pixel | the same | the same two; a settlement is said by counting the years with 1 and with other classes |
| 121 index | `Position_index.position_index` | heights, zone, sizes, rings | two maps in thousandths | `Landforms.from_elevation` | `pixel_index`: the height and its ring behind each index; `index_says`: with any two fractions around the root in place of it; `squares_say`: the same in squares, at least the index and less than one thousandth more; `in_order`, `half`, `none_says`; `classes_agree`: the landforms are high and low where the index passes the limit |

What a refusal of the part below means:

- 106, 116, 58: `Areas.Kernel` does not refuse. The programs look at the input themselves, and refuse if and only if it is not as `good` or `accepted` says.
- 7: a cover or group of -1 is `No_cover` or `No_group`.
- 193: a refusal of the input or no loss at all gives no map. A region without a rate gives -2 at its pixels and stops nothing else. An amount that does not fit matters only after this step.
- 203, 222: no marked pixel is -1 everywhere. It is no refusal.
- 121: when the maps are refused, both maps of indexes are empty. A pixel without a position has no index.

## What is not proved

- 58: that the common land is the right land to compare is a choice of the team, and there is no least share of it. The answer gives both areas so that a reader can see how much was compared.
- That the rule is what CoRE Stack means, or gives. Nothing here was run against CoRE Stack.
- 7: the 24 numbers are typed in twice, in `number` and in `written`. The proof says that a number is given only when it fits the retentions of the runoff table, which this program reads when it runs. The same wrong number in both passes the compiler, unless it breaks one of the orders, and the answer is then `Differs`; the examples find it. That all 24 fit is tested, not proved. That a class of Dynamic World stands for its cover is a definition, written down twice (`cover_of_label` and `ground_of_label`). A misreading of the labels would be in both.
- 193: the numbers of divisions, the counted pixels and `origin` in the second statement use `how_many` and `in_class` of `native/deforestation`. That only pixels of 25 m are possible is a limit of that pipeline. The adjusted density is proved there, not here.
- 222: exactly three years of land cover, because `Built_up` of `suitability/spec.ml` takes three. More years need a change there. How roads become pixels is not part of this.
- 121: the index starts from the rounded position. How far that is from an index without this rounding is not proved. CoRE Stack works in fractions.
- Two steps can stop for want of memory, as they make arrays: `Two_codes.space`, which is given nothing of the input, and `Landforms.from_elevation` of `native/landforms`. All programs of the table are total: they end, and they raise nothing. They take the arrays, or the landforms, as an argument.
- The second statements use a few words of the pipelines below: `Values.item` and `cell` (the value at a place), `how_many`, `in_class` and `stands_in` for 193, `is_position` and `sums_of` for 121, and the table of retentions for 7. A mistake there, in definition and code together, is a matter for those pipelines.
- `job.ml`, from the words of a job to the arguments and from the answer to what is printed, for all eight entries. We chose tests by hand and no proof: a proof would be about this one text format, and a pipeline that uses the programs has its own input. `run.ml`, `edges.ml`, `second.py` and `breaks.py` are not proved either.
- As in all of `native`: the compiler, z3 and the primitives of the Vox library that `build.sh` compiles with `-w -228`. The files here assume nothing beyond those of the programs that they call.

## Holes, and what holds each

| A proof can be empty because | Here |
|---|---|
| the program refuses everything | "nothing" is allowed only for input that is not accepted, and the examples have answers |
| nothing is said after a refusal | the reason is part of the type. The laws say what is wrong with a refused input, and that nothing is wrong with one that has an answer. For 58 one input has one reason |
| definition and code have the same mistake | the second statements, and the "both" mistakes in `breaks.py` |
| only one direction is said | distances: reached and none nearer. Roots, shares and the index: at least the number, and less than one more, also when the exact value is a whole number |
| length, or a place outside | each map has the length of its input; `pixel_index` speaks of places outside too |
| no input meets the condition of a law | the examples run every program on inputs that are accepted. No example was made for each law |
| the text claims too much | the list above |
| the statement is about another value | each second statement takes the input and the answer of the program |
| the runner is not proved | it is said so. Each argument, limit and refusal has jobs in `edges.ml`, 32 mistakes in `job.ml` are found by them, and the second program reads through it |
| it may stop, or never end | the programs are total; the two steps that can stop are said above |
| an assumption is hidden | warning 228 is an error, and the text is searched for ways round it |

## If definition and code were wrong together

Which law fails, by what is wrong. The names are those at which Vox stops in `breaks.py`, or those that speak of the item.

| Entry | Item | Law |
|---|---|---|
| 106, 116 | values: classes, outside, no data | `on_pixels`; `accepted_says` for values below -1 |
| | ground areas; rows and columns | `on_pixels`; `refused_says` and `accepted_says` for the ranges |
| | cm2, m2, area without data | `on_pixels` |
| 58 | maps, ground areas | `on_maps` in `says`; `refused_says`, `accepted_says` for shapes, pixels outside and the number of years |
| | the season | `says`; `refused_says` for its range |
| | which pixels are common, and all land | `same_class`, `same_common`, `same_part` below `says` |
| | now, eight, percent, class, common, all | `says` |
| | no common land, large, never and their order | `says`, `one_answer` |
| 7 | labels, classes, season, soil | `label_says`, `land_says` |
| | the switch for water | `water_says`, `label_says`, `land_says` |
| | the 24 numbers, the bins of slope | `in_words`, `only_one`, the three orders |
| | the reasons; the numbers of `units` | `label_says`, `land_says`; `unit_says`, `no_units` |
| 193 | states, distances, divisions | the four laws `test_...` and `application_...`; `refused_says` for the ranges |
| | the choice of the gap | the two `..._predicted`; `refused_says` for its range |
| | years, `ahead` | `refused_says`, `accepted_says`; the maps do not depend on them |
| | threshold, 0, -1, -2 | `threshold_says`; the four laws |
| | no classes | `no_classes_says`, `accepted_says` |
| 203 | value, value for no data | `reached`, `nearest`, `mask_says` |
| | width | `Length.span` in the same; `accepted_says` for its range |
| | -1 | `nearest` |
| 222 | codes of roads and orders, the three years, the tie | `is_feature` in `reached` and `nearest` |
| | ground areas | `Length.span`; `accepted_says` for the range and the shapes of the years |
| | -1 | `nearest` |
| 121 | heights, zone, rings, what they see | `pixel_index` |
| | sizes | `result_says` for signs and number; what they do to the landforms is a matter for `native/landforms` |
| | the half, the unit, the rounding | `index_says`, `squares_say` |
| | no index; empty maps | `none_says`, `pixel_index`; `result_says` |

## Tests

- `edges.ml`: 576 examples with answers found by hand, among them those of `rule.md` and the tables of `AREA_SOWN.md`, each season of 16 maps, to 2032, and each of 40, to 2056. The last part is for the runner: values for no data as -9999 and 255, limits and one beyond, the order of rows, columns, years, rings and stages, each kind of refusal, and lines that are no job.
- `second.py`: written from `rule.md`, with exact fractions and every pixel against every other. 22,084 jobs with the count 1000 and seed 7, and 9,473 each with 300 and seeds 1 and 3: no difference. The maps of 58 are 7 to 16. They have maps, rows and columns that do not fit, every code of 7, pixels without data and large areas in one input, missing values, ties and refusals. The maps have at most 9 by 9 pixels but for those of the large areas, 40 for the density, and rings of at most 4 pixels. The same author wrote both programs, so a misreading of CoRE Stack would be in both.
- `build.sh` writes the statements of the laws that this page names, and those of `told.ml`, out once more and compiles them against the laws. So a law that says less does not pass the build. [`emptied_laws.py`](../source/emptied_laws.py) gives each of the 65 the result `true`, one at a time: the build finds every one.
- `breaks.py`: 178 mistakes. 134 are in the code, the definition or both (95), and Vox rejects all 134. One more is in the second statement too, that the season of 2026 needs data in 2025, and the examples find it. A few of these 95 stop at a proof of the program and not at a law (`area_tally`, `pixel`, `ends`, `index_of`). They say nothing about the second statement. 32 are in `job.ml`, and the examples find all. 11 are ways round warning 228, and the search in the text stops all.
