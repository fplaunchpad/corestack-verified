# Eight calculations taken to their last step

Other pipelines prove these calculations up to one last sum, share, product or root. The programs here call them as they stand and give the finished figure. The rule, with the worked examples and what is left to the team, is in `rule.md`.

    ./build.sh                                          # proofs, runner and examples: about 40 s
    python3 breaks.py                                   # 49 planted mistakes: about 90 s
    python3 second.py 300                               # made-up inputs against a second program
    echo "target 1 4 0 0 0 30000 0 9 9 9" | ../build/completions/run     # jobs are described in job.ml

`build.sh FOLDER PART` checks one part again: `base land sown curve plant forest relief link`. Builds go to `native/build/completions`. Vox reports one slow proof (warning 222) in `position_index.ml`; it uses a tenth of its limit.

## What is proved

For each entry the type of the program says that the answer is the figure of the definition on the inputs. The second statement says the same in other words, on the values of the input.

| Entry | Program | From | To | Calls | Second statement |
|---|---|---|---|---|---|
| 106 trees | `Trees.trees` | land cover map, ground areas | cm2, m2, area without data | `Areas.Kernel`, `Rounding` | `on_pixels`: number of pixels with 6 or 13 in each row, times the area of one, without a bound |
| 116 single cropped | `Single.single` | the same | the same | the same | the same with 8 and 9 |
| 58 percent sown | `Sown_percent.sown_percent` | eight maps or more, ground areas, the season | percent and class, or the reason for none | `Areas.Kernel`, `Drought_kernel` | `says`: the eight years written out, the percent, the class by 75 and 85 percent, and the class against the rounded percent; `all_pixels_known`: no pixel without data in a year that is used |
| 7 curve number | `Curve_number.of_label`, `of_land`, `units` | cover and soil | the number, or the reason for none | `Join_kernel`, the runoff table | `only_one`: no other whole number fits the retentions; `soil_order`, `cover_order`, `label_order`; `water_says` |
| 193 density | `Density.density` | the columns of `native/deforestation` | mm2 for each pixel, two maps for each stage | `Threshold`, `Classes`, `Tables`, `Spreading.density` | `test_fitted`, `test_predicted`, `application_fitted`, `application_predicted`: counts of pixels on the input columns, and which class stands in |
| 203 distance to a value | `To_target.to_target` | map, value, width | mm for each pixel | `Near.nearest_rows` | `reached`: a pixel with the value lies at that distance, to less than 1 mm; `nearest`: none is nearer |
| 222 distance to a feature | `To_feature.to_feature` | roads, orders, or three land cover maps; ground areas | mm for each pixel | the same | the same two; a settlement is said by counting the years with 1 and with other classes |
| 121 index | `Position_index.position_index` | heights, zone, sizes, rings | two maps in thousandths | `Landforms.from_elevation` | `pixel_index`: the height and its ring behind each index; `index_says`: with any two fractions around the root in place of it; `in_order`, `half`, `none_says`; `classes_agree`: the landforms are high and low where the index passes the limit |

What a refusal of the part below means:

- 106, 116, 58: `Areas.Kernel` does not refuse. The programs look at the input themselves, and refuse if and only if it is not as `good` or `accepted` says.
- 7: a cover or group of -1 is `No_cover` or `No_group`.
- 193: a refusal of the input or no loss at all gives no map. A region without a rate gives -2 at its pixels and stops nothing else. An amount that does not fit matters only after this step.
- 203, 222: no marked pixel is -1 everywhere. It is no refusal.
- 121: when the maps are refused, both maps of indexes are empty. A pixel without a position has no index.

## What is not proved

- That the rule is what CoRE Stack means, or gives. Nothing here was run against CoRE Stack.
- Which inputs are refused is said once, in `good`, `accepted`, `is_map` and `good_size`. The examples have the ends of the ranges for the areas and widths.
- 7: the 24 numbers are typed in. The proof says that a number is given only when it fits the retentions of the runoff table, which this program reads when it runs. A wrong number passes the compiler and gives `Differs`; the examples find it. That all 24 fit is tested, not proved. That a class of Dynamic World stands for its cover is a definition, and only the order of the numbers is a law about it.
- 193: the numbers of divisions, the counted pixels and `origin` in the second statement use `how_many` and `in_class` of `native/deforestation`. That only pixels of 25 m are possible is a limit of that pipeline. The adjusted density is proved there, not here.
- 222: exactly three years of land cover, because `Built_up` of `suitability/spec.ml` takes three. More years need a change there. How roads become pixels is not part of this.
- 121: the index starts from the rounded position. How far that is from an index without this rounding is not proved. CoRE Stack works in fractions.
- `Trees`, `Single`, `Sown_percent`, the two distances, `units` and `Position_index` make their arrays when they run, and can stop for want of memory. They do not give a wrong answer then. `Curve_number.of_label`, `of_land` and `Density.density` are total.
- `job.ml`, `run.ml`, `edges.ml`, `second.py` and `breaks.py`.
- As in all of `native`: the compiler, z3 and the primitives of the Vox library that `build.sh` compiles with `-w -228`. The files here assume nothing beyond those of the programs that they call.

## Holes, and what holds each

| A proof can be empty because | Here |
|---|---|
| the program refuses everything | "nothing" is allowed only for input that is not accepted, and the examples have answers |
| nothing is said after a refusal | the reason is part of the type; each reason holds only in its own case |
| definition and code have the same mistake | the second statements, and the "both" mistakes in `breaks.py` |
| only one direction is said | distances: reached and none nearer. Roots, shares and the index: at least the number, and less than one more |
| length, or a place outside | each map has the length of its input; `pixel_index` speaks of places outside too |
| no input meets the condition of a law | the examples run every program on inputs that are accepted. No example was made for each law |
| the text claims too much | the list above |
| the statement is about another value | each second statement takes the input and the answer of the program |
| the runner is not proved | it is said so; the second program reads through it |
| it may stop, or never end | loops have a measure; what can stop is said above |

## Tests

- `edges.ml`: 158 examples with answers found by hand, among them those of `rule.md`.
- `second.py`: written from `rule.md`, with exact fractions and every pixel against every other. 24,000 jobs (seed 7) and 3,600 (seed 1) with missing values, ties, exact 75 and 85 percent and refusals: no difference. The maps have at most 9 by 9 pixels, 40 for the density, and rings of at most 4 pixels. The same author wrote both programs, so a misreading of CoRE Stack would be in both.
- `breaks.py`: 49 mistakes, at least 3 for each entry and at least one in definition and code together. Vox rejects 48. An example finds the other, a wrong curve number.
