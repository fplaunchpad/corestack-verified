# Figures in the text of the watershed and tehsil reports: what is covered

For revision `d5cdc25d` of CoRE Stack. Paths are below `dpr/`; `mws` is `gen_mws_report.py`, `tehsil` is `gen_tehsil_report.py` and `multi` is `gen_multi_mws_report.py`. The rule is [rule_1.md](rule_1.md). The village and planning reports are in rule_2.md, by somebody else. The program is [native/watershed_texts](../../../native/watershed_texts/README.md).

Nothing calls `multi` ([#928](https://github.com/fplaunchpad/core-stack-backend/issues/928)), so 313, 314 and parts of others are in no report that anybody sees.

## Entries

A question of section 17 takes the data of an entry and gives its final figures. For the entries with "one question" in the last column every step between the two is in the proof of that program. What the inputs have to be, such as the weeks of drought or the class of a landform, is said in the entry. For the others the last column says which part a proved program gives, and the sections before 17 take the rest as given.

| No. | Entry | Lines | In the rule | Given by a proved program |
|---|---|---|---|---|
| 294 | river-length-and-area | `mws:61-125` | - | yes |
| 295 | position-in-region | `mws:128-149` | 5 | the centre |
| 296 | osm-buffer-and-top-waterbodies | `mws:628-640`, `820-935`, `tehsil:593-650` | 6 | the areas |
| 297 | rainfall-type-class | `mws:234-244` | 17, with 15 and 12 | one question. Nothing in CoRE Stack calls the function |
| 298 | terrain-mix-difference | `mws:1077-1126` | 17, with 15 and 7 | one question |
| 299 | block-landuse-weighted-mean | `mws:1148-1316` | - | yes |
| 300 | landuse-advice-thresholds | `mws:1189-1232`, `1279-1356` | 17, with 15 and 12 | one question |
| 301 | combined-slope-plain-share | `mws:1380-1425` | - | yes |
| 302 | landcover-transition-summary | `mws:1431-1791` | 8 | - |
| 303 | drought-vs-normal-contrast | `mws:2110-2186`, `2636-2697` | 9 | - |
| 304 | cropped-class-share | `mws:2190-2245`, `multi:641-659` | 17, with 15, 8 and 3 | one question |
| 305 | waterbody-count-and-decline | `mws:2395-2440` | 17, with 15 and 3 | one question |
| 306 | seasonal-water-share-report | `mws:2516-2533`, `2698-2856`, `tehsil:1869-1933`, `2882-2942` | 17, with 15, 11 and 9 | one question. `multi:610-659` is left out |
| 307 | groundwater-balance-text | `mws:3066-3091` | 17, with 15 and 10 | one question |
| 308 | good-and-bad-year-water-balance | `mws:3093-3338` | 17, with 15 and 9 | one question |
| 309 | compactness | `mws:3416-3436` | 4 | perimeter and area |
| 310 | latest-populated-year | `mws:3661-3749` | 11 | - |
| 311 | aquifer-stress-decision | `mws:3836-3890`, `tehsil:1439-1505` | 17, with 15, 16, 10 and 12 | one question |
| 312 | weighted-drought-weeks | `mws:3946-3962` | 17, with 15 and 9 | one question |
| 313 | dominant-terrain-of-group | `multi:111-176` | 17, with 15 | one question |
| 314 | share-of-mws-vote | `multi:444-503`, `670-764`, `1093-1142` | 3 | - |
| 315 | pattern-rule-engine | `tehsil:718-1348`, `utils/block_patterns.json` | 12 | the trends |
| 316 | irrigation-risk | `tehsil:1768-1960` | 17, with 15 and 12 | one question |
| 317 | matched-area-and-incidence | `tehsil:1601-1760` | - | yes |

## What other proved programs give, with which arguments

These were looked at before section 17 was written. They matter for 294, 295, 296, 299, 301, 309, 315 and 317, and are a second way to a part of the others.

"Run" is [covered.py](runs/1/covered.py): the program and CoRE Stack's own function on the same made-up sheets. A run is a test, not a proof.

| For | Program | Arguments | Checked by |
|---|---|---|---|
| 299, the mean of the tehsil in 298, the means of 313 | [native/village_records](../../../native/village_records/README.md), section 6 of its rule | one group with all watersheds; x the share in ten-thousandths of a percent, weight the area in hundredths of a hectare; `people` weighs, `skip` | run, 60 watersheds: at most 0.00004 percent from the code. For slopes and plains see fault 1 |
| 301 | the same | three rows for one watershed: slopes and plains with their barren share, weighted by their share of the land, and the rest with 0; `strict` | run, 40 cases: equal to the two decimals of the code. That slopes and plains are at most 100 percent is for the caller |
| 312 | the same | three rows: x the weeks of the class times 10,000, weights 1, 2, 3; `strict` | run, 8 years: equal to rounding |
| 317 matched area | the same | groups 1 matched and 2 not; the sum of a, the cropped area | run, 40 watersheds: equal |
| 317 incidence | the same, once for each year | the watersheds that are taken; x 0 or 1,000,000, weight the cropped area | run, 8 years: equal to the four decimals of the code |
| 294 length of rivers, 309 perimeter | [native/recharge](../../../native/recharge/README.md), section 2 | `outline`, each time, every line; the number of the name as order, 1 to 11. For a perimeter the ring as a closed line in a larger square. The scales are from native/near | run on squares worked out by hand. The code measures in EPSG:3857 ([#35](https://github.com/fplaunchpad/core-stack-backend/issues/35)), so the two differ by 3 to 7 percent |
| 294 and 296 areas | [native/overlaps](../../../native/overlaps/README.md) | `area`, and `shares` for the part inside | read only: the program is not built on this machine |
| 295 centre | [native/zones](../../../native/zones/README.md) | `outline` | read only |
| 304 shares | [native/indicators](../../../native/indicators/README.md) | one year | run: 16.6667, 33.3333 and 8.3333 percent beside 16.67, 33.33 and 8.33 |
| 306, share of the area with water | [native/report_indicators](../../../native/report_indicators/README.md), section 6 | the water of a season in each year and the area | run, 20 cases against the formula of the code: equal |
| 305, 307, 311, 316 trend | native/indicators | the yearly list, level 0, five values at least | its own rule and tests. `[1, 2, 3, 4]` has no trend in the test of the code either |
| 311 code of the class | native/report_indicators, section 5 | the names of the class | its own rule |
| 316 mean of the shares | [native/water](../../../native/water/README.md), section 8 | rabi and the whole of each year | read only. Its answer is rounded, and section 12 takes the exact mean |
| 297, classes of 304 | block `Levels` of [native/library](../../../native/library/README.md) | 297: limits 740, 960, 1,200, 1,620 mm, each part of the class above | run at eight values: same classes |
| 313 most frequent | block `Mode` of the same | the codes in the order in which ties are settled | run on ties of two; which one the code takes is the smallest |

The blocks of native/library are proved for what their laws say, and have no rule of their own that was reviewed. So 297 and the class of 313 count by section 17 and not by these blocks. Section 6 of the [rule of the shapes](../shapes/rule_2.md) says the most frequent class with its ties.

The class of a landform goes to 100 in 313, where it is counted, and only to 3 in 300, where it decides.

## Taken as given

- The cells. How a layer is read is section 2 of the [rule of the indicators](../report_indicators/rule_1.md).
- That the published table is the one in `block_patterns.json` was compared by reading. The names of the figures and their units are ours.
- The state of a trend, and the figures of the column "Where the figure comes from" in section 12, when a question of these sections is asked by itself. In section 17 the trends are worked out.
- The logarithm in section 7. The rule says for which numbers D is above the limit, not how to find out.

## Left out

- A watershed that `mws_intersect_swb` does not name gets only the sentence that no water bodies were found (`mws:2480-2520`). The caller of 306 asks nothing for it.
- The mean water surface of a group in its area in `multi:610-659`, part of 306: nothing calls it, and it stops before its first figure, as it reads a column that its sheet does not have.
- In 306, which watersheds are taken for the yearly shares of a tehsil: those at risk by 316, or those that suit fish by 320. The caller gives a question with only these.

- The words of the sentences, lists of names, and dates of the monsoon ([#403](https://github.com/fplaunchpad/core-stack-backend/issues/403)).
- The buffer of 0.005 degree around a watershed in 296 (`mws:628-640`). It decides which places are named, is about 550 m from north to south and less from west to east, and has no meaning on the ground. A circle around the centre is in native/zones.
- The number of people and of villages in the pattern of castes and tribes, `tehsil:1215-1290`: the pattern is only shown when somebody lives there. It decides on the text, not on the state of a watershed.
- What `tehsil` shows with the patterns beyond the figures above, such as the flow diagrams.
- The three largest years in `multi:864-1049`. The code there reads one column three times and nothing calls it.

## What was run

All with one process, on made-up data unless said.

- [rule.py](runs/1/rule.py) has the calculations of sections 3 to 12 in exact numbers. [examples.py](runs/1/examples.py) compares it with the worked examples: all agree. The refusals for *Size* are only tried where section 13 has an example.
- [compare.py](runs/1/compare.py) compares it with CoRE Stack's functions. Section 12 with `fails`: the six patterns of a watershed for 300 made-up ones, with gaps, no difference. The two patterns of villages were not compared. Section 7: 60 cases, section 11 with `own` and `nonzero`: 40, the flag of section 9: 60, no difference.
- [chintamani.py](runs/1/chintamani.py) runs the text on landforms and on cropping intensity on the published layers of Chintamani, 114 watersheds.
- Sections 15 to 17 are compared with their worked examples, with the program of a second author and with questions made by chance in [native/watershed_texts](../../../native/watershed_texts/README.md). Of the functions of CoRE Stack those for 300 and for the falls of 306 were run on a few made-up sheets while the words were written, not in a comparison that is kept here.
- Sections 3 to 6, 8, 10 and the shares of section 9 were compared with the code by reading only.
