# The figures in the texts of the village and planning reports: what is covered

For revision `d5cdc25d` of CoRE Stack. The rule is [rule_2.md](rule_2.md), what looks wrong is in [faults_2.md](faults_2.md). `village`, `tehsil` and `dpr` are `gen_village_report.py`, `gen_tehsil_report.py` and `gen_dpr.py` in `dpr/`, and `stats` is `stats_generator/utils.py`. Programs that are proved are below `native/`.

## Entries

| No. | What | Lines | Proved already, with these arguments | In the rule |
|---|---|---|---|---|
| 318 | groups of people in the tehsil | `tehsil:2408-2486`, `stats:3305-3350` | nothing | 5 |
| 319 | villages of watersheds with few works | `tehsil:2585-2619`, `820-864` | the way from villages to a watershed, see A. Few works of a watershed: `low` of [villages](../../../native/villages/README.md) with `least` = 100 | 6, the way back |
| 320 | good for fish | `tehsil:2729-2835` | mean shares and trend, see B | 7, limits, score, flag |
| 321 | class, colour and score of a topic | `village:71-82`, `108-113` | nothing | 8 |
| 322 | distances to groups of services | `village:795-807`, `858-910`, `988-1022`, `1114-1152`, `2050-2151` | the distance of a group, see C | 9, class for schools |
| 323 | score of a section, and its mean over villages | `village:550-663`, `723-771`, `1256-1285`, `1354-1377`, `1429-1460`, `1553-1589` | all, see D | nothing |
| 324 | nature and irrigation of a village | `village:1895-1927`, `2251-2338`, `2672-2682`, `2741-2785` | mean of two scores, see D. Works of all years: [villages](../../../native/villages/README.md) | 8, class from number or name |
| 325 | watershed of a settlement and a well, centre of a plan | `dpr:168-176`, `296-321`, `607-668`, `get_dpr_sectionwise_data.py:54-95` | all, see E | nothing |
| 326 | wells and households by settlement, water structures | `dpr:680-690`, `822-842`, `get_dpr_sectionwise_data.py:262-290`, `395-435`, `utils.py:308` | the sums, see D | 10, names to numbers |
| 327 | shares and the rest | `tehsil_report.py:165-210` | nothing | 11 |
| 328 | stresses of a watershed, km² | `tehsil_report.py:282-307` | nothing | 12, 14 |
| 329 | one group or several | `utils.py:100-140` | nothing | 13 |
| 330 | acres | `services.py:193-200` | nothing | 14 |
| 331 | works by status | `services.py:899-915`, `1125-1134` | nothing | 15 |
| 289 | works by region, year and kind | `stats:2706-2858` | the counts: [villages](../../../native/villages/README.md). The watershed of a work: E | 3, year and kind |
| 292 | sums by season | `stats:3198-3252`, `computing/utils.py:349-444` | the days of the seasons: [join](../../../native/join/README.md) | 4 |

## A to E: a proved program with other arguments

[runs/covered.py](runs/2/covered.py) runs the built programs on small made-up tables: 21 comparisons with answers by hand or with CoRE Stack's own function, no difference. This shows that the arguments mean what is said here. It is no proof that the two agree everywhere.

**A. At least one village of a watershed passes (319).** [village_indicators](../../../native/village_indicators/README.md), section 3 of its rule: the villages of the watershed as one group, the mark 0 or 1 as distance, `over` = `largest`, `gaps` = `skip`, all limits without effect. The value is the answer. With `strict` one unknown village makes it missing, also beside a 1.

**B. Shares and trend (320).** The mean of the yearly shares of water that is there in rabi and zaid is `answer_of` of [water](../../../native/water/README.md), found by reading its rule (8a, `base` = 0). It is rounded to millionths for each year and in the mean. So a mean within a millionth of the limit can fall on the other side, and no published area is that exact. The trend is `ground_trend` of [indicators](../../../native/indicators/README.md) with `level` = 0 and the yearly areas in the place of the storage. It was run on four lists and agrees with `pymannkendall`. Below 5 years it is missing.

**C. The distance of a group (322).** [places](../../../native/places/README.md), section 9 of its rule: the services as features with a distance in m (km × 1,000), `take` = `far` or `near`, `gaps`. Farthest: primary, upper primary and secondary school. Nearest: higher secondary school, college and university. For banks, ration shops, markets and animal health the report shows a distance and draws no class from it. Each is a group of its own list. The proof of `places` is under review.

**D. Sums and means by group (323, 324, 326).** [village_records](../../../native/village_records/README.md), section 6 of its rule, `repeat` = `each`, one line for each row.

| Figure | Rows | Group | Value | `weigh`, `gaps` |
|---|---|---|---|---|
| score of a section, 1 to 5 values | the topics | the village | score in millionths, as `x` | `equal`, `skip` |
| mean of a section over the tehsil | the villages | one | the same | `equal`, `skip` |
| nature: farming without chemicals, and works | the two | the village | the score of section 8 × 10,000 | `equal`, `skip` |
| wells and households of a settlement | the wells | number of section 10 | households, as `a` | no effect, `skip` |
| water structures | the structures | number of section 10, with the type | households, as `a` | no effect, `skip` |

CoRE Stack takes 0 for a missing column and 0.33 for a village without a line in the mean of the tehsil. An empty cell gives `nan`. Here both are left out, and `k` says so.

**E. Point in an outline (325, 289).** [places](../../../native/places/README.md), section 4 of its rule, outlines = watersheds, features = points. For a settlement `pick` = `first`, for a well `largest`, which for a point on a shared border gives the lower number. A well gets a watershed in the code only if this watershed has a settlement. This is the same call with a shorter list of outlines. The centre of a plan is the centre of an outline of [zones](../../../native/zones/README.md), section 4 of its rule: watersheds that do not overlap are the parts of one outline. It was run on two of unequal size and agrees with shapely.

## Taken as given

| Step | Why |
|---|---|
| The villages of a watershed (319) | [villages](../../../native/villages/README.md) and [report_indicators](../../../native/report_indicators/README.md) work on areas in common |
| Which column is which quantity, km to m, percent to millionths | reading of files |
| Text identifiers such as `12_177343` | a list that the caller has |
| The fortnights with their first day (292) | keys of the layer |
| Which records are deleted or rejected (331) | the database |

## Left out

| Part | Why |
|---|---|
| A score of exactly 0 drawn as 0.1 (323) | drawing |
| The share of farm land in the farm section (`village:1749-1763`) | the class of 8, and copied values |
| Colours of the two half conditions in the maps of 318 and 319 | the level in section 5 |
| Which names stand in the sentences on mixed settlements (329) | "there" in section 13 has them |
| Titles from names of classes (327) | words |
| Order of the stresses in a list (328) | words |

## What can be compared

- [runs/rule.py](runs/2/rule.py) has the rule in exact Python by the same author, and [runs/examples.py](runs/2/examples.py) the examples: 136 checks, no difference. The answers were worked out by hand first. This tests the examples and proves nothing. Not all refusals are in it.
- [runs/faults.py](runs/2/faults.py) runs CoRE Stack's own functions for 289, 292, 318 to 322, 324 to 331 on single cases, and [runs/covered.py](runs/2/covered.py) one for 323. All can be run here without Django: [runs/pull.py](runs/2/pull.py) takes a function by its name out of the file. The database of 325, 326 and 331 is a stand-in.
- Real layers of Chintamani, in `native/build`: works (289, 319), villages with people (318), rain by fortnight (292), outlines of watersheds and villages (325). [runs/real.py](runs/2/real.py) makes the figures in the rule from the first three. It has the works only counted, not joined.
- Not here: the village survey (321, 323, 324), distances to schools (322), any plan (325, 326, 329 to 331). A second program can be compared with the first only on made-up data there.
