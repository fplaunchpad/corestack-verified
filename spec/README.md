# A specification library for environmental calculations

An early Lean library of reusable definitions for calculations like those in CoRE Stack. It needs Lean 4.33.1 and nothing else.

```sh
lake build
python check.py BACKEND_GIT RAIN.json WORKDIR
```

| Module | Gives |
|---|---|
| [Missing](Envspec/Missing.lean) | sums that are missing when a reading is, zero filling as an explicit step, means with their count |
| [Time](Envspec/Time.lean) | day windows with stated ends, window sums, running totals, July to June years |
| [Classes](Envspec/Classes.lean) | levels from ordered cuts, with equality stated for each cut and a stated level for missing values |
| [Runs](Envspec/Runs.lean) | longest run of marked days or weeks |
| [Quotient](Envspec/Quotient.lean) | comparing quotients |
| [Exp](Envspec/Exp.lean) | exponentials as a parameter with four stated facts, and a rational one that runs |
| [Runoff](Envspec/Runoff.lean) | daily curve number runoff, from Missing and Time |
| [Drought](Envspec/Drought.lean) | weekly drought classes in CoRE Stack's reading of the 2020 manual, from all four |
| [DroughtManual](Envspec/DroughtManual.lean) | the drought rules as the manual prints them, and where Drought differs |
| [Area](Envspec/Area.lean) | area of the pixels of a zone that meet a condition, hectares, shares |
| [Cropping](Envspec/Cropping.lean) | cropping intensity over a fixed period, from Area |
| [Water](Envspec/Water.lean) | surface water by season, from Area, Time and Missing |
| [Calendar](Envspec/Calendar.lean) | consecutive blocks of days, leap years, months, dates as day numbers, from Time |
| [Weeks](Envspec/Weeks.lean) | the 52 standard weeks, four-week windows, the windows of a drought season, from Calendar and Drought |
| [Curve](Envspec/Curve.lean) | curve numbers and retentions from land cover, soil and slope, from Exp, Runoff and Water |
| [WholeRunoff](Envspec/WholeRunoff.lean) | runoff in whole micrometres, as in `native/runoff`, and how far it is from the exact definition, from Curve |
| [RetentionTable](Envspec/RetentionTable.lean) | the table of retentions that `native/runoff` uses, and its error |
| [VoxRunoff](Envspec/VoxRunoff.lean), [VoxTable](Envspec/VoxTable.lean) | the Vox specification and table of `native/runoff`, written by [vox2lean.py](../native/lean/vox2lean.py), with 63-bit integers from [Int63](Envspec/Int63.lean) |
| [VoxLink](Envspec/VoxLink.lean), [VoxLookup](Envspec/VoxLookup.lean) | proofs that these are the runoff definition and the table. [equations](../equations/README.md) goes on to the printed equation |
| [CropFigures](Envspec/CropFigures.lean) | the figures of `native/crops` as areas of pixels, from Cropping |
| [Balance](Envspec/Balance.lean) | the periods, sums and storage of `native/balance`, from Missing and Time |
| [Change](Envspec/Change.lean) | change of land cover between two periods of three years, for six themes: the rule in words and in numbers, and which sensible laws fail, from Area and ClassArea |
| [Terrain](Envspec/Terrain.lean) | labels of terrain, and of land cover on plains and slopes, by the nearest centre: the rule in words and in numbers, when rounding cannot change a label, and which sensible laws fail, from Change, Area and CropFigures |
| [WeeklyDrought](Envspec/WeeklyDrought.lean) | the whole-number rules of `native/drought` equal those of Drought |
| [FirstDays](Envspec/FirstDays.lean) | runoff of 1 to 5 July from two yearly records, from Runoff and Calendar |

A reader can check a definition without reading a proof. `Window.previous 5` and `Window.throughToday 4` are different values, and a sum over a gap is missing unless the definition says zero.

[check.py](check.py) runs CoRE Stack's own GPU loop, with NumPy in place of CuPy, against the compiled reference. See [results.txt](results.txt).

[check_drought.py](check_drought.py) does the same for the local drought rules, on 20,000 random seasons. The labels agree except in 17 seasons, all with rain exactly 60% below normal, where floating point lands on the other side of the limit. With `--gee` it runs CoRE Stack's own Earth Engine functions on a table of made-up features.

Earth Engine and the local rules disagree on 3 of the 10 combinations of indicator levels. `classOf_mono` proves that worse indicators never give a milder class under the local rule. `classGEE_not_mono` shows that this fails for the Earth Engine rule. The Earth Engine trigger also reads a dry spell property that nothing sets.

[check_cropping.py](check_cropping.py) runs CoRE Stack's `generate_gee_asset` on Earth Engine, on made-up land cover maps of four small zones. `periods_not_comparable` shows that intensities over different periods cannot be compared. The Earth Engine pipeline breaks this when it extends a layer: old years keep the old "ever cropped" area. In the test, 6 of 15 values are wrong, all too high. The merge step is replaced by a simple equivalent in the test. Eight published layers show no sign of it.

[check_water.py](check_water.py) does the same for surface water, on made-up maps with three water bodies. CoRE Stack's Earth Engine code does not find the one that has water only in the last year, because its extent leaves that year out. `short_extent_misses_body` is the smallest such case. `kharif_share_of_year` proves that kharif's part of a year's water is always the whole of it, because every water class counts as kharif. In the published layer for Chintamani it is 100 per cent in all 132 watersheds.

[check_calendar.py](check_calendar.py) compares the calendar with the local drought code for every day of 2000 to 2030. Nothing differs, and the local calendar tests pass on the Lean calendar. It also runs the Earth Engine functions against a small Python stand-in for `ee`, without Earth Engine, and prints the dates they read. A "28-day" rainfall total there has 29 days (`closed_28_is_29`), and the 8-day ET images are taken as the 8 days before their date.

[check_curve.py](check_curve.py) compares curve numbers, retentions and the runoff of 1 to 5 July with the local code before and after `d339b68f`, and with the Earth Engine formulas. It evaluates those locally, so it does not use Earth Engine.

What the commit, its tests and the comments say was intended:

* The slope is a gradient in m/m, and a missing slope is flat. The code before the fix read landform labels as slopes.
* Soil code 0 and the codes 11 to 14 are group D. Plantation counts as trees.
* Water has retention 0, so all rain on it runs off. The test says this is provisional.
* The antecedent rain of 1 to 5 July includes 26 to 30 June, from the record of the year before. Without that record those days have no runoff.

We read the fixed code before writing the spec, so agreement with it is weak evidence. The local code after the fix agrees with the spec on every cover, soil and slope tried, once curve numbers below 30 are raised to 30 as the code does. No comment gives a reason for that limit. It affects dry ground, for all covers but crops, built-up land and water on soil A and for forest on soil B, and average ground only for forest on nearly flat soil A. For forest on soil A it can make dry and average ground the same (`floor_merges_classes`).

The proofs show that ground that is wetter, steeper or of a less permeable group never gives less runoff, for any exponential with the four facts. `number_cover` records an oddity of the table: bare ground gives less runoff than crops.

The Earth Engine code differs in five ways, besides its runoff formula and antecedent window:

* It takes the slope in degrees, so almost any land counts as steep (`slope_saturates`). This is very likely a fault: the local downloader turns degrees into a gradient for the same formula.
* It takes codes 11 to 13 as A to C, the group of drained land. This is a different but reasonable choice.
* It gives water, flooded vegetation and soil code 0 the number 0, which stands for a retention of -254 mm (`storage_zero`). For soil code 0 the local fix decided on D. For water the intent is open.
* It adds up 15 days of runoff for a period with 14 days of rain (`steps_back`). The extra day is the one before the period, so 30 June counts in the year from 1 July. This is very likely a fault.
* It has no least number of 30. Neither version gives a reason.

## Are these the intended definitions?

A past fix records what the team decided was right. [history.py](history.py) replays the runoff fix `d339b68f` of 11 December 2026 on a year of rain. The spec differs from the code before it on 1,262 of 1,265 runoff days over four soils, and from the code after it on none. The commit message and tests also state the formula, the limits 35 and 52.5 mm, and that the five days are those before the day.

This is weaker than it looks, because we wrote the spec after reading the fixed code. A fix made after the spec, or one we have not read, is a better test. The fix also changed soil groups, slope and land cover, which [check_curve.py](check_curve.py) covers.

Cropping intensity had a fix on 30 December 2025, `69a03e27`, which makes the "ever cropped" area start in 2017 whichever years are asked for. We read this fix before writing the spec. For a layer starting in 2019, the spec differs from the code before the fix on 9 of 9 values and from the code after it on none.

Surface water had two fixes that we read before writing the spec. `a0789d89` (16 May 2025) divides by the extent over all years: 15 of 30 percentages differ before it and none after. `a7fd8d0c` (12 November 2026) multiplies by the same extent: 750 of 750 areas differ before it and none after.

The local drought rules have had no fix. Their test table records one decision: two severe indicators and one normal give moderate. The manual, read literally, says normal.

## The drought manual as printed

[DroughtManual](Envspec/DroughtManual.lean) states the monsoon rules of the [manual](https://vedas.sac.gov.in/static/pdf/Drought%20Manual-2020.pdf), with table and page numbers, and the class rules for winter. We read the manual after writing Drought, which followed CoRE Stack's comments.

* The printed rule for the class can get milder when indicators get worse (`kharif_not_monotone`). VCI 50%, MAI 60% and 90% of the usual area sown is a moderate drought. With VCI 30% and MAI 40% it is normal (`worse_figures_milder_class`).
* CoRE Stack's local rule repairs this. It is the mildest rule that never gets milder with worse indicators and is never milder than the printed one (`classOf_least`). It differs from the printed rule in three cases (`classOf_eq_kharif_iff`): two severe and one normal, one severe with one moderate and one normal, and three severe.
* Two severe indicators and one normal could also be severe in a repaired rule (`repairs`). The manual's own winter rule for three indicators says severe, and does not have the fault (`rabi_monotone`).
* Two tables do not give every value one class. A VCI of 40% or 60% has two, and an MAI between 50% and 51% or 75% and 76% has none. The local rule takes the milder side each time. Elsewhere it agrees with the tables.
* The trigger from rain agrees with table 3.11, used with the rain deviation or the SPI (`trigger_eq`).
* The edition of [December 2016](https://ksndmc.org/Content/Documents/General/Revised%20Drought%20Management%20Manual-Dec%202016.pdf) (page 44) does not have the fault (`rule2016_monotone`). It gives moderate for two indicators in "'Moderate' or 'Severe' class", and severe only for three severe ones. The update of 2020 made severe easier to reach and lost "or severe" (`update_changes`). The local rule gives a moderate or severe class exactly when the 2016 rule does (`classOf_eq_2016_iff`).
* The Earth Engine rule follows the edition of 2016: its limits for MAI (25% and 50%), the two numbers of its limits for sown area (33.3% and 50%) and its test for severe are from there. But it counts only the moderate indicators, so it misses droughts of that edition (`classGEE_eq_2016_iff`). The limits of 2020 are 50% and 75%, and 75% and 85%. The older ones never give a worse level (`cutsGEE_le`).

[rules_compared.py](../reference/drought/rules_compared.py) puts the same inputs for Chintamani through each rule, 114 watersheds in 2017 to 2025 ([output](../reference/drought/rules_compared.txt)). The rain trigger is set off in 406 windows of four weeks.

* The local rule gives a moderate or severe class in 340 of them, the printed rule in 92. The most common case by far, 161 windows, is one severe, one moderate and one normal indicator, which is normal as printed.
* In weeks it is 1,264 against 347. 27 watershed seasons are drought years (more than 5 such weeks) with the local rule and 11 with the printed one.
* With its own limits the Earth Engine rule finds 542 such weeks. The 2016 rule with the same limits finds 1,064.
* The fault shows in real data. In 74 windows a watershed has a milder printed class than another in the same four weeks, though none of its three figures is better.
* In 2018, 2019 and 2025 the local rule finds 328 such weeks and the printed rule none.
* This is one tehsil. Two thirds of the local rule's weeks are in 2023 and 2024, and 26 of its 27 drought years are in 2023. The manual is meant for administrative units and a whole season, and these are watersheds and weeks. A reader of the manual may well take "moderate" to mean "at least moderate", which is the local rule.

Not stated: the shorter dry spells for light and sandy soils, the option to lower the class where more than 75% of the land is irrigated, the fourth group of indicators (reservoirs, groundwater, streams), and the check in the field. The definitions were typed in from the page images by hand, and nobody else has compared them with the manual yet.

## Plan

The [catalogue](../reference/catalogue/) sets the order.

1. Missing values and time.
2. Rules and classes: first match and ties are still to do.
3. Areas and zones, with units and zero denominators.
4. Reuse. Drought reused Missing and Time. Cropping intensity needed the new Area module. Surface water needed no new general module: it uses Area, the windows of Time and the mean of Missing. The part of Area on yearly maps came out of Cropping at this step.
5. Fast OCaml kernels checked with Vox and tested against the reference.

## Questions

* Can a small library keep independent implementations of a model faithful to one definition?
* How much of the second calculation comes from the library?
* Does it find faults that structured reading misses? One agent filling in a form about dates found two of the three runoff faults, without proofs. The rounding fault came from a condition that a proof needed.

## Related work

* [Cedar](https://arxiv.org/abs/2407.01688) tests production Rust against an executable Lean model. We use the same method for code that we did not write and that has no agreed definition.
* [Altuntas et al.](https://arxiv.org/abs/2510.13425) argue that formal methods are rare in climate modelling for lack of representations and tools made for it. They verify a bug fix in an ocean mixing scheme with CIVL.
* A [December 2026 preprint](https://www.preprints.org/manuscript/202612.0183) formalises a simplified Xinanjiang rainfall-runoff model in Lean and proves compiled networks equivalent to it. We have read only search summaries.
* [Monat, Fromherz and Merigoux](https://arxiv.org/abs/2403.08935) formalise date arithmetic and find ambiguities in the French housing benefits code. It is the closest in spirit to the time module.
* [Ricciotti and Cheney](https://arxiv.org/abs/2003.11331) formalise SQL with nulls.
* [Lean units](https://reservoir.lean-lang.org/@ecyrbe/lean-units) and [dimensional analysis](https://arxiv.org/abs/2509.13142) exist. We should reuse or follow them.
* [Sliding windows](https://www.isa-afp.org/entries/Sliding_Window_Algorithm.html) are verified in Isabelle for associative operators. Rounded addition is not associative.
* [Metamorphic tests](https://hess.copernicus.org/articles/28/2505/2024/) have been applied to hydrological models.

A first search found no verified raster or map algebra library. It was not a systematic review.

## Limits

* The proofs are about exact numbers. Only the comparison covers floating point.
* The runoff definition follows CoRE Stack's own documentation. A hydrologist has not reviewed it.
* The curve number table and formulas are those in the code. From memory, not from a source we opened: most rows match the SCS tables for woods, pasture and crops in good condition, the row for bare ground matches pasture in fair condition, and the slope formula is the one in the SWAT manual.
* The proofs about curve numbers hold for the exponential only as far as `Growth` describes it. The comparison covers its value.
* The drought reference takes the onset week, SPI and the three indicators as inputs. It does not compute them.
* The class of a water pixel assumes that late water was there all year (`late_water_counts_early`). We specify the class from its months but compare only the areas.
* Areas are plain numbers. There is no raster or unit type yet, and pixels cut by the edge of a zone are not modelled.
