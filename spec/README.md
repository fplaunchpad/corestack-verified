# A specification library for environmental calculations

An early Lean library of reusable definitions for calculations like those in CoRE Stack. It needs Lean 4.32.2 and nothing else.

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
| [Runoff](Envspec/Runoff.lean) | daily curve number runoff, from Missing and Time |
| [Drought](Envspec/Drought.lean) | weekly drought classes by the 2020 manual, from all four |
| [Area](Envspec/Area.lean) | area of the pixels of a zone that meet a condition, hectares, shares |
| [Cropping](Envspec/Cropping.lean) | cropping intensity over a fixed period, from Area |

A reader can check a definition without reading a proof. `Window.previous 5` and `Window.throughToday 4` are different values, and a sum over a gap is missing unless the definition says zero.

[check.py](check.py) runs CoRE Stack's own GPU loop, with NumPy in place of CuPy, against the compiled reference. See [results.txt](results.txt).

[check_drought.py](check_drought.py) does the same for the local drought rules, on 20,000 random seasons. The labels agree except in 17 seasons, all with rain exactly 60% below normal, where floating point lands on the other side of the limit. With `--gee` it runs CoRE Stack's own Earth Engine functions on a table of made-up features.

Earth Engine and the local rules disagree on 3 of the 10 combinations of indicator levels. `classOf_mono` proves that worse indicators never give a milder class under the local rule. `classGEE_not_mono` shows that this fails for the Earth Engine rule. The Earth Engine trigger also reads a dry spell property that nothing sets.

[check_cropping.py](check_cropping.py) runs CoRE Stack's `generate_gee_asset` on Earth Engine, on made-up land cover maps of four small zones. `periods_not_comparable` shows that intensities over different periods cannot be compared. The Earth Engine pipeline breaks this when it extends a layer: old years keep the old "ever cropped" area. In the test, 6 of 15 values are wrong, all too high. The merge step is replaced by a simple equivalent in the test. Eight published layers show no sign of it.

## Are these the intended definitions?

A past fix records what the team decided was right. [history.py](history.py) replays the runoff fix `d339b68f` of 11 December 2026 on a year of rain. The spec differs from the code before it on 1,262 of 1,265 runoff days over four soils, and from the code after it on none. The commit message and tests also state the formula, the limits 35 and 52.5 mm, and that the five days are those before the day.

This is weaker than it looks, because we wrote the spec after reading the fixed code. A fix made after the spec, or one we have not read, is a better test. The fix also changed soil groups, slope and land cover, which the spec takes as inputs and cannot check.

Cropping intensity had a fix on 30 December 2025, `69a03e27`, which makes the "ever cropped" area start in 2017 whichever years are asked for. We read this fix before writing the spec. For a layer starting in 2019, the spec differs from the code before the fix on 9 of 9 values and from the code after it on none.

The local drought rules have had no fix. Their test table records one decision that the manual leaves open: two severe indicators and one normal give moderate.

## Plan

The [catalogue](../reference/catalogue/) sets the order.

1. Missing values and time.
2. Rules and classes: first match and ties are still to do.
3. Areas and zones, with units and zero denominators.
4. Reuse. Drought reused Missing and Time. Cropping intensity needed the new Area module and reused only the treatment of missing values and the parser. The next calculation should be one that needs both areas and time.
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
* The drought reference takes the onset week, SPI and the three indicators as inputs. It does not compute them. We have read the 2020 manual only through CoRE Stack's comments.
* Areas are plain numbers. There is no raster or unit type yet, and pixels cut by the edge of a zone are not modelled.
