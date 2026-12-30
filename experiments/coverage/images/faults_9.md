# The chains: what was run, and what looks wrong in CoRE Stack

For [rule_9.md](rule_9.md) and [rule_10.md](rule_10.md). CoRE Stack at revision `800ff992`. Read and run on 30 December 2026. Earth Engine was asked only for the slope of 87, to read, and nothing was posted.

## 1. What was run

| Script | What | Result |
|---|---|---|
| [examples.py](runs/9/examples.py) | the examples of both rules with [rule.py](runs/9/rule.py) | 128, 0 different |
| [check_code.py](runs/9/check_code.py) | 57: the project's `gamma_fit`, `spi`, `to_int16` and `cell_mean` on 400 made-up areas of 1 to 4 cells | the hundredths of every cell are the same. The same 26 areas have no mean. The means differ by at most 0.0005, which is the rounding of the answer that was asked for |
| | 155: the project's `_generate_data` and `_generate_ndvi`, July 2017 to June 2026, with stand-ins for Earth Engine | nine windows. 235 of 235 dates have the map of the rule |
| [rounding.py](runs/9/rounding.py) | how often rounding each step to a unit changes the answer, on made-up numbers | of 1,000 each: median 119, mean 119, kernel 104, index of means 718, all in millionths; 36 in thousandths of a mm, with each image in tenths: 984. 93: 0 classes of 60 |
| [slope_9a.py](runs/9/slope_9a.py) to [slope_9d.py](runs/9/slope_9d.py) | 87: heights and slopes of Earth Engine at 1,255 cells of the model, at 3,844 output pixels, and in made-up cases | rule_10.md, section 4. The exact test decides all cells as Earth Engine does |

`check_code.py` takes the path of a copy of CoRE Stack as its argument. All other statements on the code come from reading it. Not run: every function of the project that works on images in Earth Engine. Of 87 the calls were written again.

These checks are by the author of the rule, so a wrong reading of the code can be in the rule and in the program alike. One was found while writing: a first draft said that the NDMI is always that of a year.

## 2. Not known yet

**The NDMI around water bodies is of four months in one file and of a year in another.** `get_lulc_asset_from_year` gives 1 July to 30 October as the dates for the images (`water_rejuventation.py:319-328`), and both callers in that file use them (`:391-398`, `:553-563`). `zoi4.py:60-61` and `:75-79` take 1 July to 30 June, and give them to the same `calculate_elevation` and `compute_metrics`. So the property `100m_NDMI`, for example, can mean two things. From reading, not run. It may be meant, so it is a question to the team and no fault yet. No issue was found with the words NDMI, zone of influence, or July and October.

**The last day is left out** in both, as `filterDate` does not take the end date: 30 October and 30 June. The effect is at most one image.

## 3. Known, met again

| What | Entry | Issue |
|---|---|---|
| Clouds stay in Landsat, bit 4 for bit 3 | 81, 227, 93 | [#63](https://github.com/fplaunchpad/core-stack-backend/issues/63) |
| `Fmask` of HLS is not read | 81, 155 | [#301](https://github.com/fplaunchpad/core-stack-backend/issues/301) |
| `QA60` is empty from 2022 to 2024 | 81, 227, 93, 87 | [#915](https://github.com/fplaunchpad/core-stack-backend/issues/915) |
| Offsets for another unit | 81, 227, 93 | [#182](https://github.com/fplaunchpad/core-stack-backend/issues/182) |
| The line between sensors goes the wrong way | 175 | [#190](https://github.com/fplaunchpad/core-stack-backend/issues/190) |
| The last date of a year has no image | 155 | [#1029](https://github.com/fplaunchpad/core-stack-backend/issues/1029) |
| Weather of whole degrees | 35 | [#1034](https://github.com/fplaunchpad/core-stack-backend/issues/1034) |
| Unscaled numbers in the features; clouds | 35 | [#794](https://github.com/fplaunchpad/core-stack-backend/issues/794), [#51](https://github.com/fplaunchpad/core-stack-backend/issues/51) |
| The comment says 20 degrees, the code 30 | 87 | [#919](https://github.com/fplaunchpad/core-stack-backend/issues/919) |
| The SPI is compared in hundredths | 57 | [#210](https://github.com/fplaunchpad/core-stack-backend/issues/210) |

To #210 one thing can be added: a comment in `mws.py:419-422` says that the SPI of an area is stored "as computed, not rounded". It is a mean of cells that were rounded to hundredths before.
