# Rain, fire, wind and drought in a forest: what is covered

For revision `d5cdc25d` of CoRE Stack. Paths are below `computing/hazards/` unless said. All numbers were checked against the ids of the catalogue.

## Covered

| No. | Entry | Lines | In [rule.md](rule.md) |
|---|---|---|---|
| 164 | p-minus-pet | `generate_spei/generate_ppet_multiband.py:126-182` | section 7 |
| 169 | baseline-zscore | `rainfall_sensitivity/export_rainfall_index.py:159-174`, `forestfire_sensitivity/export_fire_index.py:170-186` | step 1, `way` 0 |
| 172 | tree-mask-temporal-correction | `hybrid_tree_mask.py:195-210` | step 2 |
| 173 | contiguous-forest-period | `hybrid_tree_mask.py:213-236` | step 3 |
| 176 | normal-year-kndvi-baseline | `rainfall_sensitivity/rainfall_resistance_resilience.py:237-255` and the same place in the fire, wind and drought files | step 4 |
| 177 | hazard-event-year-selection | `rainfall_resistance_resilience.py:261-277`, and as above | steps 1 and 5 |
| 178 | signed-resistance-resilience | `279-298`, and as above | step 6 |
| 179 | resistance-resilience-classes | `334-356`, and as above | step 6 |
| 180 | mean-hazard-class | `359-378`, and as above | step 7 |
| 181 | hazard-class-area-per-watershed-year | `hazard_class_area_local.py:193-278`, `432-447` | step 8 |
| 204 | multi-year-fire-images | `computing/forest_fire/forest_fire_utils.py:33-53` | section 8 |

The four hazards share one rule with four sets of arguments, so 176 to 180 are covered for all four.

## Neighbours in the same files

| No. | Entry | Where it belongs | |
|---|---|---|---|
| 162, 163 | monthly-rainfall-total, monthly-pet-total | before 164 | outside. 163 has a fault (4) |
| 165 | spei-1-3-12 | between 164 and step 1 for drought | outside, a library of statistics in R |
| 166, 167 | heavy-rain-threshold-p95, annual-heavy-rain-metrics | before 169, rain | outside. 167 is a sum over days and could be added |
| 168 | annual-fire-radiative-power-metrics | before 169 and 204, fire | outside, also a sum over days |
| 170 | annual-high-wind-metrics | before step 1 for wind | outside |
| 171 | agricultural-year-tree-vote | right before 172 | marked outside, but it is a vote on three maps and can be proved from the maps |
| 174, 175 | oli-to-etm-harmonisation, annual-median-kndvi | before 176 | outside, satellite images |
| 205 | fire-metrics-per-watershed | after 204 | partly proved |

So 164 does not touch 176 to 180 directly: SPEI stands between them. And 204 is a branch of its own.

## Taken as given

| Step | Why |
|---|---|
| Rain, fire, wind, SPEI and kNDVI of a year; the votes for trees | satellite and weather products, the neighbours above |
| Moving PET to the grid of the rain (mean of the cells) | a shared gap of the plan. Here PET is given on that grid |
| Moving z, wind and SPEI from the larger cells of the source to 30 m | Earth Engine interpolates between four cells. What it gives next to a cell without data we do not know |
| Which pixels are in a watershed, and their areas | shared gaps of the plan. The local code uses a sphere, [#155](https://github.com/fplaunchpad/core-stack-backend/issues/155) |
| Checks of the code on assets, bands and years that are not over | no calculation |

**If it has to be smaller**, leave out section 8 and section 7. They share nothing with the rest.

## Against the source

From memory. We could read neither paper here.

| | |
|---|---|
| Resistance = baseline / \|event - baseline\|, resilience = \|event - baseline\| / \|next - baseline\| | Isbell and others, Nature 2015, for the productivity of grassland. The same but for the sign |
| Baseline from normal years only | the same. There a year is normal by the climate index alone, from the 25th to the 75th percentile, as far as we remember. Here one standard deviation |
| Events | there both dry and wet, moderate and extreme. Here only the bad side |
| The floor of 10⁻⁶, the classes at 95% and 105%, the mean of classes | not from there |
| kNDVI = tanh(NDVI²) | Camps-Valls and others, Science Advances 2021, for one choice of the width. Given here |
| One number for the year | there the yearly production, which a drought in summer has gone through. Here the median from July to June, which a fire in March has mostly not (fault 1) |

## Data

None was used. All pixels are made up. Not here and not downloaded: the assets with the results are on Earth Engine, below `projects/corestack-trees/assets/hazards/`, and the four maps of India with 42 bands are on CoRE Stack's server, by the comments in the code. A cut of Chintamani would be about 1 MB for each (our estimate). They have classes only. To check them, one needs also the index, the trees and the kNDVI of the same pixels.

## The project's own code, run here

`PY` is `.tools/venv/bin/python`, `P` a Python with rasterio, geopandas and shapely.

| File | What it does |
|---|---|
| `runs/rule.py` | the rule in Python. **The author of the second program should not open it** |
| `python3 runs/examples.py` | the examples of the rule, each checked |
| `runs/project.py` | loads the project's hazard code on the stand-in for Earth Engine of [evapotranspiration](../evapotranspiration/runs/stand_in.py), with what it lacks |
| `PY runs/compare.py` | trees, indices, all four hazards to 2024 and to 2021, 48,000 pixels |
| `P runs/compare_local.py` | areas and rain minus PET, on map files |
| `PY runs/faults.py` | the runs behind [faults.md](faults.md) |

| | Compared | Different |
|---|---|---|
| z of rain and fire | 504,000 | 0, to the rounding |
| Forest period | 48,000 | 0 |
| Resistance, resilience, both classes | 56,513 events | 0 |
| Years without a score | 854,083 | 0 |
| Events without a next year | 16,259 | 0, no class in both |
| Events without a value for the year, or without baseline | 9,145 | **all**: the code gives class 1, the rule none |
| Mean classes, pixels without such an event | 41,471 | 0 |
| Mean classes, pixels with one | 6,529 | **4,460**, from the row before the last |
| Fire figures | 12,000 | 0 |
| Areas | 5,400 figures, 51,488 ha | 0 |
| Rain minus PET | 15,000 months | 0, to 0.06 µm |

A wrong limit, a shorter window, a swapped class or a mean rounded down in `rule.py` is seen by `compare.py`: six such changes were tried, and all were seen, two of them as a crash.

**Not compared:** values exactly at a limit (the code uses floating point, the rule whole numbers); `spread` 1, `fill` 1, `latest` 1, `least` above 1 and `blank` 0, which the code does not have; `always` 0 for wind and drought; areas by state. **Not run:** Earth Engine itself, the R code, the interpolation, any published map. `project.py` is our reading of Earth Engine: `where` changes nothing if the test has no data, division by 0 gives 0, the standard deviation divides by n.
