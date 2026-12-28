# Trees, patches and fringes: what is covered, and what it is compared with

For revision `d5cdc25d` of CoRE Stack. Paths are below `computing/`.

## Covered

The numbers and ids were checked against the catalogue.

| No. | Entry | Lines | In [rule.md](rule.md) |
|---|---|---|---|
| 182 | glc-forest-nonforest | `forest_additionality/GEE_Manager.py:109-147`, `172-197` | section 3 |
| 206 | modal-tree-mask | `forest_fringe/forest_fringe_utils.py:40-48` | section 3, `vote` = `tree` |
| 207 | forest-fringe-ring | `forest_fringe/forest_fringe.py:157-195`, `forest_fringe_utils.py:85-87` | section 4 |
| 217 | large-tree-patch-classification | `tree_health/ltp_stp/generate_ltp_stp_local.py:239-241`, `367-420` | section 4 |
| 218 | tree-patch-change-code | `tree_health/ltp_stp/generate_ltp_stp_change_local.py:71-96` | section 4 |
| 209 | tree-in-shrubland-context | `tree_in_grassland/tree_in_grassland_utils.py:63-93` | section 5 |
| 212 | tree-masked-canopy-layers | `tree_health/gee/ccd.py:83-96`, `canopy_height.py:81-96`, `local/ccd_local.py:120-141`, `canopy_height_local.py:130-149` | section 6 |
| 213 | overall-tree-change-merge | `tree_health/gee/overall_change.py:149-183`, `local/overall_change_local.py:157-179`, `197-212` | section 6 |

**Neighbours that belong between these steps.** Three were counted as partly proved ([joins.csv](../joins.csv)). The rule has them, as little is needed:

| No. | Entry | Between |
|---|---|---|
| 215 | three-year-lulc-mode-with-middle-tie, `generate_ltp_stp_local.py:202-224` | land cover and 217 |
| 216 | snap-and-mode-resample-10-to-25m, `:273-328` | 215 and 217. The corner of the new grid is taken as given |
| 210 | context-temporal-mode, `tree_in_grassland_utils.py:114-121` | 209 and 211 |

Also between, and not in the rule: the most frequent land cover of three years that 211 reads (`tree_in_grassland.py:180-189`, the same calculation as 343); deforestation-change and afforestation-change, 110 and 111, proved, which feed 213; 183 and 185, which follow 182.

**By size** B is about 45 lines of plain Python in [runs/rule.py](runs/rule.py), C 25, A 30, D 12. C needs nothing of B but the grid.

## The same words elsewhere

- **Patches.** `native/zones` finds bodies of water by the same walk over neighbours, 4 or 8, with proofs that two pixels have one number exactly when there is a walk (`walk_one_number`, `one_number_walk`). There the least size is a number of pixels, and here an area. There a body ends at the area of interest, and here a patch that touches missing data can be of unknown size.
- **Scales to the ground.** `native/zones` has `kx` and `ky`, with Lean proofs for their bounds. Here they give `w` and `h`.
- **Nearest pixel.** `native/suitability/near.ml` has the distance between centres. The ring needs the one to the nearest point of a pixel.
- **Library.** `mode` fits the three years, with keys 1, 0, 2 for the middle one. `pairs` fits the change of patches, `codes` the GLC classes. `uses/tree_mask.ml` is an example of 206. `regrid/most.ml` counts centres and not parts of pixels, so it is another rule than 216.

## Taken as given

| Step | Why |
|---|---|
| Land cover of each year | a classifier, corrected by `native/land_cover_years` |
| Density, height and health change | models on satellite images, made outside this repository |
| `loss` and `gain` on the grid of the result | 110 and 111, then a move to 25 m. #950 says what that move loses |
| Area of a pixel | `native/ground` |
| Which pixels are in a watershed | `native/outline`. The rule needs no watershed: patches and circles are those of all land |

## Left out

- Files, names, lists of years and zones, and joining the maps of districts (`:447-506`).
- The area of the drawn ring. The rule has the area of its pixels.
- Moving density, height and the land cover to one grid when the grids do not fit. The local code votes by class there, Earth Engine takes the nearest pixel.
- Whether 1 ha, 50 m, 100 m and one half are right. The code gives no source for them.

## Data

Used: land cover of nine years and 114 watersheds of Chintamani (`native/build/zones/maps.npz`, `native/build/india/watersheds.json`). It has no data outside the tehsil. So the ring counts the tehsil border as an edge, and patches end there.

Missing, not downloaded. Sizes are our guesses for a tehsil:

| Data | Source | Size |
|---|---|---|
| Density, height, overall change, 25 m, with layers | GeoServer, `tree_overall_raster` and others | below 5 MB |
| Fringe and shrub layers | GeoServer, `forest_fringes`, `tree_in_grassland` | about 2 MB each |
| Change of patches | `projects/corestack-trees/assets/tree_characteristics/ltp_stp_change_2017_2024` | not known |

## Comparison with the project's own functions

`P` is a Python with rasterio, geopandas and shapely. Local functions ran on small files, those for Earth Engine on [our stand-in](runs/stand_in.py), which is a reading of the documentation and no check of Earth Engine. All maps are made up.

| Entry | Function | Pixels | Different |
|---|---|---|---|
| 215, 10 m | `get_lulc_mode` | 480,000 | 0 |
| 216 with 215 | `get_lulc_mode`, `resample_tiff` | 76,800 | 0 apart from 512 pixels with a tie, which were not compared |
| 217 | `generate_district_tiff`, 10 m and 25 m | 184,444 tree pixels | 0 |
| 218 | `generate_ltp_stp_change_local` | 90,000 | 0, with 8 written as 255 |
| 213 | `_build_overall_change_raster` without gaps in loss and gain; `mask_raster` with gaps, `gaps` = `none` | 90,000 each | 0 |
| 212 | `_clip_and_mask_ccd`, `_clip_and_mask_ch` | 40,000 | 0 apart from 198 ties |
| 212 | the two tasks for Earth Engine | 90,000 each | 0 |
| 206 | `load_tree_mode` | 72,213 with three known years | 0. With gaps 218 of 17,787, all with one known year |
| 207 | `make_fringe` on each large patch, pixel sizes of 22 to 31 m | 60,750 | 0 |
| 209 | `tree_context_all`, more than 200 m from the border of the tile | 35,280 | 0 |
| 210 | the mode of the stand-in, so no check | 3,600 | 0 |
| 182 | `create_forest_cover_map` | 90,000 | 0 apart from the fill value 0 |

These use the arguments of the code. `vote` = `tree` on 25 m, `join` = 4, `open`, `name`, `middle` and `clash` = `open` have examples only. For patches, ring and context the fast form in `rule.py` agrees with a plain one that follows the words, on 120 random maps with gaps, all four of `join` and `outside`.

## Files

| File | What it does |
|---|---|
| `rule.py` | the rule in Python. **The author of the second program should not open it** |
| `examples.py` | the examples, and plain against fast |
| `P project_local.py`, `P project_ee.py` | the table above |
| `P faults.py` | the runs behind [faults.md](faults.md) |
| `chintamani.py` | the figures of Chintamani, with `.tools/venv/bin/python` |
| `fit.py` | the results as input of the areas of classes |
| `common.py`, `stand_in.py` | loading the code, and the stand-in |

## Not checked

Earth Engine itself: its grid for a scale of 30 m, the circle in metres, its mode at a tie, and which stored copy of an image it reads. No published fringe, shrub or tree layer has been compared. The rule has not been run on real density, height or health data. What the rule refuses is in words only.
