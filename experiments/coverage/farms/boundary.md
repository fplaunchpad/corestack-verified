# Farms, their crops and their droughts: what is covered

For revision `d5cdc25d` of CoRE Stack. Paths are below `computing/farm_boundaries/` unless said.

## Two rules

[rule_1.md](rule_1.md) is about outlines, records and dates. [rule_2.md](rule_2.md) goes from the maps of the zones to the droughts of a farm. They share nothing but the mark for missing. Each is meant for one proof.

| No. | Entry | Lines | In the rule | Compared with the code |
|---|---|---|---|---|
| 243 | tehsil-gap-closing | `tehsil_boundary.py:67-90` | 1, section 2 | in area, Chintamani |
| 244 | farm-duplicate-resolution | `convert.py:213-246`, used again at `et_intersection.py:284` | 1, section 3 | yes |
| 251 | crop-prediction-year-assignment | `et_intersection.py:937-1005` | 1, section 4 | yes, through 252 |
| 252 | farm-crop-per-year | `et_intersection.py:1008-1100` | 1, section 5 | yes |
| 156 | ndvi-series-yearly-windows | `computing/misc/ndvi_time_series.py:278-370`, dates in `hls_interpolated_ndvi.py` | 1, section 6 | yes, and with a published layer |
| 247 | mosaic-aet-pet-zones | `et_intersection.py:385-456` | 2, section 2 | on small maps, for the faults |
| 248 | crop-intensity-aet-correction | `et_intersection.py:766-787` | 2, section 3 | yes |
| 249 | moisture-adequacy-index | `et_intersection.py:805-844` | 2, section 4 | yes |
| 253 | kharif-drought-return-period-and-intensity | `et_intersection.py:1338-1401` | 2, section 5 | yes |
| 254 | kharif-drought-type | `et_intersection.py:1403-1426` | 2, section 6 | yes |

**Entry 156** has no link to the farms but its dates. It is short and is kept in rule 1. It can go to another group without a change.

**If a rule has to be smaller.** From rule 1 leave out section 2: it is geometry, and the rest is records and dates.

## Proved already, and not written again

| Entry | Where | What is left here |
|---|---|---|
| 245, zones of a tehsil | `native/overlaps`, section 10 of its rule | nothing. Its order is the input of section 2 in rule 2 |
| 246, mean of a map over a farm | `native/overlaps`, section 11 | nothing. It gives AET and PET in the units of rule 2 |
| 250, cropping intensity | `native/overlaps`, section 12 | nothing. It gives `x` in the units of rule 2 |
| 251 | `native/library/uses/prediction_year.ml` | an example of the library without a rule in words and without reviews. New: `shift`, and years before 1970 and to 2099 |
| 249, 253 | `native/water_use`: MAI, return period and intensity of a **pixel** | other arguments: a farm, the corrected AET, two limits, the word for no drought. A pixel gives no types, so 254 is new |
| 147, window of a crop year | `native/zones` | other windows than those of 156 |
| none of these | `native/drought`, `native/hazards` | labels of weeks of a watershed, and scores of a forest. Other questions |

## Taken as given

| Step | Why |
|---|---|
| Outlines of fields, crops, periods and how sure they are | models of Google, read from a service |
| AET and PET of 30 m | a trained model and weather products (entries 38 to 47) |
| Land cover | a trained classifier |
| Numbers for texts: farms, crops | a number for each text, by whoever reads the files. The code takes blanks off crops and puts them in capitals. It takes them off the number of a farm in only one of two places |
| Repair of a shape that crosses itself | `make_valid`, a library |

## Left out

- Cutting the farms to the tehsil, and the area of the part inside. With an outline instead of points as the answer of section 2 this could be joined to `native/overlaps`.
- `aet_annual` from a raster with fewer than 13 bands: a mean of months. All rasters that the code makes have 13.
- Fields without a monthly map, the writing of the parquet files, and the tiles.
- The values of the NDVI series: images in Earth Engine.

## The project's own code, run here

`P` is a Python with rasterio 1.5.2, geopandas, shapely 2.2 and pandas 3.1. All input is made up unless said. Nothing was asked of a server.

| File | What it does |
|---|---|
| `runs/rule.py` | the rules in Python, without the checks of ranges. **The author of the second program should not open it** |
| `python3 -B runs/examples.py` | the examples of both rules without the refusals, 90 checks |
| `runs/project.py` | loads the project's code, with empty modules for what is not installed |
| `P runs/compare.py` | the rules beside the code, 12 s |
| `P runs/faults.py` | the runs behind [faults.md](faults.md) |

| | Compared | Different |
|---|---|---|
| Gaps closed, 114 watersheds of Chintamani, in Shapely | 14.0 m² by the code | the rule has these and 0.76 m² more |
| A point in the closed outline, exact, beside the same set in Shapely | 1,760 points | 0. This checks our program and not the code |
| Duplicates | 1,500 lists | 0 |
| Crop of a farm and year, with crops and dates | 2,123 lines | 0 |
| Windows of NDVI | 300 | 0 |
| Dates of the published series of Chintamani | 209 | all 14 days apart, as in the rule |
| Corrected months | 432,000 | 264, by 1 unit: halves |
| Corrected years | 36,000 | 31,284, by at most 129 units, 0.013 mm: the code adds rounded months |
| MAI of months | 432,000 | 19,529, by 1 unit: the code divides rounded numbers |
| MAI of the year | 36,000 | 0 |
| MAI of the season | 36,000 | 4,493, by 1 unit |
| Return period of 4,000 farms: all, moderate, severe | 12,000 | 1,516, 15 and 0, all by 0.01: 9 years with 8 droughts |
| Intensity: all, moderate, severe | 12,000 | 367, 607 and 419, by 1 unit |

This is with the arguments of the code: `mixed`, `rounded`, `skip`, `band`, `need` 1, `dry` 1, `mode`. For the return period and the intensity the rule had the MAI of its own section 4.

**Not compared,** as the code does not have them: `shift` other than 0, `sure`, `drop`, `cut` = 0 beside 1, `zero`, `pixel`, `only`, `raw`, `exact`, `empty`, `scale`, `corrected`, `worst`, and `need` or `dry` above 1. Section 2 of rule 2 cannot agree in general because of fault 1.

## Data that is missing, not downloaded

The farms of a tehsil with their crops, and the AET and PET of a zone. They are on the server only. With them one could see how often a farm has two predictions in a year, whether other features share the number of a field, whether records come without a number, and what the files say about -9999.
