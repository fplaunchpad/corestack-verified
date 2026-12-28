# Evapotranspiration, rain and wells: what is covered

For revision `d5cdc25d` of CoRE Stack.

**Two pipelines.** Rain, runoff and ET of a watershed feed the balance, and the balance feeds the wells: [rule_1.md](rule_1.md), 7 entries. The maps of 30 m take Landsat, MODIS and GLDAS, and feed one another: AET and PET to MAI to RWDI and CWSI, AET and GPP to WUE: [rule_2.md](rule_2.md), 9 entries. Nothing goes from one to the other. They even use different ET.

## Covered

| No. | Catalogue entry | Lines | Step | Left out |
|---|---|---|---|---|
| 1 | hourly-to-daily-rainfall | `hydrology_gpu/downloads/rainfall.py:225-254` | 1.1 | the request to Earth Engine |
| 15 | rainfall-completeness-check | `hydrology_gpu/rainfall_archive.py:46-96` | 1.2 | an archive that cannot be read, `lead_in_available` |
| 17 | daily-zonal-mean-timeseries | `hydrology_gpu/algorithms/tiled_timeseries.py:21-42`, `143-150`, `238-262`, `mws/generate_hydrology_local.py:405-434` | 1.3 | `timeseries.py:102-118`, used for a single tehsil: a missing pixel makes the mean missing there |
| 4 | et-monthly-and-daily-to-period | `mws/generate_hydrology_local.py:891-912`, `1029-1132`, `1155-1182`, `1280-1347` | 1.4 | the Earth Engine form, `mws/evapotranspiration.py:308-408`, which counts 13 of 14 days (issue 46) |
| 5 | zonal-mean-centre-then-touched | `mws/generate_hydrology_local.py:862-888` | 1.4 | |
| 27 | well-depth-change | `mws/generate_hydrology_local.py:1503-1518` | 1.6 | `mws/well_depth.py:148-165` divides in the same way by another yield (issue 272) |
| 28 | five-year-net-well-depth | `mws/generate_hydrology_local.py:1527-1544` | 1.7 | `mws/net_value.py:66-86`, the same sum without a rule for a missing year |
| 40 | crop-month-index | `et_downscale/helper.py:40-47` | 2, part 1 | |
| 38 | annual-total-from-daily-rates | `et_downscale/helper.py:101-124` | 2.1 | |
| 39 | annual-mean-of-months | `et_downscale/helper.py:127-140` | 2.7 | |
| 42 | biome-parameter-lookup | `et_downscale/gpp.py:25-43`, `104-131` | 2.2 | |
| 41 | gpp-light-use-efficiency | `et_downscale/gpp.py:214-260` | 2.3 | |
| 44 | moisture-adequacy-30m | `et_downscale/mai.py:59-68`, `helper.py:205-216` | 2.4 | |
| 45 | relative-water-deficit | `et_downscale/rwdi.py:49-63` | 2.5 | |
| 46 | water-use-efficiency | `et_downscale/wue.py:72-80` | 2.6 | |
| 47 | drought-return-period-and-intensity | `et_downscale/cwsi.py:83-158` | 2.8 | |

Pipeline 2 also has the fill of gaps (37, `helper.py:385-441`, `461-493`), because it stands between these entries. The balance (20) is in pipeline 1 for the same reason. Fortnights (2) are proved, and step 1.4 takes any period.

## Taken as given

| Step | Why |
|---|---|
| Runoff of a pixel | the first pipeline |
| Which rain cell a pixel has, which pixels and cells are in a watershed | shared gaps of the plan. GDAL's "touched" can differ at a corner from the words here |
| Yield and its known share | catalogue entry 24 |
| Fill of the ET rasters | `hydrology_gpu/et_download.py`, entry 6 |
| AET, PET, NDVI, weather of a month | satellite and weather products, a trained forest, means over images |
| The constants of the GPP | from the code, compared with the source from memory only |

## Data

Used, in `native/build`: `pipelines/B/mws_layers.deltaG_well_depth_chik_ballapur_chintamani.json`, the published annual water of 114 watersheds, 8 years. It has no missing value. All other input is made up.

Not here and not downloaded. Sizes are our estimates:

| Data | Source | Size |
|---|---|---|
| Monthly ET, 2017 to 2025, India | NASA GES DISC, FLDAS_NOAH01_C_GL_M, 0.1 degree. Needs an Earthdata login | about 100 months, some MB each as downloaded, 1 MB for India |
| Daily ET north of 21 degrees, one year | NASA GES DISC, FLDAS Central Asia, 0.01 degree | 365 files, some GB |
| Hourly rain, one year, Chintamani | Earth Engine, `JAXA/GPM_L3/GSMaP/v6/operational` | 8,760 images of about 50 cells, below 5 MB |
| AET, PET, GPP, MAI of some 100 pixels, 3 years | Earth Engine, Landsat 8, `MODIS/061/MOD16A2GF`, `MODIS/061/MCD12Q1`, `NASA/GLDAS/V021/NOAH/G025/T3H` | below 1 MB as a table |

## The project's own code, run here

All in [runs](runs). `P` is a Python with rasterio, geopandas and shapely.

| File | What it does |
|---|---|
| `rule_1.py`, `rule_2.py` | the rules in Python. **The author of the second program should not open them** |
| `examples_1.py`, `examples_2.py` | the examples, and 64-bit GPP against 50 digits |
| `P run_1.py` | the archive check, the daily means, `_calculate_period_et` and its form with stored sums on real GeoTIFFs, well depth and nets, all of the project, with stand-ins for Django, CuPy, xarray and zarr |
| `stand_in.py`, `run_2.py` | `build_gpp_stack`, MAI, RWDI, WUE, annual bands and `build_cwsi_image` of the project, on a stand-in for Earth Engine. Run with `.tools/venv/bin/python` |
| `P faults_1.py`, `faults_2.py` | the runs behind [faults.md](faults.md) |

What came out, with the arguments of the code:

| | Compared | Largest difference |
|---|---|---|
| Archive | 4,000 made-up archives | none |
| Daily mean, two tiles | 1,748 | 0.51 µm |
| ET of a period | 528 figures, both forms of the code | 0.95 µm, and both refuse the same 6 runs |
| Well depth and net | 3,000 | 3 µm or less |
| Published layer | 912 years, 456 nets | 1.4 µm in the change, 70 in the well depth, 194 in the net: from rounding P, Q and E to a µm |
| Maps of 30 m | 94,200 figures of 300 pixels in 6 years | missing in the same places. GPP 9 millionths, MAI 1.9, others below 2, WUE 0.007%: 32-bit numbers |

Only the examples try the arguments that differ from the code, and `each` is not in the Python.

Not run: Earth Engine itself, the download of the rain (issue 91 has a run), the GPU, the annual layer from end to end. `stand_in.py` is our reading of Earth Engine.
