# Inputs of the pipeline for Chintamani

Real inputs for the stages in [native/STAGES.md](../../native/STAGES.md), for the 114 watersheds of the published layer. The scripts write to `native/build/inputs/`, which Git ignores. `manifest.json` there gives the shape, axes, unit and SHA-256 of every array, and `watersheds` gives the order (sorted by uid). [inputs.sha256](inputs.sha256) has the hashes of this run.

```sh
export CORESTACK_KEY=/path/to/key.json     # used by path only
python rain.py; python land.py; python fetch_drought.py; python published.py
python drought.py; python finish.py        # these two ask no server
```

Needs numpy, scipy, shapely, geopandas and earthengine-api, and the maps from `native/get-india.sh`. Earth Engine is only read, with interactive requests. Answers are kept in `raw/`, so a second run asks for nothing twice.

## Water balance

| Array | From | Meaning |
|---|---|---|
| `rain_day` | JAXA GSMaP v6 operational, hourly | Rain of each UTC day from 26 June 2017 to 30 June 2026, mean over the 0.1 degree cells of the watershed. -1 for a day with fewer than 24 hourly images. |
| `unit_start`, `unit_kind`, `unit_area` | published land cover, HYSOGs250m, SRTM 1 arc second | Area of each (class, soil code, slope bin), one column for each year. |
| `cover` | choice, see below | Runoff cover of each class in each season. |
| `slope_bin` | choice, see below | Gradient and `exp(-13.86 gradient)` at the middle of each bin. |
| `et_fortnight` | published fortnightly layer | Evapotranspiration of 234 periods of 14 days from 1 July 2017 to 19 June 2026. |
| `published_fortnight`, `published_year` | public GeoServer, 26 December 2026 | Rain, runoff, ET, change, running total. Years 2017-18 to 2024-25, also the change of well depth. |

A pixel is in a watershed when its centre is. It takes the soil and slope of the source pixel under its centre. Areas are on the WGS 84 ellipsoid. For each class they equal those of the class areas stage exactly (13,338 values).

**Class to cover.** Runoff needs trees, crops, shrub, built, bare and water. Whether a crop pixel counts as crops depends on the season, so units keep the class of the map and `cover` has a column for July to October, November to February and March to June. This is the choice that the project's local pipeline makes: cropland is crops in the seasons when it is sown and shrub otherwise, and plantation counts as trees. Class 5 (crops, before the season is known) would become shrub. Pixels without data in the map are class 0 with cover -1. The project counts them as shrub.

The project's Earth Engine code takes Dynamic World for the cover instead. We have not checked which of the two methods the published runoff comes from.

**Slope bins.** Slope enters the curve number only through `f = exp(-13.86 s)`. The 50 bins have equal width in `f`, so the bin's middle is within 0.01 of the true `f` at any slope. The largest slope correction for the curve numbers of the table changes by less than 0.14 for that. The gradient is the tangent of the angle that `ee.Terrain.slope` gives in degrees.

## Drought

These follow the project's local method (`computing/drought/local`), written anew from its description. Seasons are 2017 to 2025. Windows are four standard weeks and start in weeks 19 to 40.

| Array | From | Meaning |
|---|---|---|
| `week_rain`, `week_normal` | CHIRPS daily | Rain of each standard week, and its mean from 1981 to the year before the season. |
| `spi`, `spi_known` | CHIRPS | Standardised rain of a window, gamma fit over the same years. |
| `onset_week`, `onset_day` | CHIRPS | Onset after rule v1.2: Kerala date, latitude, usual lag, then two days of area rain. |
| `vci`, `vci_cloudy` | MOD09A1 | Lower of the NDVI and NDWI condition of a window, history from 2000 to the season. The second is the share of pixels where every image was cloudy. |
| `mai`, `window_et` | MOD16A2GF | Actual over potential evapotranspiration of a window. |
| `sown` | published land cover | Kharif crop share over its mean of 2017 to 2024. |
| `published_labels`, `published_onset`, `published_sown`, `published_dry_weeks`, `published_window_rain` | public GeoServer | The published drought layer. |

VCI and MAI are means over the watershed's 500 m cropland pixels, and rain is the mean over all its pixels.

**Drought rain is not the rain of the water balance.** The project uses CHIRPS for drought and GSMaP for the balance. Weekly totals of `rain_day` must not be compared with `week_normal`: the two sources have different means.

## Checks

`finish.py` prints them.

- **Drought.** The published layer comes from the same local method. The onset days have the same range in every season, window rain over normal agrees within 0.02 percentage points in all 18,541 windows, and the weekly classes worked out from these inputs equal the published ones in 21,607 of 21,619 weeks.
- **Rain.** All 3,292 days have 24 images. The yearly mean over the watersheds is within 3.2% of the published one, in mm:

| | 2017-18 | 2018-19 | 2019-20 | 2020-21 | 2021-22 | 2022-23 | 2023-24 | 2024-25 |
|---|---|---|---|---|---|---|---|---|
| Here | 1054 | 521 | 624 | 1102 | 1445 | 686 | 647 | 853 |
| Published | 1032 | 505 | 622 | 1094 | 1415 | 667 | 643 | 845 |

  A single watershed differs by up to 133 mm in a year. In three fortnights that we looked at, many published values are exactly those of single rain cells, but not always of the cell that the watershed is in. Moving the watersheds by about 0.04 degrees north and 0.01 east before looking up the cell comes closest to the published values. The cause is the download of the local pipeline, which starts its grid at the corner of a box and not at a cell of GSMaP (issue 946). With 36 fortnights the best move is 0.014 degrees east and 0.037 north, the same in every year. The median difference falls from 2.86 to 0.03 mm.
- **Published balance.** Rain minus runoff minus ET equals the change within 1 um everywhere. The running total is not the sum of all changes (issue 42).

## Cost

About 0.4 EECU-hours as Earth Engine reports them, nearly all for rain, of which 0.05 went into the check above. Fetching the rain took 16 minutes. The GeoServer had three requests.

## Limits

- The project rounds SPI to 0.01 for each cell, and VCI and the onset to whole numbers for each pixel, before the mean. Here nothing is rounded before the mean.
- The maps end at the tehsil's box, so 500 m pixels on its edge count only the land cover inside.
- ET is the published figure. Its source (FLDAS) was not read again. It ends on 19 June 2026.
- The scripts use the onset settings for the southern peninsula only, and are not for other regions.
