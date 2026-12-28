# Evapotranspiration, rain and wells: what looks wrong in CoRE Stack

Revision `d5cdc25d`. "New" means found neither in `reference/findings/findings.csv` nor in the 567 issues of our fork on 28 December 2026. Posted since: 1 as [#993](https://github.com/fplaunchpad/core-stack-backend/issues/993) and 2 as [#996](https://github.com/fplaunchpad/core-stack-backend/issues/996). The runs are in [runs](runs).

## New

**1. Gaps are filled two or three times, from months far away, and this can make a drought.** `et_downscale/helper.py:385`, called at `gpp.py:173`, `gpp.py:201`, `wue.py:34`, `aet.py:129` and `mai.py:25`. The function fills a gap from the month before and after, and its description says 45 days. NDVI is filled, then the GPP made from it, then the WUE. AET is filled, then MAI. `cwsi.py:68` says that the drought test reads MAI "without interpolation", but the stored MAI is filled. `faults_2.py`:

```
month    Jul  Aug  Sep  Oct  Nov        NDVI known in June and from November on
NDVI       -    -    -    - 0.70
GPP     1.36 1.36 4.65 4.65 4.65
```

The GPP of August comes from the NDVI of June, and that of September from November. With AET missing from July to October 2021, June and November decide on the monsoon:

```
2020 MAI stored  0.60 0.78 0.83 0.75    no drought
2021 MAI stored  0.30 0.30 0.62 0.62    drought, from the ET of June
CWSI 2020 to 2022: return period 3 years, intensity 0.46
```

*Tried to refute.* The metadata name no fill, and only the ratio is described as limited to valid data. For GPP and WUE it needs two cloudy months in a row, which is common in the monsoon, as `gpp.py` masks clouds. For drought it needs months without any AET. At this revision AET is also predicted from clouds (issue 51), so such gaps are rare. **They become common once PR 52 masks the clouds.** How often it happens in real data was not checked.

**2. A cell that a watershed only grazes counts as much as the one that holds it.** `mws/generate_hydrology_local.py:886`. If no centre of an ET cell is in the watershed, the mean is over all touched cells, all with the same weight. The cells have 0.1 degree, so this is the normal case: 103 of 114 watersheds in Chintamani. The published ET is exactly this mean: 23 cell values for each year give all 912 figures to within 0.0001 mm. With the same cell values weighted by area (`faults_1.py`):

| | Median | Largest |
|---|---|---|
| ET of a year | 2.9 to 5.0 mm by year | 49 mm |
| Well depth of a year, median size 5.46 m | 0.19 m | 2.45 m |

13.9% of the figures move by more than 20 mm. *Tried to refute.* The code has a comment for neither choice, and the fallback is needed. The Earth Engine code weights by area (`Reducer.mean`, `evapotranspiration.py:371`, from the documentation as quoted in issue 276). Neither knows the ET inside a cell. It is a question of method.

**3. The ET product of a watershed depends on the other watersheds in its file.** `mws/generate_hydrology_local.py:1082` and `1293`. Daily ET is used only if its raster covers all watersheds together. It starts at 21 degrees north (`hydrology_gpu/et_download.py:34`). A watershed at 21.03 to 21.07 north, with 3 mm a day in the daily raster and 4 in the monthly one:

```
alone                                    42.0 mm in 14 days, daily
with a neighbour that reaches 20.95 N    56.0 mm in 14 days, monthly
```

*Tried to refute.* One product for a whole tehsil may be meant, to avoid a step inside it. The step is then at the edge of the tehsil. The source is recorded for each file. We do not know how far the two products differ, as neither is here. A question.

**4. A day that is not in the rain series counts as 0 mm.** `mws/generate_hydrology_local.py:785`. 14 days with 10 mm, 3 of them not in the series, give 110 mm, and nothing is said. *Mostly refuted:* the record of a runoff year has to cover the whole year (`hydrology_records.py:283`), and the download writes a value for every day. No path was found that leaves out a day. Near issue 91.

## Questions of method, no error shown

- `gpp.py:228`: the coldest three hours of a month stand for the lowest temperature of each day. `gpp.py:233`: the dryness of the air is taken at the mean temperature of day and night. Both differ from MOD17 as we remember it. The first is named in the metadata, so it is meant.
- `gpp.py:36-44`: water and towns get the GPP of grassland, 3.8 g C a day in example 9. The comment says so, so it is meant. MOD17 leaves them out, from memory.

## Refuted

- *A new drought limit returns the old map*, as the name of the asset does not have the limit (`cwsi.py:48`). No caller passes a limit or months.
- *A month twice in `kharif_months` counts twice.* True in the function, but no caller passes the months.
- *Zero PET or AET gives an infinite ratio.* It is masked (`helper.py:205`).
- *Units of WUE.* 1 mm is 1 kg per m², so g per m² and mm is g per kg.
- *Months of the crop year are shifted between products.* Same places in all. February and leap years are right in the totals.
- *The fill window takes different months in February.* Always one before and one after, checked for 2000 to 2029.
- *Tiles count pixels twice.* Sums and counts are added, and the result does not depend on the cut in 300 runs.
- *Names of the net columns.* `Net2017_22` is the sum of five years in all 456 published cases.
- *Mean over days without runoff at the start of a year.* Documented, and now filled from the year before.

## Known, seen again

| Fault | Line | Issue |
|---|---|---|
| 13 of 14 days | `mws/evapotranspiration.py:337` | 46, 276 |
| Hours by position, a missing hour is a dry day | `hydrology_gpu/downloads/rainfall.py:241` | 91 |
| A missing day of a cell is no ET | `mws/generate_hydrology_local.py:909` | 397 |
| Negative monthly ET | `hydrology_gpu/et_download.py:476` | 158 |
| Yield over the whole watershed | `mws/well_depth.py:119` | 272 |
| Half a year as a year | `et_downscale/helper.py:122` | 67, 220 |
| Years without data in the return period | `et_downscale/cwsi.py:102` | 53 |
| No land cover, no GPP | `et_downscale/gpp.py:141` | 792 |
| December PET | `et_downscale/pet.py:66` | 55 |
