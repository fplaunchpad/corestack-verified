# Farms, their crops and their droughts: what looks wrong in CoRE Stack

Revision `d5cdc25d`. "New" means found neither in `reference/findings/findings.csv` nor in the issues of our fork on 28 December 2026, searched by words. Paths are below `computing/farm_boundaries/`. The runs are in [runs/faults.py](runs/faults.py), with the project's own functions and made-up data. Reported so far: 1 ([#1012](https://github.com/fplaunchpad/core-stack-backend/issues/1012), with a fix in #1013), 5 ([#1018](https://github.com/fplaunchpad/core-stack-backend/issues/1018)) and 6 ([#1023](https://github.com/fplaunchpad/core-stack-backend/issues/1023)).

## New

**1. AET and PET are moved by up to half a pixel before they are averaged over a farm.** `et_intersection.py:439-441`. `rasterio.merge.merge` is called with the bounds of the farms. Its new grid begins at the corner of these bounds and not on a line of the raster. Each value is taken over unchanged, but its pixel now lies elsewhere, up to 15 m in each direction. The overlaps with the farms are then worked out on the moved grid (`:487-515`). This also happens with one zone.

A raster has 0 in the west and 4 in the east. A farm of two by two pixels lies wholly in the east:

```
corner of the bounds, in parts of a pixel    0      0.25   0.4    0.5    0.6    0.75
mean of the farm                             4.0    3.5    3.2    4.0    4.0    4.0
right                                        4.0    4.0    4.0    4.0    4.0    4.0
```

From 0.5 on the shift goes the other way, and a farm at the other side of the line would be wrong. With 500 farms of 1.5 to 5 pixels a side, and pixels that vary by 0.5 around 3 independently, the mean changes by 0.047 in the middle and by 0.40 at most. Real neighbours are more alike, so the effect there is smaller. *Tried to refute.* The docstring promises an "exact vector-on-vector overlap" (`:492`), so the shift is not meant. `merge` has an argument `target_aligned_pixels` for this, which is not set. The cropping intensity is not affected: it reads a window of whole pixels (`:660-671`). We ran rasterio 1.5.2. The project does not fix a version.

**2. A pixel with -9999 in the first zone hides the value of the next zone, if the file does not declare -9999.** `et_intersection.py:439` and `:454`. The maps are laid on top of each other first, and -9999 is made missing after that. With -9999 in the first zone and 3 in the second:

```
the file declares -9999      3
it declares nothing          missing
it declares NaN              missing
```

*Tried to refute.* The comment in the code says that the pixels without data are NaN in these files, and that -9999 is only a precaution (`:430-438`, `:452-453`). Then nothing is lost. But the precaution does not work for a tehsil in two zones, and the comment also says that files may declare nothing. We do not have the files. It matters only if some hold -9999.

**3. A well, a pond or trees with the number of a field can take away its crops.** `et_intersection.py:276-287`. The shapes are filtered to fields and cut to the tehsil before duplicates are dropped (`convert.py:395-416`). For the crops, records of all kinds are compared together, and the newest wins. A field with rice, and a newer dug well with the same number:

```
the field alone             A  2019  RICE
with the newer dug well     no crop
```

*Tried to refute.* The docstring says that the record chosen "is the same one Phase 2 keeps for the farm" (`:271-274`). That holds only when all records are fields in the tehsil. The number is a code of the place of the centre, so a well near the middle of a field can have it. The crops come from another part of the answer of the service, `monitoredLandscape`, and that part may hold fields only. We have no such answer to look at.

**4. Of all fields without a number only one is kept.** `convert.py:195` and `:213-246`. A record without `id` gets the number "", and all of these count as duplicates of each other. Of five fields, three of them without a number, three are left: `A`, one without a number, and `B`. The log says "Dropped 2 duplicate-farm_id row(s)". *Tried to refute.* Where the crops are read such records are skipped, so the case was thought of there. Whether the service ever leaves out the number we do not know.

**5. The correction of AET takes a farm that is a tenth cropped for one that is all cropped.** `et_intersection.py:709` and `:779`. The cropping intensity is per area that was ever cropped inside the farm. It is multiplied by the rate and added to the AET of the whole farm. Two farms of 10 by 10 pixels, AET 1.5 and PET 4 mm a day, one crop ([runs/cropped_share.py](runs/cropped_share.py), with the project's functions):

```
cropped part    intensity    corrected AET, July    MAI, July
all             1.00         2.598                  0.649
a tenth         1.00         2.598                  0.649
```

With the correction for the cropped tenth only, the second would have 1.610 and 0.402, a dry month. *Tried to refute.* The docstring says that the denominator is meant for the intensity. If the rate was fitted to whole farms or watersheds with this same intensity, there is no error, but then for a usual share of cropped land. Where it was fitted is not said. A field that was mapped as such is mostly cropped, so the difference is large only for farms with trees, fallow or buildings in them.

**6. Sugar cane goes missing in some crop years** ([#1023](https://github.com/fplaunchpad/core-stack-backend/issues/1023)). `et_intersection.py:990-1004` and `:1080-1086`. A crop from January to December overlaps two crop years by about half a year each. A few days decide which one it gets, and two crops in one year leave another empty. Found by the first reviewer of the proof, and run again with the project's functions ([cane.py](../reviews/farm_crops_1/cane.py)).

**7. A newer record of a field without predictions removes its crops.** `et_intersection.py:276-287`. Rice in 2021 and 2022, and then a newer record of the same field with none: no line at all. As in 3, but for a field itself. Whether the service sends such records we do not know. Not reported.

## Questions of method, no error shown

- **A farm keeps one crop a year, the longer one.** `et_intersection.py:1079-1086`. Rice from July to November, 95% sure, loses to groundnut from December to April, 40% sure, as this is 7 days longer. Run. The docstring says that it is meant. But a farm with two crops has a cropping intensity of 2 beside one crop, and nobody can see from the row that kharif had rice.
- **Return period 0 for a farm without drought** (`:1396-1397`). 1 is a drought every year, so 0 looks worse than the worst. The docstring says that it is meant. The tiles carry the number.
- **A drought year in `frequency` need not be one in `frequency_mod` or `frequency_sev`** (`:1393`, `:1403-1418`). One dry month is enough for the first. The other two ask what most months were.
- **The year is without the correction, and the months are with it** (`:810-812`, `:832`). With 600 mm of AET, 900 mm after the correction and 800 mm of PET, the months can all be at 1 while `mai_annual` is 0.75. By reading.
- **A farm with two crops cannot have a dry July below a PET of 4.39 mm a day**, whatever its AET, as the correction alone is 2.196 mm. With AET 0 and PET 4 the MAI of July is 0.549. In October the correction is 0.97 mm, so such a farm is still dry there above a PET of 1.94 mm.
- **The correction has no source.** `ET_CORR_C`, `ET_CORR_A1` and `ET_CORR_B1` (`:94-96`) add up to 1.12 mm a day for each crop, in June, whatever the rain. Where they were fitted, and for which crops, is not said.

## Known, and met again

| | |
|---|---|
| A year without land cover looks dry | [#214](https://github.com/fplaunchpad/core-stack-backend/issues/214) |
| The corrected year is too low when months are missing | [#220](https://github.com/fplaunchpad/core-stack-backend/issues/220) |
| A farm at the border keeps the area of the whole field | [#221](https://github.com/fplaunchpad/core-stack-backend/issues/221) |
| Watersheds that cross themselves stop the run | [#773](https://github.com/fplaunchpad/core-stack-backend/issues/773) |
| The intensity of older years after a year is added | [#1003](https://github.com/fplaunchpad/core-stack-backend/issues/1003) |

## Looked at and not wrong

- **The windows of NDVI drift by one or two days a year.** The catalogue asks whether that is meant. 364 days are 26 steps of 14, so the drift keeps the dates evenly apart. The published series of Chintamani has 209 dates, all 14 days apart.
- **The date that two windows share** is worked out twice. The layer keeps the value of the earlier window (`ndvi_time_series.py`, `overwrite=False`). By reading.
- **Closing gaps does not move the outer border** of the tehsil's box, as the code says.
- **Years without data** are left out of the return period, unlike [#53](https://github.com/fplaunchpad/core-stack-backend/issues/53) for pixels.
- **"Ties broken by higher conf_1"** in the choice of the year (`:990-994`) has no effect, since all years of one prediction have the same confidence. The earlier year wins.
