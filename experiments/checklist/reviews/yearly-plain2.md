# Findings

1. **`code/swb1.py` 92-95: the last year is left out of the combined water extent.**
   `range(1, len(...) - 1)` stops one short, so `ored` omits the final year. It should run to `len(...)`. Water bodies, `area_ored`, the size category and every percentage denominator depend on it. Input: 2017-18 to 2023-24, with a pond first holding water in 2023-24. The pond is not reported at all. A lake that grew that year has its `area_23-24` cut to the older extent.

2. **`code/mws_indicators_part.py` 360-377: the cropping intensity trend ignores the latest three years.**
   `[:-3]` drops three values from a list that holds only the yearly intensities, one per column, so real years are lost. The test and Sen's slope should use every year, as the average at 345-357 does. Input: eight years, 1.0, 1.0, 1.0, 1.0, 1.0, 1.4, 1.6, 1.8. The code sees five equal values and gives slope 0 and no trend.

3. **`code/cropping_intensity.py` 100-124, 257-295, 304-327: an extended series mixes denominators.**
   An update recomputes only from `existing_end_year` onward, dividing by land ever cropped from 2017 to the new `end_year`. Earlier years keep intensities divided by the smaller, older area. All years should share one denominator. Input: 100 ha single-cropped every year, and 25 ha of new land cropped once in the added year. Earlier years stay at 1.0 instead of 0.8, so intensities are not comparable across years.

4. **`code/crop_sheet_part.py` 19-36, with `code/mws_indicators_part.py` 343-357: a missing year becomes zero cropping.**
   `properties.get(key, 0)` writes 0 when the layer has no data for a year. The indicators then count that year in the average and trend. It should stay blank and be excluded. Input: a layer starting in 2018, a sheet requested for 2017-2021, and intensity 1.5 each year. The average is 1.2 instead of 1.5. `fillna(0)` at line 343 does the same to blank cells.

5. **`code/cropping_intensity.py` 118-151, 385-387: a failed update is recorded as complete.**
   If the new-year export does not produce an asset, the merge is skipped, but `save_to_db_and_sync_to_geoserver` still stores the requested `end_year`. The next run reads that value and never generates the year. It should store the last year actually in the asset. Input: a layer to 2022, `end_year=2023`, and a failed export. 2023 stays absent and the crop sheet shows zero cropped area for it.

6. **`code/mws_indicators_part.py` 315-322: average rainfall divides by years without data.**
   `sum` skips blank cells, but the divisor is the number of precipitation columns. It should divide by the number of years with values. Input: five precipitation columns, four of 1000 mm and one blank. The average is 800 mm instead of 1000 mm.

7. **`code/swb1.py` 163, 200-202, 297-299: background is reported as built-up.**
   With `is_all_classes`, `build_up_<year>` uses `lte(1)`, which takes in label 0 (background) as well as label 1 (built-up); see the label list in `cropping_intensity.py` 197-199. It should use `eq(1)`. Input: a water body where 30% of pixels are label 0 in one year and none are label 1. `build_up` is 30% instead of 0%.

8. **`code/swb1.py` 120-129, 136-141, 235-236, 260: each pixel is assumed to cover 100 m².**
   Areas are pixel counts times 100. If the LULC raster is in EPSG:4326, a 10 m grid cell narrows with latitude to about 100 × cos(latitude) m². The code should sum `ee.Image.pixelArea()`, as `cropping_intensity.py` does. Input: such a raster at 28°N. `area_ored` and `area_<year>` are about 13% too large, and ponds near a limit get the wrong size category.
