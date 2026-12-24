# Findings

1. **The last year is left out of the water body map.** `code/swb1.py` 91-95.
   `range(1, len(...) - 1)` stops one short, so the union of all years omits the last. It should be `range(1, len(...))`. Polygons, `area_ored` and every percentage use this union. Input: a pond that first holds water in the last year is absent from the output; an existing pond that grows from 1 to 2 ha that year still shows `area_` as 1 ha.

2. **The cropping trend drops the latest three years.** `code/mws_indicators_part.py` 360-376.
   The filter keeps only the yearly intensity columns, yet `[:-3]` removes the last three before the trend test and slope. All years should be used, as in the average. Input: seven years rising steadily from 1.0 to 1.6. Only four values remain, and the test at its default 5% level cannot find a trend in four values, so the result is "no trend".

3. **Adding a year mixes two denominators in one series.** `code/cropping_intensity.py` 100-124, 263-331.
   An update computes intensity only from the old end year onwards, dividing by land cropped at any time from 2017 to the new end year. Earlier years keep the old, smaller denominator. All years should be recomputed with one denominator. Input: 80 ha single-cropped every year; the update raises ever-cropped land from 80 to 100 ha. Intensity reads 1.0 for old years and 0.8 for updated years.

4. **Water area assumes every pixel is 100 m².** `code/swb1.py` 120-129, 135-142, 235-260.
   Pixel counts are multiplied by 100. The code should sum `ee.Image.pixelArea()`, as `cropping_intensity.py` does. If the land cover map is on a latitude and longitude grid, 10 m pixels narrow with latitude. Input: at 28° N a pixel covers about 88 m², so `area_ored` and `area_` are about 13% too high, and a pond of 900 m² is put in the "1000-5000" class.

5. **Missing cropping values become zero in averages and trend.** `code/mws_indicators_part.py` 343-376, 380-400.
   `fillna(0)` runs first, so the later `dropna()` does nothing and the mean divides by all year columns. Missing years should be excluded, and an all-missing row should give missing. Input: intensities 1.2, blank, 1.2 give an average of 0.8 instead of 1.2, and the zero enters the trend and slope. A blank `sum_area_in_ha` gives an average single-cropped share of 0%.

6. **Average rainfall divides by missing years.** `code/mws_indicators_part.py` 315-322.
   The sum skips blanks but the divisor is the number of columns. It should be the number of values present, and the result should be missing if there are none. Input: annual rainfall of 1000, blank, 1000 mm gives 666.7 mm instead of 1000 mm. A watershed with no rainfall data gets 0 mm.

7. **Years absent from the layer are written as zero crops.** `code/crop_sheet_part.py` 11-36.
   `properties.get(key, 0)` writes 0 for intensity and all crop areas when a year's property is absent. It should leave the cell blank. Input: a layer ending in 2022 exported with `end_year=2023` shows no cropping at all in 2023-2024. The zero then lowers the average intensity in `mws_indicators_part.py`, where it cannot be told from a true zero.

8. **A pixel unlabelled in one year is lost from the all-year union.** `code/cropping_intensity.py` 265-284; `code/swb1.py` 87-95.
   Earth Engine's `.Or` masks the output wherever either input is masked. Each year should be unmasked to 0 before the union. Input: a map masked over half a watershed in one year. That half leaves the croppable area but still counts in other years' crop areas, so a fully single-cropped watershed gets intensity 2.0 in those years. Water bodies there disappear likewise.

9. **A missing crop area shrinks the water-to-crop denominator.** `code/mws_indicators_part.py` 96-112.
   The code adds whichever seasonal crop areas are present. If any component is missing, the denominator is only a lower bound and the year should be skipped. Input: kharif water 5 ha, single kharif 10 ha, double-cropped blank (truly 40 ha), triple 0. The year gives 50% instead of 10%.

10. **Background is counted as built-up.** `code/swb1.py` 163, 200-202, 297-299.
    With `is_all_classes`, `build_up_` uses `lte(1)`, which includes label 0. The label list in `cropping_intensity.py` (197-199) gives 0 as background and 1 as built-up, so the test should be `eq(1)`. Input: a water body where 30% of pixels are label 0 in some year and none are label 1 reports `build_up_` as 30% instead of 0%.

11. **The cropland share reads a label that is not in use.** `code/swb1.py` 171, 203-205, 265.
    With `is_all_classes`, `cropland_` counts label 5. The label list in `cropping_intensity.py` (197-209) has no 5; cropland is labels 8 to 11. The share should cover those four. Input: a pond bed fully under single kharif crop (label 8) in a dry year reports `cropland_` as 0% while `single_kharif_` is 100%.
