# Findings

All lines are in `code/generate_layers.py`.

1. **Dry spells never trigger drought** (lines 1147-1151, 1176; written at 597 and 1444). The meteorological test reads `dry_spell_<date>`, but the column is named `dryspell_<date>`. The value is always missing, so the dry-spell condition is always false. It should read `dryspell_<date>`. Input: four weeks each 52% below normal, monthly deviation -52%, true SPI -1.2. The dry spell should give meteorological drought 1; this branch never fires.

2. **SPI subtracts a monthly total from a daily mean** (lines 660-700). The long-term mean and deviation are of window totals (`.sum()` over days), but the current value is `.reduce(ee.Reducer.mean())` over days. It should be the window total. Input: long-term total 290 mm, deviation 90 mm, current year exactly 290 mm. SPI should be 0; the code gives (10 - 290) / 90 = -3.1. That is below -1.5, so a normal month is flagged as meteorological drought.

3. **The NDWI used in VCI falls as vegetation improves** (lines 1536-1537, 837-879). It is (green - NIR) / (green + NIR), an open-water index. Vegetation condition needs the moisture index (NIR - SWIR) / (NIR + SWIR). Because `vci` takes the minimum of the two scaled indices, healthy crops score low. Input: a pixel with its highest NIR on record, green and red unchanged. NDVI part is 1, NDWI part is 0, so VCI is 0 instead of high.

4. **Worse indicators can give a milder drought class** (lines 1259-1282). Class 2 needs two indicators that are exactly moderate; severe ones are not counted. It should count moderate or severe. Input, with meteorological drought: VCI 10, MAI 45, area sown 45% gives class 2. Lower MAI to 10 and there are two severe and one moderate, giving class 1 (mild). Weeks by class and drought intensity inherit this.

5. **The dry-spell run is not counted in date order** (lines 610-632, 38-41). Runs are counted in the order of `propertyNames()`, which is not a date order. Dates are unpadded, so even sorted names put `2020-10-5` before `2020-6-8`, and `2020-6-15` before `2020-6-8`. It should iterate over `start_dates`. Input: weekly windows from 8 June, marked only on 15 June and 5 October. In name order these are neighbours, giving 2 + 3 = 5 weeks instead of 4.

6. **The croppable area depends on the year being computed** (lines 746-768, 792-798). Croppable land is the union of kharif pixels from `start_year` to `current_year`, not to `end_year`, although all those maps are loaded. Input: `current_year == start_year`, a failed kharif with 20 of the usual 100 sq km sown. Cropped equals croppable, so the figure is 100%, not 20%. Severe drought, which needs all three indicators, is then impossible that year. Later years have a larger base.

7. **MAI weights use the wrong eight days** (lines 901-933, 947-969). MODIS 8-day ET images are dated by their first day, but the code treats each as covering `date - 8` to `date`. It should be `date` to `date + 7`. Input: window starting 2 July, image dated 4 July. It covers 4-11 July and deserves 8/8; the code gives 3/8. The composite covering 2-3 July is dropped, and images starting after the window are included.

8. **Monsoon onset is not the given year's onset** (lines 354-424). The week is chosen from rainfall averaged over 1981 to the current year; the year's own rain only picks a day inside that week. Input: a monsoon three weeks late still gets the usual week. Within it, the first rise of any size counts, and the index returned is the day before the rise: 0, 0, 5 mm returns day 2, not day 3.

9. **The rainfall zone is the first one touched, not the largest** (lines 321-335). `.gt(0).argmax()` returns the first zone with any overlap; it should be `argmax` of the areas. Input: a chunk 99% in the central zone and 1% in the western zone gets the western one. If nothing overlaps, index 0 means "northern": a chunk within 82.05-82.14E near 21N lies in the gap between central and eastern, and takes its onset from north-west India.

10. **A VCI of exactly 0 is classed as no drought** (lines 1087-1092). `ee.Algorithms.If(vci, ...)` treats 0 as false, so the worst possible value returns class 1, while 0.1 returns 3. Missing should be tested explicitly. Input: a small watershed whose cropped MODIS pixels are all at their record low this year. VCI is 0; with MAI 20 and 30% sown, drought is 1 (mild) instead of 3 (severe).

11. **The four-week windows hold 29 days** (lines 449, 657, 818, 946). `sequence(start, start + 28)` includes both ends; the end should be `start + 27`, matching the dry-spell weeks, which cover 28 days (lines 549-557). Input: a window starting on day 160 runs to day 188, not 187. If 28 days are dry and 100 mm falls on day 188, the monthly deviation includes that rain, although it belongs to the next window.

12. **Crop areas use one fixed pixel size** (lines 78-84, 781-790). The pixel count is multiplied by 10 m x 10 m. If the land-use map is on a latitude-longitude grid, as is usual for an all-India raster, pixels narrow with latitude. It should sum `ee.Image.pixelArea()`. Input: a watershed at 30N, where a pixel is about 87 sq m. `kharif_croppable_sqkm` and `kharif_cropped_sqkm` come out about 15% too large; the percentage is hardly affected.
