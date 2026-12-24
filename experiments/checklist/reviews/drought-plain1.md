# Findings

All lines are in `code/generate_layers.py`.

1. **SPI subtracts a monthly total from a daily mean.** Lines 687-700. The long-term mean and deviation are of 29-day rainfall sums, but the current year is reduced with `Reducer.mean()` over days. It should be a sum. Input: long-term 300 mm, deviation 80 mm, current year exactly 300 mm. SPI is (10.3 - 300)/80 = -3.6 instead of 0. Being below -1.5, it also sets `meteorological_drought` to 1 (line 1183) in a normal month.

2. **The water index enters VCI upside down.** Lines 1537, 867-879. NDWI is (green - NIR)/(green + NIR), which falls as vegetation grows. It is scaled as if high meant healthy, and the minimum with the NDVI term is taken. It should use NIR and SWIR (bands 2 and 6). Input: a crop pixel at its greenest on record, NDVI at its maximum and NDWI at its minimum. VCI is 0 instead of 100.

3. **Dry spells never trigger drought.** Line 1147 reads `dry_spell_<date>`, but the column is written as `dryspell_<date>` (lines 597, 1444). The value is always null, so `dryspell_condition` is always false. It should read `dryspell_<date>`. Input: four weeks each at -52% rainfall, monthly deviation -52%, true SPI -1.2. The documented rule gives meteorological drought 1; with a correct SPI this code gives 0.

4. **Worse indicators can give a milder drought class.** Lines 1275-1283. Moderate drought needs two indicators exactly equal to "moderate"; severe ones are not counted towards it. It should test severe plus moderate >= 2. Input: meteorological drought 1, VCI 20 (severe), MAI 20 (severe), area sown 45% (moderate). The result is 1 (mild). Raising VCI and MAI to 45 gives 2 (moderate).

5. **MAI weights the wrong eight days.** Lines 906-907, 947-954. MODIS 8-day ET images are dated by their first day, but the code treats the date as the last. The period should be date to date + 7, including the image that began before the window. Input: window days 183-211. The image of day 185, wholly inside, gets weight 3/8; the image of day 217, wholly outside, gets 3/8; the image of day 177 is omitted.

6. **Croppable area depends on the year being computed.** Line 746 takes the union of kharif pixels from `start_year` only to `current_year`, though maps to `end_year` are loaded. It should use one fixed period for all years. Input: `current_year == start_year`. Croppable equals cropped, so area sown is 100% however little was sown, and severe drought (which needs all three indicators) is impossible. Early years are biased upwards against later ones.

7. **The onset week is a climatological average, not the year's onset.** Lines 350-370, 415-424. Weekly totals are averaged over 1981 to the current year, and the onset week is chosen from that average. Only the day within the week uses the current year. The week should be tested on the current year's rain. Input: a year whose monsoon arrives four weeks late. `monsoon_onset_<year>` still falls in the usual week, and all later windows start from it.

8. **A VCI of zero is classed as no drought.** Lines 1088-1092. `ee.Algorithms.If(vci, ...)` is meant to catch missing values, but 0 is also false, so the class is 1. It should test for null explicitly; 0 should be class 3. Input: a small watershed where every crop pixel is at its record low this year. The minimum includes the current year (line 814), so VCI is exactly 0, the worst value, and gets the best class.

9. **Rainfall zone is the first one touched, or northern by default.** Lines 322-324. `gt(0).argmax()` ignores the size of the overlap, and returns 0 (northern) when there is none. It should take the largest overlap and handle none. Input: watersheds at 82.1 E, 22 N, in the gap between the central box (to 82.04) and eastern box (from 82.15). Onset is computed from rain over north-west India.

10. **Onset is the day before the rain rises.** Lines 402-413. Element i of the differences is day i+1 minus day i, but the date is advanced by i, not i+1. Input: daily rain in the onset week of 0, 0, 0, 12, 5, 3 mm. The first positive difference has index 2, so onset is the third day, which is dry, instead of the fourth. All weekly windows shift with it.

11. **Cloudy pixels are used in VCI.** Lines 1526-1540, 820-852. The surface reflectance bands are used without the state or quality band, so cloud-contaminated values enter the current mean and the historical minimum and maximum. They should be masked. Input: a healthy July crop under persistent cloud in the 8-day composites. Red and NIR are both bright, NDVI is near 0, and VCI reports poor vegetation.

12. **Croppable area assumes 100 square metres per pixel.** Lines 78-84, 768-785. The croppable image is built from `ee.Image.constant(0)`, whose projection is EPSG:4326. At scale 10 its pixels are 10 m by 10 m x cos(latitude), but each is counted as 100 square metres. It should sum `ee.Image.pixelArea()`. Input: 1 sq km of croppable land at 28 N is reported as about 1.13 sq km.
