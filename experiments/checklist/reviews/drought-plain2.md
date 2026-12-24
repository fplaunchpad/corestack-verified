# Findings

All in `code/generate_layers.py`.

1. **SPI subtracts a 29-day total from a daily mean** (lines 660-700). `longterm_mean` and `longterm_stddev` are of 29-day sums (`.sum()`), but `current_year_value` ends in `.reduce(ee.Reducer.mean())`, a mean per day. It should sum the days. Input: normal 300 mm, standard deviation 90 mm, this year exactly 300 mm. SPI should be 0; the code gives (10.3 - 300)/90 = -3.2, which triggers meteorological drought (line 1178).

2. **Dry spells never trigger drought** (line 1147; written at 597 and joined at 1444). The flag is stored as `dryspell_<date>` but read as `dry_spell_<date>`, so the value is always null and `dryspell_condition` always false. It should read `dryspell_<date>`. Input: four weeks each 55% below normal, with a correct SPI of -1.2. The dry spell should set `meteorological_drought` to 1; it gets 0, so `drought` is 0.

3. **The NDWI used for vegetation condition is the open-water index** (lines 1526-1538, used at 869-879). It is (green - NIR)/(green + NIR), which falls as vegetation grows. Vegetation condition needs (NIR - SWIR)/(NIR + SWIR), which rises with canopy water. Input: the greenest season on record. NDVI gives VCI near 100, NDWI is near its minimum and gives near 0, and `min` returns near 0, classed as severe.

4. **Severe indicators do not count towards moderate drought** (lines 1275-1283). Level 2 needs two indicators exactly equal to moderate; severe ones are ignored unless all three are severe. The test should count indicators that are moderate or worse. (The comment at 1223-1229 has the same gap.) Input: trigger on, VCI and MAI severe, sown area moderate. The code gives 1 (mild), yet all three moderate gives 2, so worse conditions score lower.

5. **Percent cropped uses a denominator that depends on the year** (lines 746-768, 792-798). Croppable area is the union of kharif pixels from `start_year` to `current_year`, not to `end_year`. In the first year it equals the cropped area. Input: `current_year == start_year`, a drought year with 20% of the usual area sown. The figure is 100% instead of 20%, so the sown-area class is never severe and drought level 3 is impossible that year.

6. **Normal rainfall does not rule out the trigger** (lines 1175-1184). The rules at 1117-1123 and 1157-1161 say normal rainfall without a dry spell gives no drought. The `normal_rf` test is commented out, so SPI < -1.5 alone sets `md` to 1. Input: rainfall 15% below normal where the standard deviation is 9% of the mean, no dry spell. True SPI is -1.67; the result is 1 and should be 0. Finding 1 makes this common.

7. **Longest dry spell is counted in the wrong date order** (lines 610-632; names from 35-42). Consecutive flags are counted in `propertyNames()` order, which is not chronological. Even sorted names fail because dates are unpadded: `2023-10-2` precedes `2023-6-5`, and `2023-7-10` precedes `2023-7-3`. It should iterate over `start_dates`. Input: flags set only for 3 and 10 July, with other July windows 0. Even in sorted name order 17 and 24 July separate them: length 4, not 5.

8. **ET and PET composites are placed eight days early** (lines 901-933, 945-972). The weight assumes an image dated D covers D-8 to D. MODIS 8-day products are dated by their first day, so it covers D to D+7. The overlap should use that. Input: window from 2 July, image dated 4 July. It gets weight 3/8 though all its days are inside; the image dated 5 August gets positive weight though entirely outside. MAI is shifted later.

9. **A VCI of exactly 0 is classed as no drought** (lines 1088-1092). `ee.Algorithms.If(vci, ...)` is meant to catch missing values, but 0 is also false, so the worst possible VCI returns class 1 instead of 3. It should test for null. Input: a small watershed with one 500 m kharif pixel, whose NDVI this year is the record low. VCI is 0. With MAI and sown area severe, drought is 1, not 3.

10. **The monsoon zone is the first one touched, not the largest** (lines 321-324). `.gt(0).argmax()` turns areas into 0/1 and returns the first 1 in the order north, west, central, east, south. It should take `argmax` of the areas. Input: a chunk 95% in the central box and 5% in the western box uses the western zone's rain and threshold. An area outside every box, such as the Andaman Islands, gets "northern". The onset shifts every weekly figure.

11. **The yearly onset date comes from the climatological week** (lines 348-376, 382-424). The week is chosen from rainfall averaged over 1981 to `current_year`; only the day within it uses that year. The week should come from the year's own rain. Input: a year whose rains arrive three weeks late still gets an onset in the usual week. Also, `first_derivative[i]` is the rise on day i+1, but the code advances by i, so the date is a day early.

12. **Rainfall deviations between -60 and -59 are classed as scanty** (lines 1069-1075). The table is in whole percentages: deficit to -59, scanty from -60. The code compares unrounded values with -59, so anything below it is scanty. It should use `gt(-60)` (and `gt(-20)` for normal). Input: deviation -59.5%, no dry spell, correct SPI -1.2. It is labelled "Scanty rf" and sets meteorological drought to 1; it should be "Deficit rf" and 0.
