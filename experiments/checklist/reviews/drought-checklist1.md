# Findings

All in `code/generate_layers.py`.

1. **Dry spells never trigger drought** (1147, 1151, 1176; written at 597 and 1444). The code reads `dry_spell_<date>`, but the property is `dryspell_<date>`. The value is always missing, so the dry-spell condition is always false. It should read `dryspell_<date>`. Input: dry spell 1, rainfall deviation -55%, SPI -1.2. Meteorological drought should be 1; the code gives 0, and so drought 0.

2. **SPI compares a daily mean with a period total** (687-700). The current year is the mean of 29 daily images; the long-term mean and deviation are of 29-day totals. Both should be totals. Input: normal total 290 mm, deviation 90 mm, current total 290 mm. SPI should be 0; the code gives (10 - 290) / 90 = -3.1. This is below -1.5, so an ordinary month is marked as meteorological drought.

3. **The NDWI used for vegetation condition is the open-water index** (1536-1538, 867-879). It is (green - NIR) / (green + NIR), which falls as vegetation grows. Taking the smaller of the two scaled indices then penalises healthy crops. It should be (NIR - SWIR) / (NIR + SWIR). Input: a pixel whose NIR is the highest on record, with ordinary red and green. NDVI condition is 100%, NDWI condition is 0%, so VCI is 0.

4. **Drought class falls as conditions worsen** (1275-1283). Class 3 needs three severe indicators; class 2 counts only indicators that are exactly moderate, ignoring severe ones. Severe should count as at least moderate. Input, with meteorological drought: VCI 30, MAI 20, cropped area 45% (two severe, one moderate) gives class 1, mild. Raising MAI to 40, which is less dry, gives class 2, moderate.

5. **MAI assigns ET/PET composites to the wrong days** (901-933, 947-954). A MODIS 8-day image is dated by its first day and covers that day and the next seven. The code treats it as covering the eight days before its date. Input: an image dated on the window's first day lies wholly inside the window but gets weight 1/8. An image dated 7 days after the window's end lies outside but gets weight 2/8.

6. **Kharif cropped percentage has an unsuitable denominator** (746-768, 781-799). Croppable land is what was cropped from `start_year` to `current_year`, not to `end_year`, so the denominator grows with each year. Input: `current_year == start_year` gives 100% wherever anything was cropped, even in a severe drought. Input: a watershed with no kharif land gives 0/0, which Earth Engine returns as 0, classed as severe; it should be missing. Use one fixed period.

7. **Monsoon onset week ignores the current year's timing** (350-376, 415-424). The week is chosen from rainfall averaged over 1981 to the current year, so it is essentially the climatological week. Only the day within it uses current rain, over six days (`advance(6)`, end excluded), and it returns the day before the first rise. Input: two years with onset in late May and late June get almost the same onset week, shifting every later window.

8. **Monsoon zone is the first one touched, not the main one** (321-324). `.gt(0).argmax()` returns the first zone with any overlap; it should take the largest area. If none overlaps, it returns index 0, "northern". Input: a chunk 99% in central and 1% in western gets the western zone. Input: a chunk within longitudes 76.01-76.04 at latitude 22, between the western and central boxes, gets the northern onset.

9. **VCI mishandles zero and missing pixels** (884-894, 1088-1092). `If(vci, ...)` treats VCI 0, the worst value, as false and returns class 1 (no drought); it should be 3. Separately, the numerator skips pixels with no VCI while the denominator counts every crop pixel, so gaps act as zero. Input: true VCI 80 with half the crop pixels masked gives 40, classed as severe.

10. **Areas use a fixed 100 square metres per pixel** (78-84, 781-790). `kharif_croppable` starts from `ee.Image.constant(0)`, so its default grid is latitude and longitude, where a nominal 10 m pixel covers about 100 x cos(latitude) square metres. The code should sum `ee.Image.pixelArea()` over the mask. Input: croppable land at 28 degrees north is overstated by about 13%.

11. **"28-day" windows hold 29 days** (449, 657, 818, 946). `sequence(d, d + 28)` and `calendarRange(d, d + 28)` include both ends; the end should be `d + 27`. The dry-spell windows (554-557) correctly cover 28 days, so indicators for one date cover different periods. Input: 100 mm falling only on day 29 enters the rainfall deviation and can turn "Scanty" into "Normal", while the dry spell sees none.

12. **Longest dry spell depends on property-name order** (610-632, 35-42). The run is counted in `propertyNames()` order, which is not guaranteed to be by date. Dates are unpadded, so in name order `dryspell_2023-10-1` precedes `dryspell_2023-9-3`. It should iterate over `start_dates`. Input: flags set on 17 and 24 September and 1 and 8 October only. In name order the run is split, giving 2 + 3 = 5 weeks instead of 7.
