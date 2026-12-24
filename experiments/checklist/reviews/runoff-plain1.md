# Findings

All in `code/run_off.py`.

1. **Lines 191, 305-307: slope in degrees, formula needs a fraction.** `ee.Terrain.slope` returns degrees, but `1-2*exp(-13.86*slope)` takes rise over run (m/m). It should use `tan(slope)`. Any slope above about half a degree gets nearly the full steep-land correction. Input: 1 degree, CN2 = 75. The code gives a factor of 1.0 and CN2a = 79.6. The correct factor is -0.57 and CN2a = 72.4. Runoff is too high on gentle land.

2. **Lines 411-413: wrong sign in the runoff denominator.** The code divides by `P+0.2*S+S+M`. With initial abstraction 0.2S the denominator is `P-0.2*S+S+M`, that is `P+0.8*S+M`; with M = 0 this is the standard curve number equation. All three branches have the error, so every non-zero runoff is too low. Input: P = 100 mm, S = 100 mm, M = 0. The code's formula gives 29.1 mm; the correct value is 35.6 mm.

3. **Lines 411-413: the wet condition is shadowed.** The second branch tests `P5>35` with no upper limit, so it also takes days with `P5>52.5`. The wet-soil branch (`sr3`) runs only when P is below `0.2*sr2`. The second branch should require `P5<=52.5`. Input: P = 60, P5 = 60, CN2a = 75. The code uses S = 84.7 mm, not the wet value 36.8 mm, so runoff after heavy rain is too low.

4. **Lines 219-231, 234-274: missing land cover becomes water.** Dynamic World masks cloud. `unmask(0)` turns pixels with no clear view in the window into class 0 (water), whose CN2 is 0, so their runoff is 0. They still count in the area divisor. Missing pixels should be filled from a longer window or excluded from both. Input: a cloudy July fortnight with heavy rain over cropland; the unseen pixels report zero runoff.

5. **Lines 355-369: the antecedent rain window is wrong.** For the day `[base-i-1, base-i)`, `P5` sums `[base-i-4, base-i)`: that day and only three days before it. It should be the five preceding days, excluding the day itself. Input: 60 mm on one day after a dry week. P5 is 60 and not 0, so the day is not treated as dry, and M is also inflated. Rain four or five days earlier is ignored.

6. **Lines 435-456: pixel area is taken as 900 m2.** The image is in EPSG:4326 at scale 30, where a pixel is about 30 m by 30*cos(latitude) m on the ground. The code multiplies by 30*30 and divides by the true `feat.area()`. It should use `ee.Image.pixelArea()`, or an area-weighted mean. Input: any watershed at 28 N; the depth is about 13% too high (about 4% at 15 N).

7. **Lines 213-215, 352-360, 430, 460: one day too many in each period.** The list 0..14 has 15 days, from `start-1` to `end-1`, but periods advance by 14 days. The day before each start is counted in both periods. Annual runs count 365 days with a 364-day step, so year starts also drift earlier. The lists should end at 13 and 363, with calendar-year annual steps. Input: a storm the day before a period starts appears in two columns.

8. **Line 64: no update within the same year.** An existing layer is extended only if its end year is earlier than the requested end year. It should compare dates. Input: a fortnightly layer ending 2024-07-10 and a request to 2024-12-31. Nothing is computed, and the old layer is returned without the remaining monsoon fortnights.

9. **Lines 188-191, 444-456: edge pixels are lost.** The DEM is clipped before the slope is computed. Slope needs neighbouring pixels, so pixels along the region's (or chunk's) boundary are masked, and so is their runoff. The sum omits them but the divisor is the full area. Slope should be computed before clipping. Input: a small watershed on the region's edge; its depth is slightly too low.

10. **Lines 234-275: snow and ice has no curve number.** Dynamic World class 8 falls through to CN2 = 0, so runoff is 0; the lines for it are commented out. It should have a curve number or be excluded from the area. Input: a Himalayan watershed mostly labelled snow in a winter fortnight with rain; reported runoff is near zero.
