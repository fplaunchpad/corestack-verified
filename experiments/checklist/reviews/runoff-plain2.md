# Findings

All in `code/run_off.py`.

1. **Lines 191, 305-307: slope in degrees used as a fraction.** `ee.Terrain.slope` returns degrees, but the slope correction `1-2*exp(-13.86*slope)` takes rise over run. It should use `tan(slope in radians)`. Any slope above about 0.3 degrees gets almost the full steep-land correction. Input: 1 degree, CN2 = 75. The code gives a factor of 1.0 and CN 79.6; the correct factor is -0.57 and CN 72.4. Runoff is too high on gentle land.

2. **Lines 219-231, 234-276: pixels with no land cover become water.** `unmask(0)` gives pixels with no Dynamic World observation the value 0, which is the water class, so CN is 0 and runoff is 0. The gap should be filled from a longer period, or excluded from both the sum and the area. Input: a monsoon fortnight where cloud hides half of a cropped watershed. That half adds no runoff, but its area stays in the divisor at line 456.

3. **Lines 411-413: the wet-condition curve number is almost never used.** The `P5>35` branch comes before the `P5>52.5` branch and has no upper limit, so it takes the very wet days too. It should require `P5<=52.5`, or be tested second. Input: CN2a = 75, P = 50 mm, P5 = 60 mm. The code uses sr2 and gives about 12.7 mm; with sr3 the same formula gives about 25.2 mm.

4. **Lines 355-369: antecedent rain includes the day itself and covers too few days.** The window runs from `base-i-4` to `base-i`: the event day and only three days before it. It should be the five days ending when the event day starts, `base-i-6` to `base-i-1`. Input: 60 mm on one day after a dry week. P5 becomes 60 instead of 0, so dry soil is treated as wet, and M is also too large.

5. **Lines 411-413: wrong sign in the runoff denominator.** With `Ia = 0.2S`, runoff is `(P-Ia)(P-Ia+M)/(P-Ia+M+S)`, so the denominator is `P-0.2S+S+M`. The code has `P+0.2S+S+M` in all three branches, so runoff is always too low. Input: P = 50, S = 100, M = 0. The code's expression gives 900/170 = 5.3 mm; the correct value is 900/130 = 6.9 mm.

6. **Lines 213-215, 352-360, 430, 460: periods start a day early and overlap.** Each period sums 15 days (365 if annual), ending the day before `f_end_date`, but the next starts only 14 (364) days later. Input: start 2023-07-01. The first fortnight sums 30 June to 14 July; the second, labelled 2023-07-15, sums 14 to 28 July. Rain on 14 July counts twice. Annual starts also drift earlier each year. Sum exactly the days from each start to the next.

7. **Lines 435-456: pixel area is taken as 900 square metres.** The image is in EPSG:4326 at scale 30, and `reduceRegions` keeps that projection. Those pixels are equal in degrees, so their ground area is about `900*cos(latitude)`. The sum is then divided by the true area. It should multiply by `ee.Image.pixelArea()`. Input: a watershed at 28 degrees N with 100 mm of runoff everywhere gives about 113 mm.

8. **Lines 234, 237, 244, 247, 254, 257, 264, 267: water and flooded vegetation yield no runoff.** Classes 0 and 3 get CN 0, and every branch then ends at 0 or no value. Water and saturated land should have a CN near 100, or be left out of the area as well. Input: 100 mm in a day on a watershed that is 30% flooded paddy. That 30% adds nothing, though it sheds nearly all its rain, and the average is too low.

9. **Lines 371-397: antecedent moisture leaves out the initial abstraction.** `M = 0.5(-S+sqrt(S^2+4*P5*S))` holds for `Ia = 0`, but runoff uses `Ia = 0.2S`. The matching form is `0.5(-1.2S+sqrt(0.64S^2+4*P5*S))`, with a minimum of 0. Input: S = 100, P5 = 50. The code gives M = 36.6 mm instead of 21.2 mm, which raises runoff.

10. **Line 64: an update within the same calendar year is skipped.** New periods are computed only if the existing end year is less than the requested end year. The full dates should be compared. Input: a fortnightly asset that ends on 2024-06-15 and a request up to 2024-12-31. Nothing is added, so the 2024 monsoon is missing from the returned layer and any total made from it.
