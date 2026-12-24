# Findings

All in `code/run_off.py`. In the examples, CN2a = 75, so S1 = 201.6, S2 = 84.7 and S3 = 36.9 mm.

1. **Lines 231, 233-275: cloud gaps become water.** `unmask(0)` turns pixels with no Dynamic World label in the period into label 0, which is water. Water gets CN 0 and so no runoff. A gap should stay missing or use land cover from a longer window. Input: a monsoon fortnight with cloud over the whole watershed gives 0 mm runoff, however much rain fell.

2. **Lines 191, 305-307: slope in the wrong unit.** `ee.Terrain.slope` returns degrees, but `1-2*exp(-13.86*slope)` needs a fraction (m/m). It should use tan(slope). Input: a 1 degree slope with CN2 = 75. The code gives a factor of about 1 and a CN of 79.6; the right factor is -0.57 and the CN 72.4. Almost all gently sloping land gets the steep-land correction, which overstates runoff.

3. **Lines 411-413: sign error in the denominator.** All three branches divide by `P+0.2*S+S+M`. With initial abstraction 0.2S the formula is (P-0.2S)(P-0.2S+M)/(P-0.2S+S+M), so the denominator is P+0.8S+M. Runoff is understated whenever it is positive. Input: P = 40, S = 84.7, M = 29.6 gives 7.1 mm instead of 8.9 mm.

4. **Lines 412-413: the wet class is tested too late.** The second branch accepts every P5 > 35, including P5 > 52.5, so S3 is used only when the second branch fails, for example when P < 0.2*S2. The second branch needs P5 <= 52.5. Input: P5 = 60, P = 30 uses S2 and gives 4.1 mm; the wet class gives 11.6 mm with the code's own formula.

5. **Lines 355-364: antecedent rain includes the day itself and spans four days.** The window is [base-i-4, base-i), while the day being computed is [base-i-1, base-i). P5 should be the five days before that day. Input: 40 mm after a dry week. P5 is 40 instead of 0, so the code picks the average class and gives 7.1 mm. The dry class has 0.2*S1 = 40.3 mm, so runoff should be 0.

6. **Lines 213-215, 352-360, 430, 460: periods overlap by a day.** Each period sums 15 days (annual 365), from start-1 to start+13, but the next starts 14 (364) days later. Each period includes the day before its label, and that day is counted twice. Input: start 2023-07-01 covers 30 June to 14 July; the next, labelled 2023-07-15, covers 14 to 28 July. A storm on 14 July is in both.

7. **Lines 441-456: fixed pixel area.** Each pixel counts as 900 m2, but the grid is EPSG:4326 at a nominal 30 m, where a pixel's true area is about 900*cos(latitude). The volume is then divided by the true polygon area, so depth is too large by 1/cos(latitude). It should use `ee.Image.pixelArea()` or an area-weighted mean. Input: uniform 100 mm runoff at 28 N is reported as about 113 mm.

8. **Lines 213, 460-461: annual periods drift.** The next year starts 364 days after the last, not on the same calendar date, so labels move back one day each ordinary year and two each leap year. It should advance by one calendar year. Input: start 2017-07-01 gives labels 2018-06-30, 2019-06-29, 2020-06-27. Later "years" therefore no longer match the July to June year.

9. **Lines 371-397: M does not match the runoff formula.** `0.5*(-S+sqrt(S^2+4*P5*S))` assumes no initial abstraction, while runoff uses 0.2S. The matching form is 0.5*(-1.2S+sqrt(0.64S^2+4*P5*S)), floored at 0. M, and so runoff, is overstated. Input: S = 100, P5 = 50 gives M = 36.6 instead of 21.2.

10. **Lines 188-191, 444-456: edge pixels lose their runoff.** The DEM is clipped before the slope is computed. Slope needs neighbouring pixels, so it is masked along the outer boundary, and so is runoff there. The sum omits those pixels, but the division uses the full area. Slope should be computed first, then clipped. Input: a single small watershed with uniform runoff is understated by roughly its boundary-pixel share.

11. **Lines 362-364, 401-402, 433: missing rain counts as no rain.** Daily rain is the sum of whichever hourly images exist, with no check for 24, and the period sum skips masked days. Incomplete totals should be missing or marked as lower bounds. Input: steady rain of 2 mm/h on a day with only 12 hourly images gives 24 mm instead of 48 mm, and runoff is too low with no sign of it.

12. **Lines 234-267: water and flooded vegetation get CN 0.** Labels 0 and 3 produce no runoff but stay in the area divisor. Rain on open water or saturated ground runs off almost entirely, so CN should be near 100, or these pixels should be left out of both sum and area. Input: a watershed half covered by flooded paddy (label 3) with 100 mm rain in a day reports no runoff from that half.
