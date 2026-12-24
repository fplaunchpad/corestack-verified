# Findings

1. **`code/run_off.py` 411-413: wrong sign in the runoff denominator.** The numerator uses P - 0.2S, but the denominator is `P+0.2*sr+sr+m`. With initial abstraction 0.2S it should be `P-0.2*sr+sr+m`, that is P + 0.8S + M. Every wet-day runoff is too low. Input: P = 100 mm, S = 100 mm, M = 0 gives 6400/220 = 29.1 mm; the correct value is 6400/180 = 35.6 mm.

2. **`code/run_off.py` 191, 305-318: slope in degrees used as a fraction.** `ee.Terrain.slope` returns degrees, but the factor `1-2*exp(-13.86*slope)` expects metres per metre. It should use tan(slope). The factor reaches about 1 by half a degree, so nearly all land gets the maximum steep-slope increase. Input: a 1% slope (0.57 degrees) with CN2 = 55 gives about 61.5; the correct value is about 50.2.

3. **`code/run_off.py` 355-367: antecedent rain has the wrong days.** `P5` sums `[base-i-4, base-i)`, which is four days including the runoff day itself (`[base-i-1, base-i)`). It should sum the five days before that day. Rain is counted both as P and as prior wetness, in the class test and in M. Input: five dry days, then 60 mm. P5 is 60, so the dry class is skipped; it should be 0, dry.

4. **`code/run_off.py` 411-413: the wet class is shadowed.** `P5>35` is tested before `P5>52.5`, so wet days take the average retention `sr2`. The wet branch is reached only when P is below `0.2*sr2`. The middle test needs `P5<=52.5`. Input: CN2a = 80, P = 60 mm, P5 = 80 mm uses S = 63.5 mm instead of about 27.6 mm, giving too little runoff.

5. **`code/run_off.py` 215, 352-359, 430, 460: periods overlap by a day.** Offsets 0 to 14 cover 15 days, from start-1 to end-1, while the next period starts only 14 days later. The list should stop at 13 (363 for annual). Input: start 2023-07-01 covers 30 June to 14 July; the next period, labelled 2023-07-15, covers 14 to 28 July. Rain on 14 July is counted twice, and 30 June is outside its period.

6. **`code/run_off.py` 222-231, 274-275: missing data becomes zero runoff.** `unmask(0)` turns pixels with no land-cover observation into class 0 (water), and missing soil into 0. Both get CN 0 and no runoff, yet the whole watershed area is still the divisor (455-456). They should stay missing, or be filled from a longer period. Input: a monsoon fortnight with half a watershed always under cloud reports roughly half the true runoff depth.

7. **`code/run_off.py` 234, 237, 244, 247, 254, 257, 264, 267: water yields no runoff.** Water (0) and flooded vegetation (3) get curve number 0. Retention `25400/CN-254` is then invalid, and no branch gives positive runoff. Saturated surfaces should have a curve number near 100, or be excluded from both volume and area. Input: 100 mm of rain on a watershed that is 20% reservoir: the reservoir adds 0 mm rather than nearly 100 mm.

8. **`code/run_off.py` 435-444, 455-456: fixed pixel area.** Each pixel counts as 900 m2, but the grid is EPSG:4326, where a nominal 30 m pixel covers about 900 x cos(latitude) m2. The sum is then divided by the true `feat.area()`. It should use `ee.Image.pixelArea()` or an area-weighted mean. Input: uniform 10 mm runoff at 30 degrees north is reported as about 11.5 mm.

9. **`code/run_off.py` 213, 460-461: annual periods drift.** Each year starts 364 days after the last, so the start slips one day a year, two across a leap day. It should advance by one calendar year. Input: a start of 2017-07-01 gives columns 2018-06-30, 2019-06-29 and, by the eighth, 2024-06-22. Late-June monsoon rain is then assigned to the wrong hydrological year.

10. **`code/run_off.py` 362-364, 401-402: missing rain hours count as dry.** Daily rain is the sum of whichever hourly images exist, with no count check. A day with gaps should be missing or flagged as a lower bound. Input: 24 hours at 4 mm/h with 12 images absent gives P = 48 mm instead of 96 mm, and runoff is understated without notice.
