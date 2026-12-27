# Pipeline D: what looks wrong in CoRE Stack

For revision `d5cdc25d`. File names are in `computing/forest_additionality/`. Every run used the project's own code from the checkout, with a stand-in for GDAL on `rasterio`. "Chik Ballapur" is a run on the real maps of the district. Nothing in the repository calls `forest_additionality`, so all of this affects runs by hand only.

We looked in `reference/findings/findings.csv` and in the issues of our fork. The method, VT0007, was read only as `PIPELINE_GUIDE.md` and `udefarp_methodology.md` describe it, and not in the original.

## New

**1. A map in which one pixel is full is almost never written.** `AllocationTool.py:416-427`, `455-466`, `AT_PRE_CNF.py:14`, `AT_PRE_VP.py:14`.
The scaling is repeated at most four times. That is enough when no pixel reaches its area, and hardly ever otherwise. Two classes of 10 pixels, with rates of 0.1 and 0.5:

| Amount, ha | Passes needed | With the default |
|---|---|---|
| 0.72, no pixel full | 1 | map |
| 0.80 | 37 | no map |
| 1.00 | 24 | no map |
| 1.20 | 19 | no map |

All of these amounts fit, as there is room for 1.25 ha. When the fourth pass does succeed, the result is thrown away as well: the loop allows `iteration_count <= max_iterations`, so it ends with 4, and the test after it asks for at most 3. With 15 pixels at a rate of 0.3, one at 0.5 and an amount of 0.6875 ha, a limit of 3 gives no map. A limit of 4 also makes four passes and writes it.
*Known in part.* Issue 202 says that no map is written when the scaling does not converge, and that an old one is then used. New is that this is the usual case once a pixel is full, and that the last pass is lost. PR 203 turns the message into an error, so such runs would stop.
*Tried to refute:* it does not happen in Chik Ballapur, where the highest density is 22% of a pixel. It needs an amount that is large against the forest at the edge.

**2. A metre in the distances is not a metre on the ground.** `GEE_Manager.py:613`, `732`.
The maps are moved to EPSG:6933, which keeps areas and not lengths. A pixel of 25 m by 25 m is, on the ground:

| Latitude | East to west | North to south |
|---|---|---|
| 8° | 28.6 m | 21.9 m |
| 13.6°, Chik Ballapur | 28.0 m | 22.3 m |
| 20.5°, Odisha | 27.0 m | 23.1 m |
| 28° | 25.5 m | 24.5 m |
| 34° | 23.9 m | 26.1 m |

So the same distance east of a clearing and north of it can be in different classes. At 8° the two differ by 31%. The guide says that the maps are in EPSG:32644 (`PIPELINE_GUIDE.md:120`), where this error is small in its zone.
*Tried to refute:* the threshold is measured with the same distances, so a common factor would cancel. The difference between the directions does not. For areas EPSG:6933 is the better choice.

**3. A share of exactly 99.5% can be missed.** `VulnerabilityMap.py:65-71`.
The shares of the bins are divided first and then added, in floating point. With 35 losses at 25 m, 164 at 50 m and one at 80 m, the first two bins have 199 of 200, which is 99.5%. The code takes the next bin and gives 87 m instead of 62 m. Adding first and dividing once avoids it. It needs a number of losses that is a multiple of 200, so it is rare.

**4. The threshold stops the run when all losses are at one distance, or there are none.** `VulnerabilityMap.py:60-71`.
With 50 losses at 25 m: `ValueError: attempt to get argmax of an empty sequence`, as there is one edge and no bin. Without a loss: `ValueError: zero-size array to reduction operation minimum`. The second is noted in our catalogue. A related effect: the last bin includes its upper end, so with 198 losses at 25 m and two at 50 m the code gives 37 m, though only 99% lie below 50 m.

**5. If no pixel that can lose forest has a rate above 0, a map of NaN is written.** `AllocationTool.py:255`, `270`, `290`, `416-423`.
All rates are 0, the ratio is infinite, and infinity times 0 is NaN. The comparison with 1.00001 is then false, so the loop ends after one pass and the map is written without a message. Run with two classes at rate 0 and an amount of 0.7 ha: every pixel is NaN.
It can also happen in the application: with losses at 25 m and 55 m, and all the forest that is left at 1,000 m, where none was lost. A run of the functions gives NaN in both stages. Posted as #990.

**6. The guide says that the scaling is skipped below 1. It is not.** `PIPELINE_GUIDE.md:377-379`.
When the amount is smaller than the first sum, the loop does not run, but `AllocationTool.py:423` and `463` multiply by the ratio all the same. In Chik Ballapur the application has such a ratio, and its total is 887.456 ha for an amount of 887.456 ha. Someone who follows this note could scale twice.

**7. Deep inside a very large forest the distances are wrong.** `GEE_Manager.py:695-732`.
The distances are calculated in blocks of 1,024 pixels with 100 more on each side. If such a window has no clearing at all, `distance_transform_edt` has nothing to measure to. On a made-up map of 1,500 by 2,600 pixels of forest with one clearing in the last column, a pixel that is 67 km from it gets 25 m, the highest class. If a window has a clearing, every distance below 2,500 m is right.
*Tried to refute:* the window is at least 28 km wide away from the borders of the map, and everything outside the district counts as clearing. In Chik Ballapur the blocks and one single calculation agree on every pixel. We know of no district where it happens.

## Known, with new figures from Chik Ballapur

- **Classes at the edge are merged** (issue 202, PR 203; `VulnerabilityMap.py:174`). With 2005, 2010 and 2015 the threshold is 137 m, and pixels at 35 m get class 25, which is read again as 25 m and becomes class 30. That is 57,188 forest pixels in the test (7.5%) and 59,582 in the application (7.7%). The density at 35 m is 1.8 times too high and at 25 m 6% too low, and 5% of the loss lies in the wrong place. With 2010, 2015 and 2020 the threshold is 112 m, no pixel is affected, and code and rule agree.
- **The area check reads the wrong map** (issue 202). It gives 691 ha predicted and 6,846 ha seen, a relative error of -90%. For the later years: 464 ha, 5,698 ha and -92%.
- **The border counts as an edge of the forest** (issue 236). With the real forest around the district, 1,314 of 747,347 forest pixels in 2005 get a larger distance, and 1,299 another class. The threshold stays at 137 m. So the effect is 0.2% here, where little forest crosses the border.
- **A class without a rate** (issue 237) does not occur in either run. We repeated the case of the issue: class 7 between 5 and 9 gets the rate of 9, and a class above all others stops with an `IndexError`. The corrected table is written to a second file that nothing reads.

## Looked at, and not a fault

- *The test uses losses from its own test period,* since the threshold comes from the whole time. The guide gives this as the method.
- *Losses outside the district are in the amount.* The maps have no forest there: 0 pixels.
- *Pixels are lost at 25 m.* None is, see [boundary.md](boundary.md).
- *Class and division do not fit in 16 bits.* The largest number is 30,999, and 32,767 fits. Divisions of 1,000 and more would be mixed with the next class, but there is one division.
- *Floating-point limits of the classes.* For whole distances none differs from the exact limit, for thresholds from 37 to 5,000 m.
- *A gap in the land cover counts as loss* (`GEE_Manager.py:145`, `195`). True of the code, but the four maps have no gap, so we could not show it on data.
- *The same map is used for calibration and for the whole time.* Both start in the same year, so they have to be equal.
