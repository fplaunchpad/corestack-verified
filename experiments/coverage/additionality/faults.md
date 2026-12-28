# Forest additionality: what looks wrong in CoRE Stack

Revision `d5cdc25d`. File names are in `computing/forest_additionality/`. "New" means found neither in `reference/findings/findings.csv`, in the [faults of pipeline D](../../pipelines/D/faults.md), nor in the issues of our fork on 28 December 2026, searched by words. All runs are in [runs/faults.py](runs/faults.py), with the project's own code and a stand-in for GDAL.

No task or URL calls this pipeline, so all of it affects runs by hand. Fault 1 is in the part that such a run uses. Faults 2, 3 and 4 are in functions that nothing calls.

## New

**1. Forest that grew back counts as forest, and VT0007 says that it does not.** `GEE_Manager.py:794`, called at `FinalClass.py:263-271`, and the distances at `FinalClass.py:229-251`.
In the method a pixel is forest in a later year only if it was forest in all earlier ones (Table 1 and section 5.2 of VT0007, version 1.0). A pixel that is lost by `T2` and forest again in `T3` stays lost. One that becomes forest after `T1` is never forest. The code takes the land cover of each year alone. In Chik Ballapur, in ha:

```
                        2005, 2010, 2015        2010, 2015, 2020
                        code       method       code       method
forest at the middle    47,530.5   41,163.0     48,212.7   40,684.5
forest at the end       48,212.7   36,353.4     58,006.0   36,921.6
lost start to end        8,874.6   10,355.8      7,503.8   10,608.9
lost middle to end       6,846.0    4,809.6      5,697.8    3,762.9
```

So the loss from which the yearly baseline is made is 14% to 29% below that of the method, and it is spread over 33% to 57% more forest. The threshold of 99.5% does not change.
*Tried to refute.* `PIPELINE_GUIDE.md` names VT0007 as its source, describes the test of two years and does not mention this. It may be a choice: a plantation is forest too. Part of the change is likely to be noise of the land cover maps, which the rule of the method then counts as loss for good. A question to the team, and the most important one here. The rule of pipeline D follows the code, and needs no change if it is given other states.

**2. The pixel with the highest risk gets class 2.** `VulnerabilityMap.py:203`, `239`.
The risk is moved to 1 to 2, and the last class ends below 2. The highest value is exactly 2, so it gets no class and keeps the number 2. With 30 classes:

```
risk     0   0.5   0.9   0.999   1.0
class    1   13    26    30      2
```

If a model gives 1.0 to many pixels, all of them are in the second lowest class. If no pixel has any risk, 0 is divided by 0 and the whole map is not a number.
*Tried to refute.* It does not happen when the largest value of the raster lies outside the district or the forest. The method says that the highest class is the highest risk (section 5.4.1). By a description of the file, UDef-ARP has the same fault. Nothing calls the function.

**3. The slope is almost 90° for a map in degrees, and wrong for pixels that are not square.** `GEE_Manager.py:870-874`.
The height in metres is divided by the width of a pixel in the unit of the file. The export of heights that is commented out above it (`GEE_Manager.py:583-585`) is in EPSG:4326. With 3 m of rise for each pixel of 30 m:

```
map in metres                          5.71
the same in degrees                   89.99
pixels 30 m wide and 20 m high         8.53    right 5.71
```

In the last line `numpy.gradient` gets the width first, but its first direction is north to south. A pixel without data is read as a height of -32,768 m, and its four neighbours get 89.9°.
*Tried to refute.* For square pixels in metres all is right, also after `resample_raster`. But that writes 8 bits, so heights would not survive it. The code has no check of the unit. The answer to the question in our catalogue is yes: the two are exchanged. Nothing calls the function.

**4. Without a whole cell, a piece of a cell is judged as if it were one.** `ModelEval.py:329-334`, `387`.
A cell is kept if it has more than 99.9% of the area of the *largest* one. If the district holds no full cell, the largest piece is always kept:

```
district of 285 pixels, cells of 400 pixels      one cell with 285 pixels
strip of 9 columns at the west side              one cell with 180 pixels
the same strip at the east side                  no cell
```

Chik Ballapur has 23 full cells of 10,000 ha. With the 100,000 ha of the method it has none, and the code would keep one, with 95% of its area. The third line differs as the last row of points has no closed cell.
*Tried to refute.* The comment in the code says "maximum size", so it is meant. The method asks for cells within the district (section 5.5). UDef-ARP has the same. No effect where a full cell exists. This part cannot be run from the pipeline ([#916](https://github.com/fplaunchpad/core-stack-backend/issues/916)).

## Small

- **A test that is never true.** `ModelEval.py:465` compares the file name `fmask` with 1, and not the map. It changes nothing, as the map that is written starts as a copy of the forest map, which has 1 there already. All eight cases give the right code. By its description UDef-ARP compares the map. This answers the question in our catalogue.
- **-1 stands for "no cell" and for a residual of -1 ha.** `ModelEval.py:451`. Read, not run.
- **The new map can lack its last row or column.** `GEE_Manager.py:617-624`. The size comes from a size that GDAL suggests for other pixels. Of 300 made-up maps 78 had one row or column more than needed and 2 lacked one with data. Chik Ballapur is right. The district does not reach the side of its map, as a rule.
- **Nothing eligible gives an empty share.** `deforestation_area_estimation.py:181-182` divides by an area of 0. `afforestation_area_estimation.py` guards the same step.
- **The check of the maps looks at size and pixel width only**, and not at the place (`FinalClass.py:279-292`). The distances of the middle and the end and the loss of the second period are not in its list (`105-112`). Read, not run. `deforestation_area_estimation.py:88-98` does compare the place.

## Questions of our catalogue, refuted

- *Would -1 lower the predicted sum of a cell?* It would, as only 0 is left out (`ModelEval.py:261`). But the density maps have no -1: all eight that pipeline D made on Chik Ballapur have 0 outside, and -1 only as the mark in the file.
- *Is a distance cut wrongly in floating point?* No, for all squares up to 3,000,000, which is 43 km.
- *Does GDAL take another pixel, as it moves maps with an approximation?* Not in 12.7 million pixels. Along a row of this projection the approximation is exact.
- *Do distances above 100 pixels go wrong at the side of a block?* They can. Pipeline D, fault 7: only deep inside a very large forest.

## Known, seen again

| Fault | Line | Issue |
|---|---|---|
| The last bin takes its upper end, and all losses at one distance give an error. `mrt_calculation` has it too | `VulnerabilityMap.py:109-120` | 984 |
| The area check reads the map of the application | `deforestation_area_estimation.py:52` | 202 |
| An error of 0 when nothing was lost | `deforestation_area_estimation.py:179` | 907 |
| Land outside the district is an edge of the forest | `GEE_Manager.py:626`, `723` | 236 |
| Distances are not those on the ground | `GEE_Manager.py:613` | 985 |
| The evaluation is never called, and one of its two classes stops at once | `MCT_PRE_CNF.py:41` | 916 |
