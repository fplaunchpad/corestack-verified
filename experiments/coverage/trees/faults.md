# Trees, patches and fringes: what looks wrong in CoRE Stack

At `d5cdc25d`. "New" means found neither in `reference/findings/findings.csv` nor by a search of the issues of our fork on 28 December 2026. The upstream issues were not searched. All runs use the project's own functions ([runs/faults.py](runs/faults.py), [runs/chintamani.py](runs/chintamani.py)), those for Earth Engine on a stand-in. Paths are below `computing/`.

## New

**1. Two answers to "is this forest?" in one figure.** `tree_health/ltp_stp/generate_ltp_stp_local.py:212-241` against `forest_fringe/forest_fringe_utils.py:40-48`. The patches take the most frequent *class* of three years and then ask whether it is trees. The fringe asks each year for trees first. Trees and plantation then stand against each other in the patches:

```
years 6, 8, 13 (trees, crop, plantation)   fringe: trees   patches: no trees
pixel of 25 m, 56% trees, 44% crop         patches: no trees
```

The loss in the fringe layer is a code of the patches, counted on the trees of the fringe. Chintamani, 2017 to 2019: 624 ha are trees only for the fringe and 310 only for the patches, of 35,753. `tree_health/local/overall_change_local.py:165-167` joins its classes before the vote, and says why. `ccd_local.py:120-134` and `canopy_height_local.py:130-143` do not. *Tried to refute.* The middle year at a tie may be meant. That does not explain why plantation counts against trees. Effect: about 2% of the forest, more where plantations are.

**2. A large forest has no fringe when little of it is near the watershed.** `forest_fringe/forest_fringe.py:157-172`. The forest is cut 100 m outside the watershed before the limit of 1 ha is applied. A forest of 3.96 ha that enters a watershed by 60 m: the layer has a ring of 0 ha there, and the rule 0.36 ha. *Tried to refute.* The 100 m do protect the ring from the cut: no false edge comes inside. Only the size is wrong. In Chintamani on 30 m it is small: 19.5 of 26,673 ha, in 62 of 114 watersheds, at most 1.0 ha in one. #477 is the same for districts.

**3. Shrubs near the border of a watershed look at trees whose circle is cut.** `tree_in_grassland/tree_in_grassland_utils.py:64-85`. The land cover is cut 110 m outside the watershed. A tree 75 m outside then has only a part of its circle of 100 m, and the share of shrubs is taken over that part. In a made-up case 3 shrub pixels get code 2 and with all land none does. *Tried to refute.* For trees inside the watershed 110 m is enough. In Chintamani 120 of 38,894 pixels with a code differ, not counting the border of the tehsil. A margin of 210 m would do.

**4. Class codes of the change maps may be averaged before they are used.** `change_detection/change_detection.py:75-81` with `tree_health/gee/overall_change.py:131-146`. **By the documentation as we know it, not run on Earth Engine.** The change maps of 10 m are stored without a rule for their smaller copies, and the default is the mean. The overall change then asks for 25 m, for which Earth Engine takes the copy of 20 m. A pixel there is the mean of four codes. One gained pixel with code 4 beside three with 0 gives 1, "trees stay". Chintamani, 2017 to 2025, ha:

```
                                     loss     stays    gain
change map, 10 m                     9,988    28,508   17,879
nearest pixel of 10 m                10,015   28,521   17,856
nearest pixel of 20 m, averages      7,438    18,684   15,108
the same, averages rounded           12,264   27,165   24,814
```

*Tried to refute.* All land cover maps are stored with `mode` (`lulc/clip_lulc.py:154`), so the authors know of it. The change maps are not. The assets themselves would settle it: their properties, or one tehsil at 10 m against the overall layer. #950 is about the local code and takes the nearest pixel for Earth Engine.

*Checked against the published layers of Chintamani on 28 December 2026, without a decision.* The layers are `overall_change_raster_chik_ballapur_chintamani` (25 m) and `change_chik_ballapur_chintamani_Deforestation` and `_Afforestation` (10 m), from the public map server. The first has 6,463 ha of loss, 14,020 of gain and 28,595 of trees that stay. The nearest pixel of the other two gives 10,079, 17,967 and 28,699, and averages of four give 18,809 for trees that stay, or 30,300 when they are rounded. No case fits. The 25 m layer also has 730 ha of loss where the 10 m map has no trees at the start, and 443 ha where trees stay, so the two seem to be of different years. We have no right to read the stored assets. Not reported.

**5. Density and height are averaged where two images overlap.** `tree_health/gee/ccd.py:84`, `canopy_height.py:84`. Low in one image and high in the other gives 0.5, which is in no class of the vectors. High and missing (1 and 2) gives 1.5. *Tried to refute.* The images are cut to their zones, so only pixels on a border of zones can be hit. #869 has the same fault in the scripts that make the images, and not these two places.

**6. The area of the fringe and the losses in it are measured in two ways.** `forest_fringe/forest_fringe.py:185-193` against `237-247`. The fringe has the area of the drawn ring, and the loss that of pixels of 30 m, of which two rows lie in a ring of 50 m. A square forest of 40 by 40 pixels, all lost: the ring has 23.00 ha and the loss in the ring 27.36 ha. The layer gives both areas, and the share of one in the other can be above 100%. *Tried to refute.* The shares are commented out in the code, so today only a reader who divides is misled. The README describes them.

**7. Trees without a density or height leave the layer.** A question. `tree_health/local/ccd_local.py:138-139`, `canopy_height_local.py:145-146`, and `updateMask` in the Earth Engine code. The class for "missing data" exists and is not used for them. The same as #475, in two other layers. Also, if a source file declares 0 as its value for no data, all land with low density disappears: `0 1 2` becomes `255 1 2`. We do not have the files and do not know what they declare.

**8. Two periods of the patches can be laid on each other wrongly.** `tree_health/ltp_stp/generate_ltp_stp_local.py:378-380` and `generate_ltp_stp_change_local.py:61-93`. A district without trees gets no file, so the map of the zone is smaller. The change then stops with an error, or, if both maps have the same size by chance, compares different places: three districts with trees in b and c, then in a and b, give 1, "stays", everywhere. *Tried to refute.* It needs a whole district without a tree pixel at the edge of its zone, which we do not expect. The code never compares the corners of the two maps. #266 names the skipped file for another fault.

**9. Fill value of GLC-FCS30D counts as land without forest.** `forest_additionality/GEE_Manager.py:109-147`. 0 is recoded to 36 and then to 0, "not forest", and other unknown numbers have no data. A gap in the later year is then a loss. *Tried to refute.* The maps of our test district have no 0 in 2005 to 2020. Small. The message at `:102` also promises 1985 to 1995, and the code has only 2000 to 2022.

**10. Size in a UTM zone.** `generate_ltp_stp_local.py:389-397`. In the middle of a zone areas are 0.08% too small. A patch of 1.0004 ha at 18.813° north is small in the code. It needs a patch within 0.08% of the limit, which for 17 pixels is a belt of about 15 km. Very small.

## A question of science

**The fringe is nearly the whole forest.** In Chintamani 94% of the area of large patches lies within 50 m of land without trees (30 m, 26,673 of 28,522 ha), and still 82% when openings below 1 ha are ignored. Then "loss in the fringe" says little more than "loss". Whether this holds in dense forest needs another tehsil.

## Known, seen again

- [#477](https://github.com/fplaunchpad/core-stack-backend/issues/477) patches cut at districts. [#475](https://github.com/fplaunchpad/core-stack-backend/issues/475) stable forest without health data is "unchanged", in both versions. [#270](https://github.com/fplaunchpad/core-stack-backend/issues/270) lost columns of the fringe layer. [#911](https://github.com/fplaunchpad/core-stack-backend/issues/911) comment on three years. [#950](https://github.com/fplaunchpad/core-stack-backend/issues/950) loss that vanishes at 25 m. [#231](https://github.com/fplaunchpad/core-stack-backend/issues/231) and [#283](https://github.com/fplaunchpad/core-stack-backend/issues/283) what trees among shrubs become. [#909](https://github.com/fplaunchpad/core-stack-backend/issues/909) scale missing in a folder name.
- [#489](https://github.com/fplaunchpad/core-stack-backend/issues/489) mixed periods: in the fringe layer too. Loss is from 2017 to 2024 and degradation from 2017 to 2023 (`utilities/constants.py:416-420`), on trees of 2017 to 2019. Only read.

## Asked by the catalogue

- *213, is the order meant?* It has no effect when loss and gain come from the same years on one grid. See rule.md, section 6.
- *212, can a mean give a class that is no whole number?* Yes, fault 5.
- *217, can a patch be split at a district?* Yes, #477. *207, can a patch be missed?* Yes, fault 2.
