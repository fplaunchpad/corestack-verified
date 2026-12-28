# Areas of classes: what looks wrong in CoRE Stack

Revision `d5cdc25d`. "New" means found neither in `reference/findings/findings.csv` nor by a search of the issues of our fork on 28 December 2026. The runs are in [runs](runs).

## New

**1. On Earth Engine, a gap in one year takes a pixel out of the area ever cropped, and the intensity is too high.** `computing/cropping_intensity/cropping_intensity.py:260-280`. The years are joined with `Or`, and a result of Earth Engine is masked where one of its inputs is masked. The yearly areas still count the pixel. With three crops everywhere, and half of the land masked in 2018 (`runs/run_gee.py`, a stand-in for Earth Engine):

```
                       local code and rule     Earth Engine code
area ever cropped      34.01 ha                17.00 ha
intensity 2017         3.0                     6.0
```

*Tried to refute.* It needs land cover images that are masked in different places in different years. In Chintamani 14 of 14.6 million pixels have no class, the same number in every year, and leaving them out moves nothing. Another module unmasks the same kind of map (`tree_in_grassland_utils.py:39`), so gaps were expected there. We have not seen a real case. That `Or` masks in this way is from the documentation as we remember it, and was not run.

**2. The crop and tree areas of soil health depend on the grid of the soil map.** ([#1005](https://github.com/fplaunchpad/core-stack-backend/issues/1005)) `computing/soil_health/soil_health.py:201-248`, `soil_health_helper.py:126`. The land cover of 10 m is reduced to the most frequent class of each cell of the nitrogen map, and then the cells are counted. The project's own functions on Chintamani, 2023 to 2025 (`runs/faults.py`):

| Cells | Crops, all | Crops, by watershed | Trees and shrubs, by watershed |
|---|---|---|---|
| 30 m | -0.6% | -8 to +2% | -6 to +4% |
| 100 m | +0.1% | -44 to +10% | -34 to +17% |
| 250 m | +2.7% | -69 to +32% | -76 to +41% |

The figure is in the stats sheet as `area_under_cropping_in_ha`, and the area short of a nutrient is a share of it (`stats_generator/mws_indicators.py:1750`). *Tried to refute.* The grid is right for choosing the soil cells. It is not needed for the area, which can be counted on 10 m. **We do not have the soil maps and do not know their grid**, so the size of the effect is open. A question.

**3. The stats sheet calls trees and shrubs "tree cover".** ([#1004](https://github.com/fplaunchpad/core-stack-backend/issues/1004)) `stats_generator/utils.py:927` renames `tree_shrub_area` to `area_under_tree_cover_in_ha`, and the data dictionary says "Area under tree cover in ha" (`public_api/data_dictionary/get_tehsil_data.json:5609`). A watershed with shrubs only gets 41.7 ha of tree cover in the sheet. In Chintamani, on 10 m, 10,253 of 55,903 ha are shrubs, and 6 of 114 watersheds have more shrubs than trees. *Tried to refute.* The name in the layer is right. The sheet of the tree change has a column with the same name for trees only (`utils.py:1924`). The README also says classes 6 and 12, and the code takes 13 too.

**4. A boundary in metres gives 0 ha of crops and trees in soil health.** `soil_health_helper.py:133-150`. The nutrients move the boundary to the grid of the map (`:61`), and the areas do not. The same square: 41.7 ha in degrees, 0.0 in EPSG:32644, without an error. *Tried to refute.* The tehsil boundaries are in degrees. Only a custom boundary (`roi`) can be in metres, and nothing on the way converts it. Whether anybody uploads one is not known. Small.

## Known, and seen again

- Two columns of the fringe layer are lost at the export: issue 270. In our run the export has 5 of 7 columns. This answers the note of entry 208.
- Plantation has no destination: issue 283. With made-up maps that also have land without a class, the parts are up to 0.96 ha short of a loss of 4.23 ha. This answers the note of entry 211.
- Old years keep the smaller area when a layer is extended: issue 21. This answers the note of entry 118.
- Areas on a sphere are 0.6% too large: issue 155. The published intensity layer of Chintamani has these areas, so it comes from the local code.
- Missing data becomes 0: issues 17, 475 and 952. The shared functions do it too: a watershed off the map gets 0.0 in every class.

## Refuted, or true only for made-up input

- *Two grids of equal size can be moved against each other*, the note of entry 338 (`local_compute_helper.py:1313`). True: with the second year moved by 0.4 cell, the area ever cropped doubles from 7.0 to 14.0 ha, without an error. All land cover maps here are on one grid, so no case is known. A check of the transform would close it.
- *A watershed half off the map has its percent from the half on the map* (`local_compute_helper.py:1177`). True, 100% in our run. The stream map is said to cover India.
- *Land without data in the last year counts as eligible and not gained* (`forest_additionality/FC_Change.py:52-56`). True for a code such as 255. The land cover it uses has a class nearly everywhere, and we did not count gaps.
- *Entry 201 counts pixels times one area.* Right, as the maps are in an equal-area projection.
- *Rounded geodesic areas of tiny pixels.* The rows of `_compute_row_area` agree with the closed formula to 1 in 10⁹.
- *The total of the stream order is taken at 10 m and the classes at 30 m* (`misc/stream_order.py:287`, `305`). The same watershed, so only the edge differs. Not measured.
- *The percent of a class with one value and with several values follow different code.* The same results.
