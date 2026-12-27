# Change of land cover: a second program, the project's code and the published layers

CoRE Stack compares the most common class of the first three years with that of the last three, for six themes. We checked our definition, `native/change/change_spec.ml`, on Chintamani (114 watersheds, 14.6 million pixels) in three ways. 27 December 2026; project code at d5cdc25d.

| | Result |
|---|---|
| `second.py`, our second program, and the project's local code | same code on every pixel; 4,446 areas agree within 0.2 m2 |
| The two on all 7,529,536 combinations of six classes, missing data included | no difference |
| Published rasters, six themes | same code on every pixel, for 2017-19 against 2023-25 and no other years |
| Published areas, four themes | same as the project's code within 0.2 m2 |
| Published areas, Deforestation and ShrubChange | do not belong to the published rasters |

**The two odd layers.** The published areas of Deforestation add up to 7,887 ha of change, but the published raster has 10,048 ha. ShrubChange has 27,926 ha against 4,168 ha. No window of years from 2017 to 2025 and no rule for ties explains them. Their areas are whole numbers of pixels on the sphere, as the local code gives. They may come from an earlier run on other maps. We could not find out which.

**Earth Engine.** The published rasters take the smallest group number on every tie, as the local code does. The vectors, and so probably the rasters, come from the local code. So we asked Earth Engine itself, on constants ([script](earth_engine_ties.py), [output](earth_engine_ties.txt)). In 128 cases its mode takes the most frequent number, and the smallest of those on a tie. It counts 0 as a class, so it differs from the local code in 48 of the 61 cases with a 0. No pixel of a watershed of Chintamani lacks data, so this has no effect there.

The layers and the ties are on our fork as [#948](https://github.com/fplaunchpad/core-stack-backend/issues/948) and [#949](https://github.com/fplaunchpad/core-stack-backend/issues/949).

## Ties

A tie is three years with three different groups. The order of the group numbers then decides. Hectares:

| Theme | Change published in the raster | of which on a tie | Tie left out | Tie to the latest year | Tie to the largest number |
|---|---|---|---|---|---|
| Urbanization | 2,539 | 134 (5%) | -5% | -3% | -3% |
| Degradation | 4,868 | 871 (18%) | -18% | -5% | +3% |
| Deforestation | 10,048 | 1,909 (19%) | -19% | -11% | -12% |
| Afforestation | 17,987 | 1,135 (6%) | -6% | +1% | +1% |
| CropIntensity | 25,783 | 3,470 (13%) | -13% | +27% | +37% |
| ShrubChange | 4,168 | 444 (11%) | -11% | +2% | +59% |

The numbers differ between themes, so a pixel can be cropland in one theme and trees in another for the same three years. This happens to 1,653,225 pixels (16,078 ha, 11%) in one period or the other. 387 ha count as both farmland lost and trees lost.

## Years

Moving one or both periods by a year changes the totals by -27% to +15%. With single years in place of three, they change by -24% to +112%, and Deforestation and ShrubChange each vary by a factor of 2.6 with the pair of years. Even where the total is stable, the places are not: with 2018-20 against 2022-24 the total for Afforestation changes by 1%, but a quarter of its area is elsewhere. The maps of 2022-23 have cloud problems (`reference/landcover/README.md`), and all the late periods here except single years 2024 and 2025 touch 2022 or 2023. We did not measure how much of the variation is real.

## Files

`totals.txt` has the areas by theme and code, `project.txt` the comparison with the project's code, `published.txt` that with the published layers, `choices.txt` ties and years, `requests.tsv` the twelve downloads with time and SHA-256.

To run, from the top of the repository, with Python 3.12, rasterio 1.5.2 and geopandas 1.2.1:

```sh
I="native/build/india native/build/india/layer.zip"; W=native/build/change-data
sh reference/change/fetch.sh $W/published
python reference/change/second.py $I $W/second.csv
python reference/change/project.py .tools/core-stack-backend $I $W/second.csv $W/project $W/published
python reference/change/published.py $I $W/published
python reference/change/choices.py $I
```

In zsh, write `${=I}` for `$I`. Each takes less than half a minute.

The project uses a sphere for the ground area. Its areas are 0.6% larger than on the WGS 84 ellipsoid.
