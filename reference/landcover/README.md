# Clouds that QA60 misses in the land cover of 2022-23

The project masks Sentinel-2 clouds with `QA60`. From February 2022 to January 2024 this band marks almost no clouds ([#915](https://github.com/fplaunchpad/core-stack-backend/issues/915)). This measures what that does to the land cover of one tehsil, Chintamani.

The project's own functions (800ff992) run twice on Earth Engine, with their mask and with Cloud Score+ (`cs_cdf` below 0.6 is cloud) in place of `QA60`. The last two steps, the interpolation and the choice of the nearest cluster, run in `compare.py`, as they are too heavy for one request. 2020-21, when `QA60` worked, shows how much any other mask changes.

500 random points a year, on land that the published v2 map calls cropland:

| | 2020-21 | 2022-23 |
|---|---|---|
| Rerun with the project's mask gives the published v2 class | 479 | 500 |
| Class changes with Cloud Score+ | 14.0% (11 to 17) | 38.2% (34 to 42) |
| Single crop, share now and with Cloud Score+ | 24.2%, 24.0% | 33.8%, 23.2% |
| Triple crop | 19.2%, 20.4% | 19.0%, 30.2% |
| Mean cropping intensity | 1.95, 1.96 | 1.85, 2.07 |

The other use of the mask, in the cleaning of built-up land, water, crops and trees, hardly matters: these steps only take images with less than 10% clouds. Of 1,600 points, 4 cross one of the thresholds in 2022-23.

Limits: this is one tehsil and one other mask. Cloud Score+ is not the truth, and the clusters were made with the project's mask. The temporal correction of v3 is not rerun; the rerun gives the published v3 class at 479 of the 500 points of 2022-23.

To run: extract `computing/lulc` and `utilities/constants.py` of the project into a folder with stand-ins for `nrm_app.settings` and `computing.config_loader`, set `CORESTACK_SRC` to it and `CORESTACK_KEY` to the key file, then run `clusters.py`, `sample.py`, `series.py qa60 2022` (and `csp`, `2020`) and `compare.py`. `pts.json` has the points. It takes about 13 EECU-hours.
