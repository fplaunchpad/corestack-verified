# Changes left out of the main count, decided before any guard ran on them
2026-12-24 19:37 IST

All 18 correct changes agree with the fixed code on 400 generated inputs, and stay. All 36 faulty ones give a wrong figure on some input. Five are left out because that input is not one the project clearly produces:

- pixel_area 1/new3: needs a sinusoidal raster. No caller of this function passes one.
- pixel_area 2/undone3: needs pixels of 5 m or less. We know of no raster that fine in the project, but did not check them all.
- pixel_area 2/new2: needs a raster with rows from south to north. Some rain grids are stored that way, but we did not find one that reaches this function.
- water_season 1/new3 and 2/new2: take the fallback year wrongly. In the layer, area = union extent x k / 100 in every year, so each year gives the same extent.

Kept after a check: soil_area 1/new2 (needs an index with gaps; `validate_geometry` filters rows without resetting the index), soil_area 1/undone3 (pixels of about 10 m or 30 m, such as those Earth Engine writes), water_season 1/new2 and 2/new3 (ponds with equal figures; areas are multiples of 0.01 ha).

The real later version of soil_area adds a class on purpose. It is listed, not scored.
