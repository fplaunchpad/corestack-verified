# What did we establish?

23 December 2026 · Apple silicon · macOS 26.6.1. These are local experiments. See the [run instructions](README.md) and [synthetic outputs](results/fixture/).

| Input | Check | Observed |
|---|---|---|
| Eight synthetic GeoTIFFs and four polygons | Vox mask and export against [selected CoRE Stack functions](https://github.com/core-stack-org/core-stack-backend/blob/d5cdc25d74709680d4616a6344f4fd75a90a5520/computing/cropping_intensity/cropping_intensity_local.py) and [worksheet writer](https://github.com/core-stack-org/core-stack-backend/blob/d5cdc25d74709680d4616a6344f4fd75a90a5520/stats_generator/utils.py) | 200 numeric attributes within 1e-12, equal geometries, CRS and IDs, equal headings and 204 exact worksheet cells with either Lean backend |
| Same fixture | Change the tile width to 1, 3, 7 | Identical audits. Each run also compares all seven integer totals per watershed-year against Lean. |
| Chintamani, 114 published watershed summaries × nine years | Read decimal tokens, rescale to integers, compute totals in Lean, divide in Vox | 1,026 ratios. Maximum absolute error from published ratios 4.440892098500626e-16. Both backends produced identical CSVs and HTML. |
| Same aggregate layer | Compare the first six years with all nine using rounded published ratios | Seven strict slope reversals and two Mann–Kendall label changes. All 114 rows match the independent reference within 1e-12 and all labels match exactly. |

A hectare cropped in two years contributes once to the period union. Adding later years can change an earlier ratio even if its numerator stays fixed. The trend experiment holds the published union fixed and changes the years in the test. A new union would answer a different question. The slope is Sen’s median pairwise slope. The original Mann–Kendall test uses a tie correction, continuity correction and a two-sided 5% threshold. The comparison is exploratory, without a multiple-testing correction.

## Which claims survive a change to the program?

[Lean](native/Crop.lean) checks concatenation, invariance under permutation of histories, the bound of three crops per ever-cropped cell and the effect of extending an existing history. These concern a pure reduction over natural numbers. Neither the membership of a cell in a polygon nor the global uniqueness of its history is proved. The published-area replay bypasses that reduction. It uses the weighted sum on supplied areas.

[Vox](native/bounds.ml) checks contracts on 63-bit integers for tile progress, byte ranges, row indexing, class weights, missing counts, safe accumulation and equality of the supplied components of a grid axis. To see what the checker rejects, compare [ignored origin](results/reject_shift.ml.txt), [overflow before comparison](results/reject_overflow.ml.txt) and [no-data counted as triple crop](results/reject_missing.ml.txt). The origin counterexample uses a six-column grid with 10 m cells and origins 500000 and 500001. The runtime also rejects a shifted grid. File decoding, converting floats to words and wiring the comparisons into the pipeline are trusted.

## Limits and next experiment

[Raster](native/raster.ml) supports a single uncompressed little-endian 8-bit strip with classes 0–13, optional no-data 255, north-up pixel-is-area EPSG:32643 metre grids. [Geometry](native/geo.ml) supports closed 2D polygons, holes and multipolygons with a centre rule. It assumes valid topology. Boundary ties, reprojection, geographic weights, compression, arbitrary nodata conventions, rotation and streaming need separate work. Data are memory resident. Only use trusted inputs.

[Export](native/export.ml) writes a single-layer GeoPackage and a single annual worksheet via the sqlite3 and zip utilities. [Audit records](results/fixture/audit.json) distinguish no observations and zero denominators from genuine zeros. Coverage can still bias the period union. [Statistics](native/stats.ml), rounding, floating-point division and the export formats have empirical checks. No theorem relates the two compilers or the independent loop.

The next decisive experiment needs versioned IndiaSAT rasters, boundaries, original run parameters, class dictionary and matching report from a real tehsil. Start with per-cell mask disagreements. A match on published summaries alone cannot validate these steps.
