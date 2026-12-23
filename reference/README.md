# CoRE Stack cropping intensity | research prototype

After generating the report, open **Chintamani.html** offline. Select a watershed, inspect one year, then use the slope-reversal button. The HTML reads saved results. It does not run a compiler. The demo reports the 23 December 2026 retrieval of CoRE Stack’s Chintamani layer. It makes no claim about the accuracy of the maps.

## Two different experiments

1. **Published areas.** replay.py reads the public GeoJSON, scales the four reported area classes and union to integers at a common decimal precision, and passes them to the Lean executable. It computes the weighted numerator and both denominators. Python forms the ratios. For 114 watersheds × 9 years the maximum difference from the published intensity was 4.44e-16. All denominators were positive. The public data contain aggregate areas. This does not reproduce the original IndiaSAT pixels.
2. **From rasters to files.** pipeline.py generates eight small projected GeoTIFFs and four synthetic polygons. It reads and masks them with Rasterio, runs both engines on each history, and writes example/intensity.gpkg, example/annual.xlsx and example/audit.json. The audit distinguishes missing observations and zero eligible area even when compatibility fields report zero. No-data in any one year can bias a period union. The audit gives missing counts per year. This prototype supports contiguous years starting in 2017, one byte band, axis-aligned projected metre grids and optional no-data 255. It loads the stack in memory. It does not yet support geographic area weights, upstream orchestration, the production report, a new Wasm backend or a Vox-checked executable.

## Reproduce

Use Lean 4.32.2 via elan, a C toolchain, make, Python 3.12, and an OCaml native compiler. The timings used Apple arm64, OxCaml 5.2.0+ox and OCaml 5.4.0. No external Lean packages are required. From this folder run

```sh
python3 -m venv .venv
. .venv/bin/activate
python -m pip install -r requirements.txt
make test OCAMLOPT=/path/to/oxcaml/bin/ocamlopt
cp ../native/chintamani.json .
python replay.py chintamani.json
python sensitivity.py
```

Use plain make test with ocamlopt on PATH. To run a different prepared dataset use python pipeline.py INPUT OUTPUT. INPUT contains watersheds.geojson with a unique uid for each geometry, and 2017.tif, 2018.tif and so on. Keep the same class codes as in the pinned revision. Only use trusted data and local paths. The no-argument test regenerates fixture/ and example/.

For the upstream comparison, use a reviewed checkout of [core-stack-backend](https://github.com/core-stack-org/core-stack-backend/tree/d5cdc25d74709680d4616a6344f4fd75a90a5520) at that exact revision. The scripts load and execute selected Python definitions from the checkout. The original experiment used the corresponding function extracts from that revision.

```sh
python compare.py /path/to/core-stack-backend
python verify_trend.py /path/to/core-stack-backend chintamani.json
python report.py
```

The comparison loads seven upstream functions for area and union computation, weighted ratios and Excel output. It supplies the four class constants, sheet name, a file check and logger in place of importing the server. It compares 200 saved numeric values, the UIDs, geometry, CRS and 204 worksheet data cells. A one-metre shift of the final grid still returns four rows with the upstream helper. The prototype refuses that input. This is a controlled example and says nothing about the alignment of deployed rasters.

The trend analysis follows the column selection used in [mws_indicators.py](https://github.com/core-stack-org/core-stack-backend/blob/d5cdc25d74709680d4616a6344f4fd75a90a5520/stats_generator/mws_indicators.py). Compare the first six with all nine annual columns after workbook rounding. The independent slope calculation in sensitivity.py agrees with pymannkendall on the upstream worksheet. Seven slope signs and two default test labels change. These are sensitivity checks, with no multiple-testing adjustment. They do not establish the intended window, causation or an official assessment. Rebuild the report only after regenerating checked-trends.csv on the same 2017–25 snapshot.

## What is proved?

Crop.lean proves partition for concatenated lists of complete cell histories and intensityBound for the weighted count relative to the union count. These are statements about the actual pure reduction over natural numbers. No claim is made that external masks partition the watershed, that the decoder and CRS are correct or that the data are complete. The separate published-area replay bypasses the pixel reduction. No theorem connects fast.ml to Lean. properties.py runs 100 generated examples against a NumPy oracle, the independent OCaml loop and split input runs. It also checks malformed histories and unknown codes.

For the timing experiment, first build fast with OxCaml, then build a baseline with ordinary OCaml using ocamlopt -O3 fast.ml -o ocaml and run python bench.py. Timings include startup, file reading and formatting on a warm local input, excluding GIS operations. The Lean code uses lists with repeated year lookups and the OCaml program scans a packed buffer once. This measures two representations and implementations on one machine.

## Provenance

- [CoRE Stack GeoServer, Chintamani](https://geoserver.core-stack.org:8443/geoserver/crop_intensity/ows?service=WFS&version=1.0.0&request=GetFeature&typeName=crop_intensity%3Achik_ballapur_chintamani_intensity&outputFormat=application%2Fjson). The service is mutable. The original Drive snapshot has SHA-256 d6b7dfb035779aab21ace9396b6736839f3f3ea5608db2f3fa305261cf10291b. Retain source attribution and check upstream terms before redistributing data.
- [Local cropping intensity computation](https://github.com/core-stack-org/core-stack-backend/blob/d5cdc25d74709680d4616a6344f4fd75a90a5520/computing/cropping_intensity/cropping_intensity_local.py)
- [Upstream workbook writer](https://github.com/core-stack-org/core-stack-backend/blob/d5cdc25d74709680d4616a6344f4fd75a90a5520/stats_generator/utils.py)
- [Earlier report, CS-37](https://github.com/aaditeshwar/social-ecological-functional-types/blob/main/docs/core_stack_api_issues.md). The older 2017 figure of 1.26 and the current 0.93 refer to different inputs.
- [Sen 1968](https://doi.org/10.1080/01621459.1968.10480934)
