# Chintamani from the pixels up

We used the nine annual Level 3 land-cover rasters served by CoRE Stack on 23 December 2026. The year labels are the start years 2017 to 2025. We used the polygons from the same public cropping intensity layer whose published results we compare with. The polygons and watershed area metadata are inputs. **No annual area, union, intensity or trend is inferred from the reported ratios.** The program reads the reported intensity only to measure error. This reproduces the current public output. We do not have the publisher’s internal file manifest, the older release behind CS-37, or field labels.

## Run

Use the [Vox and Lean setup](README.md). This version additionally needs zlib headers, a C compiler and unzip. Use a fresh output directory. Start in native/.

1. Extract the [Drive folder](https://drive.google.com/drive/folders/1UDy4pO_qa2Uv7N7LV_KA9_shkHLDJUuF) file 11 into build/india/ and run `(cd build/india && shasum -a 256 -c ../../inputs.sha256)`. Alternatively run `./get-india.sh` for [live WCS rasters](https://geoserver.core-stack.org:8443/geoserver/LULC_level_3/wcs?service=WCS&request=GetCapabilities&version=1.0.0) and both WFS exports. A changed timestamp alone can alter a WFS checksum. Retain the source files and check changes before attributing a new result to this release.
2. Run `make india`. The full and rounded directories each contain a GeoPackage, annual workbook, audit JSON, annual ratios and trends. For a second compiler check after `make ox`, run `./esg india build/india build/india/watersheds.json build/india/layer.zip build/fullox ./lcnf/crop-ox` and compare the CSVs and audits.
3. Optionally run the [independent comparison](reference/chintamani.py) with the Python dependencies listed under reference/ and an audited checkout of core-stack-backend d5cdc25d74709680d4616a6344f4fd75a90a5520. From the repository root run `python reference/chintamani.py /path/to/checkout native/build/india native/build/india/watersheds.json native/build/india native/build/full`. The reference executes selected functions from that checkout.

## Results

| Measurement | Full precision | GeoJSON at eight decimals |
|---|---:|---:|
| Watershed cell histories processed | 14,565,718 | 14,565,731 |
| Largest absolute difference from published intensity | 2.394 × 10⁻¹³ | 5.700 × 10⁻⁵ |
| Ratios differing by more than 10⁻⁶ out of 1,026 | 0 | 259 |
| Differences at two decimals | 0 | 1 |

The workbook value for 3_6808 in 2024 moves from 1.38 to 1.37. Both calculations are close to the rounding boundary 1.375. All slope and Mann–Kendall results were unchanged across boundary encodings. The difference in cell totals is a net change across watershed masks. It does not measure the number of individual pixels that switched membership.

The full run gave identical ratios, audits and trend files under both Lean backends. Reading the GeoPackage and workbook independently and applying the [pinned local area code](https://github.com/core-stack-org/core-stack-backend/blob/d5cdc25d74709680d4616a6344f4fd75a90a5520/computing/local_compute_helper.py) to the full-precision polygons yielded agreement to under 10⁻⁷ hectares on areas and under 2 × 10⁻¹³ on intensities. All 6,498 data cells matched the upstream worksheet writer exactly. The report here covers cropping intensity through the layer, workbook and two trend windows. We did not run a partner’s production service or verify a diagnosis.

## Assumptions

[WCS decoder](native/wcs.ml) accepts this 4,192 × 5,440 profile, big-endian, tiled DEFLATE, EPSG:4326 with no-data code zero. It normalises zero to 255. [Shape reader](native/shape.ml) recovers binary coordinates by UID and rounded vertex key, retaining the GeoJSON topology, failing on ambiguous vertices. The independent reader uses the Shapefile geometry directly. Centre-based scan lines determine membership. For each grid row, [Vox and Lean](native/india.ml) independently count classes, missing cells and membership of the nine-year union before weighting. The 54,409 row frames keep the integer reduction separate from floating-point area. Row weights follow the upstream spherical formula with radius 6,378,137 m. For each year the denominator is the same 2017–25 union. The two trend windows use the two-decimal values.

The Lean laws apply to the pure integer reduction. The decoding, masks, spherical model, summation, statistics, rounding and linkage to the production release are outside the proof. These adapters target the saved trusted files. Published classes are observations for this experiment, not independently validated agricultural ground truth.
