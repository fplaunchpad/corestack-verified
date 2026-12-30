# Can we compute cropping intensity locally?

See the [real Chintamani run](CHINTAMANI.md) for the nine-year pixel reconstruction and the boundary precision experiment. Build dependencies now include zlib headers and unzip.

FP Launchpad ESG experiment for [the 2027 proposal](https://docs.google.com/document/d/1DS-N3unzvhCGGrS7wM88vhUDiCw5XYngoOfESLr0t7E/edit). Two ways to start are to [inspect the experiment](RESULTS.md) or [download the offline report and inputs](https://drive.google.com/drive/folders/1UDy4pO_qa2Uv7N7LV_KA9_shkHLDJUuF). Drive and GitHub have independent permissions.

The native path runs without Python, GDAL, Earth Engine or a network connection once built. It uses the Vox fork of OxCaml, GeoCaml's GeoJSON parser and Lean. The default Lean executable uses Lean's C backend. A second one compiles the same source through OxCaml. A process boundary keeps the two experimental compiler branches independent. The original [Python comparison](reference/) is optional.

The [pipeline in the browser](native/web/README.md) goes from the published land cover and daily rain to crops, runoff, water balance and drought for the 114 watersheds of Chintamani. The arithmetic of each stage is proved in Vox and runs as WebAssembly ([stages](native/STAGES.md)).

See the [historical workbook replay](reference/area/) for an area check in Lean and Python, tested on Bhavnagar and Chintamani before and after an upstream fix.

## First run for an agent

Use a fresh checkout on a 64-bit system. With **Vox** ocamlopt, Z3 4.16.0, elan, a C compiler, Make, sqlite3 and zip on PATH, run

```sh
make -C native test
```

The suite must accept [bounds.ml](native/bounds.ml), reject all three reject_*.ml examples **with counterexamples**, run the unit tests and compare the audits for tile widths 1, 3 and 7. Run `make -C native demo` once to write native/build/example. The program refuses to overwrite output directories. Use a new path for a second run.

To build Vox locally, start with OCaml 5.4.0, Dune 3.23.0, Menhir 20231231 including menhirLib, autoconf, a working C toolchain and the usual OCaml build dependencies. Use the upstream build requirements if the host differs. The optional [bootstrap script](toolchain.sh) pins exact commits, writes to .tools/ and can take several minutes. It does not install system dependencies. Keep Z3 on PATH.

```sh
elan toolchain install leanprover/lean4:v4.32.2
./toolchain.sh vox
export PATH="$PWD/.tools/vox/_install/bin:$PATH"
make -C native test demo
```

For the optional [Lean → Flambda 2 backend](https://github.com/oxcaml/oxcaml/pull/8765), build the second compiler in the original OCaml environment. Subshells below assume the original environment at the repository root.

```sh
elan toolchain install leanprover/lean4:nightly-2026-12-14
./toolchain.sh lcnf
make -C native ox VOX="$PWD/.tools/vox/_install/bin/ocamlopt"
```

On macOS 26 with newer SDK headers, both configure scripts can detect dup3 and pipe2 even though they require macOS 27. The script sets ac_cv_func_dup3=no and ac_cv_func_pipe2=no on Darwin. This selects the upstream fallbacks. We tested the configure settings and affected C files on clean trees. Our first local builds selected the same fallbacks in the C files. We have not rebuilt both toolchains from scratch with the wrapper.

## Two different inputs

* **Local rasters.** From native/, run `./esg fixture build/run1 ./crop 3`. Use `./lcnf/crop-ox` in place of `./crop` to switch backends. The generated fixture contains eight 6 × 4 GeoTIFFs and four polygons. For another dataset use contiguous YYYY.tif names starting in 2017 and watersheds.geojson with distinct string uid values. See [format limits](RESULTS.md) before using it.
* **Published areas.** From native/, run `./fetch.sh` and `make replay`. The fetch checks the SHA-256 of the [public WFS response](https://geoserver.core-stack.org:8443/geoserver/crop_intensity/ows?service=WFS&version=1.0.0&request=GetFeature&typeName=crop_intensity%3Achik_ballapur_chintamani_intensity&outputFormat=application%2Fjson). If it changed, copy chintamani.json from the [original archive](https://drive.google.com/file/d/1HCUp74yb4o-MXA4K-c09cALg7n-YD5lE/view) to native/ and check its hash against fetch.sh. Open build/replay/Chintamani.html offline. To compare backends run `./esg replay chintamani.json build/other ./lcnf/crop-ox` then `diff -rq build/replay build/other`. The HTML displays saved calculations.
* **Independent checks.** From reference/ with the [comparison dependencies](reference/README.md), run `python check_native.py /path/to/reviewed-backend ../native/fixture ../native/build/example`. After generating both sets of CSVs, run `python check_replay.py . ../native/build/replay`. Only use trusted files and the reviewed backend revision. The comparison executes selected upstream Python definitions.

## Dependencies and attribution

* [Vox](https://github.com/julesjacobs/oxcaml/tree/deae06a716fb6c053b27c69ee77980edadfb7270) and [OxCaml with Lean](https://github.com/oxcaml/oxcaml/tree/27d65f38332f7a71bb917a42400b9c5e5f7d012d) are separate compiler checkouts.
* [GeoCaml ocaml-geojson](https://github.com/geocaml/ocaml-geojson/tree/393789ac2ab1d3f44fce31b7f61a9683677cad4a) supplies geojson.ml, geojson.mli, geojson_intf.ml and optics.ml under [ISC](native/vendor/GeoCaml-LICENSE.md). The JSON backend uses generated [Yojson 3.0.0](https://github.com/ocaml-community/yojson) sources under [BSD](native/vendor/Yojson-LICENSE.md) and a local alias. Vendoring avoids a second compiler switch to build the library dependencies.
* The new GIS and export adapters are local to this experiment. No upstream GeoCaml change is implied. The WKT is the fixture CRS definition. The full live vector snapshot is excluded from Git. Retain attribution and check data terms before redistribution.

If an OxCaml compiler upgrade reports an incompatible Lean cache, move native/lcnf to a fresh location outside the checkout and repeat the ox target. Never reuse a Lean compilation cache across compiler versions.

## Licence

This repository is available under the [MIT Licence](LICENSE). The files in [native/vendor](native/vendor) keep the licences of their authors, which are beside them. CoRE Stack is a separate project under AGPL-3.0, and its code is not part of this repository.
