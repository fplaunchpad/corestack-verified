VOX ?= ocamlopt
KERNEL ?= ./crop
VENDOR = vendor/common.ml vendor/lexer_utils.ml vendor/codec.ml vendor/basic.ml vendor/safe.ml vendor/raw.ml vendor/yojson.ml vendor/optics.ml vendor/geojson_intf.ml vendor/geojson.mli vendor/geojson.ml
CORE = geo.ml raster.ml export.ml stats.ml pipeline.ml replay.ml wcs.ml shape.ml india.ml
FLAGS = -I vendor -I +unix
VOXFLAGS = -extension refinement_types
LINK = $(VOX) $(FLAGS) unix.cmxa inflate.o -cclib -lz $(patsubst %.ml,%.cmx,$(filter %.ml,$(VENDOR))) bounds.cmx $(CORE:.ml=.cmx)

.PHONY: all test negative demo replay
all: esg crop
build:
	mkdir -p $@
crop: Crop.lean lean-toolchain | build
	lean -c build/Crop.c Crop.lean
	leanc -O3 build/Crop.c -o crop
bounds.cmx: bounds.ml
	$(VOX) $(VOXFLAGS) -c $<
build/core: inflate.c $(VENDOR) $(CORE) bounds.cmx | build
	$(VOX) $(FLAGS) -c inflate.c $(VENDOR) $(CORE)
	touch $@
esg: build/core main.ml
	$(LINK) main.ml -o $@
tests: build/core tests.ml
	$(LINK) tests.ml -o $@
negative: bounds.cmx | build
	@set -e; for bad in reject_*.ml; do \
	  if $(VOX) $(VOXFLAGS) -c $$bad >build/$$bad.log 2>&1; then echo "Unexpected acceptance: $$bad"; exit 1; fi; \
	  grep -qi 'counterexample:' build/$$bad.log || { cat build/$$bad.log; exit 1; }; \
	  echo "Rejected $$bad"; \
	done
test: all tests negative
	./tests
	@set -e; tmp=$$(mktemp -d build/repeat.XXXXXX); \
	for tile in 1 3 7; do ./esg fixture $$tmp/$$tile $(KERNEL) $$tile; done; \
	for tile in 3 7; do cmp $$tmp/1/audit.json $$tmp/$$tile/audit.json; done; \
	echo "Tile-independent audit in $$tmp"
demo: all
	./esg fixture build/example $(KERNEL) 3
replay: all
	./esg replay chintamani.json build/replay $(KERNEL)

LCNF ?= ../.tools/lcnf/_install/bin/ocamlopt
NIGHTLY ?= leanprover/lean4:nightly-2026-12-14
.PHONY: ox
ox: all
	mkdir -p lcnf
	cp Crop.lean lcnf/
	cd lcnf && ELAN_TOOLCHAIN=$(NIGHTLY) $(abspath $(LCNF)) -O3 Crop.lean -o crop-ox
	$(MAKE) test KERNEL=./lcnf/crop-ox

# The Vox compiler that checks areas/. It has to be built with refinement types.
VOXC ?= $(abspath ../.tools/vox/_install/bin/ocamlopt)
AREAS = zone laws kernel table input
.PHONY: areas areas-breaks
areas: class-areas
class-areas: inflate.c $(VENDOR) bounds.ml geo.ml raster.ml export.ml shape.ml wcs.ml $(AREAS:%=areas/%.ml) areas/run.ml
	rm -rf build/areas class-areas && mkdir -p build/areas/vendor
	cp vendor/*.ml vendor/*.mli build/areas/vendor/
	cp inflate.c bounds.ml geo.ml raster.ml export.ml shape.ml wcs.ml areas/voxc $(AREAS:%=areas/%.ml) areas/table.mli areas/run.ml build/areas/
	cd build/areas && $(VOXC) $(FLAGS) -c inflate.c $(VENDOR)
	cd build/areas && for f in zone.ml laws.ml kernel.ml table.mli table.ml input.ml bounds.ml; do VOX=$(VOXC) ./voxc -O3 -c $$f || exit 1; done
	cd build/areas && $(VOXC) $(FLAGS) -O3 -c geo.ml raster.ml export.ml shape.ml wcs.ml
	cd build/areas && $(VOXC) $(FLAGS) -extension refinement_types -O3 unix.cmxa inflate.o -cclib -lz $(patsubst %.ml,%.cmx,$(filter %.ml,$(VENDOR))) $(AREAS:%=%.cmx) bounds.cmx geo.cmx raster.cmx export.cmx shape.cmx wcs.cmx run.ml -o ../../class-areas
areas-breaks:
	python3 areas/breaks.py
areas-edges: class-areas
	python3 areas/edges.py ./class-areas build/india/layer.zip

.PHONY: india
india: all
	./esg india build/india build/india/watersheds.json build/india/layer.zip build/full $(KERNEL)
	./esg india build/india build/india/watersheds.json build/rounded $(KERNEL)

# Rain to runoff (runoff/).
RUNOFF = arith day spec laws kernel table runoff_entry
.PHONY: runoff runoff-breaks runoff-check link link-check link-breaks
runoff: build/runoff/runoff
build/runoff/runoff: $(RUNOFF:%=runoff/%.ml) runoff/run.ml runoff/voxc
	rm -rf build/runoff && mkdir -p build/runoff
	cp $^ build/runoff/
	cd build/runoff && for f in $(RUNOFF); do VOX=$(VOXC) ./voxc -O3 -c $$f.ml || exit 1; done
	cd build/runoff && VOX=$(VOXC) ./voxc -O3 $(RUNOFF:%=%.cmx) run.ml -o runoff
# The Lean form of runoff/spec.ml, which spec/Envspec/VoxLink.lean is about.
link:
	sh lean/link.sh
link-check: runoff
	python3 lean/test_vox2lean.py
	sh lean/link.sh --check
	cd ../spec && lake build Envspec.VoxLookup Envspec.LeanLink > ../native/build/link.log && ! grep -E 'sorry|^error:' ../native/build/link.log
link-breaks:
	python3 lean/breaks.py
runoff-breaks:
	python3 runoff/breaks.py
runoff-check: runoff
	cd ../spec && lake build retention && .lake/build/bin/retention list > ../native/build/runoff/list.txt
	python3 runoff/check.py build/runoff/runoff build/runoff/list.txt

# Cropping, water balance and drought.
.PHONY: stages-breaks stages-test wasm wasm-ops
stages-breaks:
	for s in crops balance drought; do python3 $$s/breaks.py || exit 1; done
stages-test:
	for s in crops balance drought; do python3 $$s/test.py || exit 1; done

# The same stages in WebAssembly (wasm/), and the page (web/).
wasm:
	wasm/build.sh build/web
wasm-ops:
	wasm/test_ops.sh
# The browser code against the native program and the exact answers.
.PHONY: wasm-test
wasm-test: wasm wasm-ops stages-test runoff-check
	node web/test-areas.mjs build/web build/ellipsoid.csv
	node web/test-depth.mjs build/web
	node --stack-size=60000 web/test-stages.mjs build/web build/cases

# The page: needs the maps (get-india.sh), the inputs (../reference/inputs) and numpy.
PYTHON ?= $(abspath ../.tools/venv/bin/python)
MAPS = build/india build/india/watersheds.json build/india/layer.zip 2017,2018,2019,2020,2021,2022,2023,2024,2025
.PHONY: page chain-test
page: class-areas wasm
	./class-areas clip $(MAPS) build/web/pixels
	node web/pack.mjs build/web build/inputs build/india/watersheds.json
	@echo "python3 -m http.server -d native/build/web --bind 127.0.0.1 8770"
chain-test:
	cd ../spec && lake build retention && .lake/build/bin/retention list > ../native/build/retention.txt
	node web/test-chain.mjs build/web build/inputs build/chain.json
	$(PYTHON) web/check_chain.py build/inputs build/web/pixels.json build/web/pixels.bin build/retention.txt build/chain.json
	$(PYTHON) web/test_missing.py build/web
	node web/test-depth.mjs build/web build/inputs
# Mistakes where the joined stages meet the page.
.PHONY: web-breaks
web-breaks:
	$(PYTHON) web/join_breaks.py build/web

.PHONY: join join-test join-breaks
join:
	bash join/build.sh
join-test: join
	build/join/run build/inputs 1 4 build/join/out.json
	python3 join/compare.py build/inputs build/chain.json build/join/out.json
	../.tools/venv/bin/python join/random_cases.py build/join/run
join-breaks: join
	python3 join/breaks.py

# From pixels to figures (whole/). whole-test needs the maps, the inputs and build/chain.json.
# whole-placement needs a Python with geopandas and shapely, given as GEOPYTHON.
GEOPYTHON ?= python3
.PHONY: whole whole-test whole-placement whole-breaks
whole:
	bash whole/build.sh
whole-test: whole class-areas
	mkdir -p build/whole/data
	build/whole/edges
	./class-areas clip $(MAPS) build/whole/data/pixels
	$(PYTHON) whole/layers.py build/whole/data/pixels.json build/whole/data/layers
	build/whole/run build/whole/data/pixels build/whole/data/layers build/inputs 4 build/whole/out.json
	python3 whole/compare.py build/inputs build/chain.json build/whole/out.json
	$(PYTHON) whole/random_cases.py build/whole/run
	$(PYTHON) whole/refusals.py build/whole/run
whole-placement:
	$(GEOPYTHON) whole/placement.py build
whole-breaks: whole
	python3 whole/breaks.py

# Change of land cover (change/). change-test needs the maps and a checkout of CoRE Stack, whose
# rules it runs. GEOPYTHON needs geopandas and shapely.
CORESTACK ?= ../.tools/core-stack-backend
CHANGE_YEARS = 2017,2018,2019,2022,2023,2024
.PHONY: change change-test change-breaks
change:
	bash change/build.sh
	python3 change/copies.py
change-test: change class-areas
	mkdir -p build/whole/data
	./class-areas clip $(MAPS) build/whole/data/pixels
	build/change/run codes build/change/codes.bin
	$(PYTHON) change/compare.py $(CORESTACK) build/change/codes.bin
	build/change/run ellipsoid build/india build/india/watersheds.json build/india/layer.zip $(CHANGE_YEARS) build/change/change.csv
	$(PYTHON) change/compare.py $(CORESTACK) build/whole/data/pixels build/change/change.csv $(CHANGE_YEARS)
	$(GEOPYTHON) change/edges.py build/change/run build/india/layer.zip
change-breaks: change
	python3 change/breaks.py

# General blocks (library/).
.PHONY: library library-test library-breaks
library:
	bash library/build.sh
library-test: library
	python3 library/test.py
	python3 library/uses/compare.py
library-breaks: library
	python3 library/breaks.py

.PHONY: terrain terrain-test terrain-breaks terrain-lean
terrain:
	bash terrain/build.sh
	python3 terrain/centres.py build/terrain/centres.json 8 > build/terrain-vox/zone8.txt
terrain-test: terrain
	build/terrain-vox/edges
	$(PYTHON) terrain/compare.py build/terrain-vox/run build/terrain-vox/zone8.txt build/whole/data/pixels build/terrain/landform.bin build/terrain/coarse build/terrain-scout/published
terrain-breaks: terrain
	python3 terrain/breaks.py
terrain-lean: terrain
	bash terrain/lean/compare.sh
