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
