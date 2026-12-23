PYTHON ?= python3
OCAMLOPT ?= ocamlopt

all: crop fast
crop: Crop.lean lean-toolchain
	lean -c Crop.c Crop.lean
	leanc -O3 Crop.c -o crop
fast: fast.ml
	$(OCAMLOPT) -O3 -o fast fast.ml
test: all
	$(PYTHON) pipeline.py
	$(PYTHON) properties.py
