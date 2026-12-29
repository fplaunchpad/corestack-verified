#!/bin/bash
# Checks the stages, their joins and the way from the pixels, and links the runner to
# build/whole/run. areas/ is packed into one module, Areas, because runoff/ has modules
# with the same names.
set -e; cd "$(dirname "$0")/.."; native=$PWD; out=${1:-build/whole}
mkdir -p "$out/areas"; out=$(cd "$out" && pwd)
rm -f "$out"/*.{ml,cmi,cmx,o} "$out"/areas/*
export VOX=${VOX:-$native/../.tools/vox/_install/bin/ocamlopt}; vox="$native/areas/voxc"
cp areas/{zone,laws,kernel,table,input}.ml areas/table.mli "$out/areas/"
files=(); for m in $(cat join/order.txt) $(for m in $(cat whole/order.txt); do echo whole/$m; done); do cp $m.ml "$out/"; files+=($(basename $m).ml); done
cp whole/run.ml whole/edges.ml "$out/"
cd "$out/areas"
for f in zone.ml laws.ml kernel.ml table.mli table.ml input.ml; do "$vox" -O3 -for-pack Areas -c $f; done
"$vox" -O3 -pack -o ../areas.cmx zone.cmx laws.cmx kernel.cmx table.cmx input.cmx
cd ..; "$vox" -O3 -I +unix unix.cmxa areas.cmx "${files[@]}" run.ml -o run
# What has to be proved, written out here, so that a law that says less, or nothing, does not pass the build.
cat > whole_contract.ml <<'END'
module Pixel_laws_says = struct
open Stages
open Pixel_spec
open Pixel_laws
let (without_gap @ total) (maps : maps) (ground : Zone.areas) (j : {j : int | 0 <= j && j < Iarray.length maps}) (k : {k : int | 0 <= k && k <
  Iarray.length maps && height maps j = height maps k}) (wide : ((r : int) -> {u : unit | Iarray.length (line maps j r) = Iarray.length (line maps k
  r)}) @ total) (here : ((r : int) -> (c : int) -> {u : unit | alike maps j k r c}) @ total) (full : ((k : {k : int | 0 <= k && k < 8}) -> (r : int)
  -> (c : int) -> {u : unit | alike maps j k r c}) @ total) :
    {u : unit | part_area maps ground j (Sown k) = land_of maps ground k 8 + land_of maps ground k 10 + land_of maps ground k 11 && land_of maps
      ground k 14 = 0 && part_area maps ground j Common = inside maps ground k} =
  Pixel_laws.without_gap maps ground j k wide here full
let (as_in_join @ total) (areas : int iarray) (maps : maps) (ground : Zone.areas) (j : {j : int | 0 <= j && j < Iarray.length maps}) (m : {m : int | 8
  <= m && m = Iarray.length maps && years_hold areas maps ground 0 m && 0 < part_area maps ground j Common && part_area maps ground j Common <=
  1_400_000_000_000_000}) (high : ((k : {k : int | 0 <= k && k < 8}) -> {u : unit | height maps j = height maps k}) @ total) (wide : ((k : {k : int |
  0 <= k && k < 8}) -> (r : int) -> {u : unit | Iarray.length (line maps j r) = Iarray.length (line maps k r)}) @ total) (own : ((r : int) -> (c :
  int) -> {u : unit | alike maps j j r c}) @ total) (full : ((k : {k : int | 0 <= k && k < 8}) -> (r : int) -> (c : int) -> {u : unit | alike maps j k
  r c}) @ total) :
    {u : unit | sown_area maps ground j = Season_spec.sown8 areas j && usual_area maps ground j = Season_spec.kharif_sum areas 8} =
  Pixel_laws.as_in_join areas maps ground j m high wide own full
let (kharif_agrees @ total) (maps : maps) (ground : Zone.areas) (j : {j : int | 0 <= j && j < Iarray.length maps && 0 < part_area maps ground j
  Common}) (m : int) (y : {y : Crops_spec.year | is_year y maps ground j && y.gap = 0}) (f : {f : Crops_spec.figures | Crops_spec.right 0 m y f})
  (full : ((k : {k : int | 0 <= k && k < 8}) -> (r : int) -> (c : int) -> {u : unit | alike maps j k r c}) @ total) (here : ((r : int) -> (c : int) ->
  {u : unit | alike maps j j r c}) @ total) :
    {u : unit | sown_area maps ground j = 8 * f.kharif_area} =
  Pixel_laws.kharif_agrees maps ground j m y f full here
(* The condition of the three laws: the place is outside in both years, or has one of the classes 1 to 13 in both. *)
let (alike_says @ total) (maps : maps) (j : int) (k : int) (r : int) (c : int) :
    {u : unit | alike maps j k r c = (let a = code_at maps j r c in let b = code_at maps k r c in (a = 15 && b = 15) || (1 <= a && a <= 13 && 1 <= b && b <= 13))} =
  alike_def maps j k r c; has_data_def (code_at maps j r c); has_data_def (code_at maps k r c)
end
END
"$vox" -w -228 -O3 -c whole_contract.ml
"$vox" -O3 -I +unix unix.cmxa areas.cmx $(printf "%s\n" "${files[@]}" | sed "s/ml\$/cmx/") edges.ml -o edges
# The contract allows any refusal, so these inputs show that good input is answered.
./edges > edges.txt || { grep '^WRONG' edges.txt; echo "edges.ml: a wrong answer"; exit 1; }
