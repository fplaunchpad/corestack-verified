(* The functions for callers outside Vox. They check every number that they are
   given. [refused] is 0, or says why there is no result. *)
open Spec

(* 1: rain that is not -1 to 2,000,000 micrometres a day.
   2: a retention that is not 0 to 10,000,000 micrometres.
   3: an area that is not 0 to 2 * 10^12.
   4: arrays of different lengths, or more than 1,000,000 units.
   5: no area, or a total area above 2 * 10^12.
   6: a cover, soil or slope that is not in the table. *)
type series = { refused : int; days : int list }

type three = { refused : int; dry : int; average : int; wet : int }

let (rain_ok @ total) (rain : int iarray) :
    {b : bool | b = between rain (-1) 2_000_000 (Iarray.length rain)} =
  Kernel.checked rain (-1) 2_000_000 (Iarray.length rain)

let (retained_ok @ total) (s : int iarray) :
    {b : bool | b = between s 0 10_000_000 (Iarray.length s)} =
  Kernel.checked s 0 10_000_000 (Iarray.length s)

let[@inline] (depth_ok @ total) (s : int) : {b : bool | b = (0 <= s && s <= 10_000_000)} =
  0 <= s && s <= 10_000_000

(* Runoff of a land unit on each day, or -1 where it is missing. *)
let (unit_runoff @ total) (rain : int iarray) (dry : int) (average : int) (wet : int) :
    {a : series |
      (a.refused = 0) = (between rain (-1) 2_000_000 (Iarray.length rain)
          && 0 <= dry && dry <= 10_000_000 && 0 <= average && average <= 10_000_000
          && 0 <= wet && wet <= 10_000_000)
      && (a.refused <> 0 || a.days === unit_days rain dry average wet 0)} =
  if not (rain_ok rain) then { refused = 1; days = [] }
  else if not (depth_ok dry && depth_ok average && depth_ok wet) then
    { refused = 2; days = [] }
  else { refused = 0; days = Kernel.unit_days rain dry average wet }

(* Runoff of a watershed on each day, or -1 where it is missing. *)
let (watershed_runoff @ total) (rain : int iarray) (dry : int iarray)
    (average : int iarray) (wet : int iarray) (area : int iarray) :
    {a : series |
      (a.refused = 0) = (Iarray.length dry <= 1_000_000
          && Iarray.length average = Iarray.length dry
          && Iarray.length wet = Iarray.length dry
          && Iarray.length area = Iarray.length dry
          && between rain (-1) 2_000_000 (Iarray.length rain)
          && between dry 0 10_000_000 (Iarray.length dry)
          && between average 0 10_000_000 (Iarray.length average)
          && between wet 0 10_000_000 (Iarray.length wet)
          && between area 0 2_000_000_000_000 (Iarray.length area)
          && 0 < Spec.area area (Iarray.length area)
          && Spec.area area (Iarray.length area) <= 2_000_000_000_000)
      && (a.refused <> 0 || a.days === watershed_days rain dry average wet area 0)} =
  let n = Iarray.length dry in
  if n > 1_000_000 || Iarray.length average <> n || Iarray.length wet <> n
     || Iarray.length area <> n
  then { refused = 4; days = [] }
  else if not (rain_ok rain) then { refused = 1; days = [] }
  else if not (retained_ok dry && retained_ok average && retained_ok wet) then
    { refused = 2; days = [] }
  else if not (Kernel.checked area 0 2_000_000_000_000 n) then { refused = 3; days = [] }
  else begin
    let w = Kernel.total_area area in
    if w <= 0 || w > 2_000_000_000_000 then { refused = 5; days = [] }
    else { refused = 0; days = Kernel.watershed_days rain dry average wet area w }
  end

(* The retentions of a land cover on a soil and slope.

   [cover]: 0 trees, 1 grass, 2 shrub, 3 bare, 4 crops, 5 built, 6 flooded, 7 water.
   [soil]: 0 to 3 for the groups A to D. [slope]: rise over run times 10,000.
   [water_runs_off]: whether all rain on water and flooded land runs off, or none.
   The numbers come from Lean; see [spec/Envspec/RetentionTable.lean]. *)
let (retentions @ total) (water_runs_off : bool) (cover : int) (soil : int) (slope : int) :
    {t : three |
      (t.refused = 0) = (known cover soil slope
          && 0 <= entry Table.ground water_runs_off cover soil slope 2
          && entry Table.ground water_runs_off cover soil slope 2
             <= entry Table.ground water_runs_off cover soil slope 1
          && entry Table.ground water_runs_off cover soil slope 1
             <= entry Table.ground water_runs_off cover soil slope 0)
      && (t.refused <> 0
          || (t.dry = entry Table.ground water_runs_off cover soil slope 0
              && t.average = entry Table.ground water_runs_off cover soil slope 1
              && t.wet = entry Table.ground water_runs_off cover soil slope 2))} =
  let table = Table.ground in
  let no = { refused = 6; dry = 0; average = 0; wet = 0 } in
  ghost_ (known_def cover soil slope;
          entry_def table water_runs_off cover soil slope 0;
          entry_def table water_runs_off cover soil slope 1;
          entry_def table water_runs_off cover soil slope 2;
          bin_def slope; place_def cover soil (bin slope));
  if cover < 0 || cover > 7 || soil < 0 || soil > 3 || slope < 0 then no
  else if cover >= 6 then
    if water_runs_off then { refused = 0; dry = 0; average = 0; wet = 0 }
    else { refused = 0; dry = 10_000_000; average = 10_000_000; wet = 10_000_000 }
  else begin
    let b = if slope >= 5_000 then 100 else Int.Refined.div slope 50 in
    let i = 3 * (101 * (4 * cover + soil) + b) in
    let dry = Kernel.get table 0 10_000_000 (-1) i in
    let average = Kernel.get table 0 10_000_000 (-1) (i + 1) in
    let wet = Kernel.get table 0 10_000_000 (-1) (i + 2) in
    if 0 <= wet && wet <= average && average <= dry
    then { refused = 0; dry; average; wet }
    else no
  end
