(* Entry 7, scs-curve-number-lookup: the curve number of average ground for a land cover and a soil group.

   The number for each cover and group is written here, and the program gives it only when it fits the table of
   retentions from which the runoff is worked out ([Table.ground], made by Lean). The covers and groups are those of
   [Join_kernel.cover_of] and [Join_kernel.group_of]. *)
open Values

(* {1 The number}  Covers: 0 trees, 1 grass, 2 shrub, 3 bare, 4 crops, 5 built, 6 flooded, 7 water. Groups: 0 to 3 for
   A to D. *)

let[@def] of_group (g : int) (a : int) (b : int) (c : int) (d : int) = if g = 0 then a else if g = 1 then b else if g = 2 then c else d

let[@def] number (cover : int) (g : int) =
  match cover with
  | 0 -> of_group g 30 55 70 77
  | 1 | 2 -> of_group g 39 61 74 80
  | 3 -> of_group g 49 69 79 84
  | 4 -> of_group g 64 75 82 85
  | 5 -> of_group g 82 88 91 93
  | _ -> 100

(* Classes of Dynamic World: 0 water, 1 trees, 2 grass, 3 flooded vegetation, 4 crops, 5 shrub, 6 built, 7 bare. Snow
   (8) and any other label have no cover. *)
let[@def] cover_of_label (label : int) =
  match label with 0 -> 7 | 1 -> 0 | 2 -> 1 | 3 -> 6 | 4 -> 4 | 5 -> 2 | 6 -> 5 | 7 -> 3 | _ -> -1

(* {1 The fit with the table of retentions}

   A number n stands for a retention of 25,400 / n - 254 mm. The table has retentions for bins of slope of 0.005. The
   number belongs to a slope of 5 percent, which is the limit between bins 9 and 10, and steeper ground retains less.
   So the retention of the number lies between those of the two bins, and it is the only number for which this holds. *)
module Exact = struct
  open Bigint
  let[@def] between (steeper : int) (flatter : int) (n : int) =
    of_int steeper * of_int n <= 25_400_000Z - 254_000Z * of_int n && 25_400_000Z - 254_000Z * of_int n <= of_int flatter * of_int n
end

let[@def] fits (steeper : int) (flatter : int) (n : int) =
  Exact.between steeper flatter n && not (Exact.between steeper flatter (n - 1)) && not (Exact.between steeper flatter (n + 1))

(* What the runoff stage retains on average ground, with a slope of 0.0475 and of 0.0525, in the middle of the bins. *)
let[@def] flatter (water_runs_off : bool) (cover : int) (g : int) = Spec.entry Table.ground water_runs_off cover g 475 1
let[@def] steeper (water_runs_off : bool) (cover : int) (g : int) = Spec.entry Table.ground water_runs_off cover g 525 1

(* {1 The answer} *)

type answer =
  | Number of int
  | Holds_all     (* water that holds all rain: no curve number says this. CoRE Stack writes 0 *)
  | No_cover      (* the class has no cover *)
  | No_group      (* the code of the soil is not one of the map of soils *)
  | Differs       (* the table of retentions belongs to other numbers *)

(* For a cover and a group, -1 for none. Water (6, 7) has 100 when its rain runs off, for that is the number of ground that
   retains nothing. Otherwise it holds all rain. *)
let[@def] answer_of (runs : bool) (cover : int) (g : int) (a : answer) =
  if cover < 0 || cover > 7 then (match a with No_cover -> true | _ -> false)
  else if g < 0 || g > 3 then (match a with No_group -> true | _ -> false)
  else if cover >= 6 && not runs then (match a with Holds_all -> true | _ -> false)
  else
    let fit : bool = fits (steeper runs cover g) (flatter runs cover g) (number cover g) in
    match a with Number n -> n = number cover g && fit | Differs -> not fit | _ -> false

(* {1 The program} *)

let (entry @ total) (runs : bool) (cover : {c : int | 0 <= c && c <= 7}) (g : {g : int | 0 <= g && g <= 3}) (steep : bool) :
    {v : int | v = (if steep then steeper runs cover g else flatter runs cover g) && -1 <= v} =
  let slope = if steep then 525 else 475 in
  let bin = if steep then 10 else 9 in
  ghost_ (steeper_def runs cover g; flatter_def runs cover g; Spec.entry_def Table.ground runs cover g slope 1; Spec.bin_def slope;
          Spec.place_def cover g (Spec.bin slope);
          Spec.read_def Table.ground 0 10_000_000 (-1) (3 * (101 * (4 * cover + g) + bin) + 1));
  if cover >= 6 then (if runs then 0 else 10_000_000)
  else Kernel.get Table.ground 0 10_000_000 (-1) (3 * (101 * (4 * cover + g) + bin) + 1)

let (look_up @ total) (runs : bool) (cover : int) (g : int) : {a : answer | answer_of runs cover g a} =
  if cover < 0 || cover > 7 then begin ghost_ (answer_of_def runs cover g No_cover); No_cover end
  else if g < 0 || g > 3 then begin ghost_ (answer_of_def runs cover g No_group); No_group end
  else if cover >= 6 && not runs then begin ghost_ (answer_of_def runs cover g Holds_all); Holds_all end
  else begin
    let n = number cover g in
    let a = if fits (entry runs cover g true) (entry runs cover g false) n then Number n else Differs in
    ghost_ (answer_of_def runs cover g a);
    a
  end

(* From a class of Dynamic World and a code of the map of soils. *)
let (of_label @ total) (runs : bool) (label : int) (soil : int) : {a : answer | answer_of runs (cover_of_label label) (Join_spec.group soil) a} =
  look_up runs (cover_of_label label) (Join_kernel.group_of soil)

(* From a class of the yearly land cover map and a season, as the runoff stage takes them. *)
let (of_land @ total) (runs : bool) (kind : int) (season : int) (soil : int) :
    {a : answer | answer_of runs (Join_spec.cover kind season) (Join_spec.group soil) a} =
  look_up runs (Join_kernel.cover_of kind season) (Join_kernel.group_of soil)

(* {1 All land units of a watershed}  As one number: the curve number, 0 for water that holds all rain, and -1 when there is
   none, because the class or the soil is unknown or the table differs. *)

let[@def] code (a : answer) = match a with Number n -> n | Holds_all -> 0 | No_cover | No_group | Differs -> -1

(* The unit [i] of the land has the number [v] in season [s]. *)
let[@def] unit_has (l : Join_spec.terrain) (s : int) (i : int) (v : int) =
  let cover : int = Join_spec.cover (Join_spec.cell l.kind i) s in
  let g : int = Join_spec.group (Join_spec.cell l.soil i) in
  if cover < 0 || g < 0 then v = -1
  else if cover >= 6 then v = (if l.water_runs_off then (if fits 0 0 100 then 100 else -1) else 0)
  else v = (if fits (steeper l.water_runs_off cover g) (flatter l.water_runs_off cover g) (number cover g) then number cover g else -1)

let (in_range @ total) (kind : int) (s : int) (soil : int) :
    {u : unit | -1 <= Join_spec.cover kind s && Join_spec.cover kind s <= 7 && -1 <= Join_spec.group soil && Join_spec.group soil <= 3} =
  Join_spec.cover_def kind s; Join_spec.group_def soil

let units (l : Join_spec.terrain) (s : int) :
    {r : int iarray | Iarray.length r = Iarray.length l.kind && Fill.every (unit_has l s) r 0 (Iarray.length l.kind)} =
  let n = Iarray.length l.kind in
  Fill.tabulate (unit_has l s) n (fun i ->
    let kind = Join_kernel.get l.kind i in
    let soil = Join_kernel.get l.soil i in
    let a = of_land l.water_runs_off kind s soil in
    let v = match a with Number n -> n | Holds_all -> 0 | No_cover | No_group | Differs -> -1 in
    ghost_ (unit_has_def l s i v; in_range kind s soil;
      let c = Join_spec.cover kind s in let g = Join_spec.group soil in
      answer_of_def l.water_runs_off c g a; number_def c g;
      steeper_def true c g; flatter_def true c g; Spec.entry_def Table.ground true c g 525 1; Spec.entry_def Table.ground true c g 475 1);
    v) (Fill.blank n 0)

(* {1 A second time}  From the retentions that the runoff stage reads, without the numbers above. *)

module Only = struct
  open Bigint
  let (no_other @ total) (lo : {v : int | -1Z <= of_int v}) (hi : {v : int | -1Z <= of_int v}) (n : int)
      (m : {m : int | Exact.between lo hi m && of_int n + 1Z <= of_int m}) :
      {u : unit | of_int lo * (of_int n + 1Z) + 254_000Z * (of_int n + 1Z) <= 25_400_000Z} =
    Exact.between_def lo hi m;
    let a = of_int lo + 254_000Z in
    let (grow @ total) (a : {a : Bigint.t | 0Z <= a}) (x : Bigint.t) (y : {y : Bigint.t | x <= y}) : {u : unit | a * x <= a * y} =
      let (sign @ total) (p : {p : Bigint.t | 0Z <= p}) (q : {q : Bigint.t | 0Z <= q}) : {u : unit | 0Z <= p * q} = () in
      let _ : {u : unit | a * y - a * x = a * (y - x)} = () in sign a (y - x) in
    grow a (of_int n + 1Z) (of_int m)
  let (no_other_below @ total) (lo : {v : int | -1Z <= of_int v}) (hi : {v : int | -1Z <= of_int v}) (n : int)
      (m : {m : int | Exact.between lo hi m && of_int m + 1Z <= of_int n}) :
      {u : unit | 25_400_000Z <= of_int hi * (of_int n - 1Z) + 254_000Z * (of_int n - 1Z)} =
    Exact.between_def lo hi m;
    let a = of_int hi + 254_000Z in
    let (grow @ total) (a : {a : Bigint.t | 0Z <= a}) (x : Bigint.t) (y : {y : Bigint.t | x <= y}) : {u : unit | a * x <= a * y} =
      let (sign @ total) (p : {p : Bigint.t | 0Z <= p}) (q : {q : Bigint.t | 0Z <= q}) : {u : unit | 0Z <= p * q} = () in
      let _ : {u : unit | a * y - a * x = a * (y - x)} = () in sign a (y - x) in
    grow a (of_int m) (of_int n - 1Z)
end

(* A number that is given is from 1 to 100, and no other whole number has a retention between those of the two bins. *)
let (only_one @ total) (runs : bool) (cover : int) (g : int) (n : {n : int | answer_of runs cover g (Number n)})
    (m : {m : int | 1 <= m && m <= 100 && Exact.between (steeper runs cover g) (flatter runs cover g) m}) :
    {u : unit | m = n && 1 <= n && n <= 100} =
  answer_of_def runs cover g (Number n); number_def cover g;
  let lo = steeper runs cover g in let hi = flatter runs cover g in
  fits_def lo hi n; steeper_def runs cover g; flatter_def runs cover g;
  ghost_ (let _ = entry runs cover g true in let _ = entry runs cover g false in ());
  Exact.between_def lo hi n; Exact.between_def lo hi (n - 1); Exact.between_def lo hi (n + 1);
  if n < m then Only.no_other lo hi n m else if m < n then Only.no_other_below lo hi n m else ()

(* {1 The order of the numbers} *)

(* A soil that lets less water in never has a lower number, on any cover. *)
let (soil_order @ total) (cover : {c : int | 0 <= c && c <= 7}) (g : {g : int | 0 <= g && g <= 3}) (h : {h : int | g <= h && h <= 3}) :
    {u : unit | number cover g <= number cover h} =
  number_def cover g; number_def cover h;
  of_group_def g 30 55 70 77; of_group_def g 39 61 74 80; of_group_def g 49 69 79 84; of_group_def g 64 75 82 85; of_group_def g 82 88 91 93;
  of_group_def h 30 55 70 77; of_group_def h 39 61 74 80; of_group_def h 49 69 79 84; of_group_def h 64 75 82 85; of_group_def h 82 88 91 93

(* On every soil: trees, then grass and shrub, bare ground, crops, built-up land, and last flooded land and water. *)
let (cover_order @ total) (g : {g : int | 0 <= g && g <= 3}) :
    {u : unit | number 0 g < number 1 g && number 1 g = number 2 g && number 2 g < number 3 g && number 3 g < number 4 g
      && number 4 g < number 5 g && number 5 g < number 6 g && number 6 g = 100 && number 7 g = 100} =
  number_def 0 g; number_def 1 g; number_def 2 g; number_def 3 g; number_def 4 g; number_def 5 g; number_def 6 g; number_def 7 g;
  of_group_def g 30 55 70 77; of_group_def g 39 61 74 80; of_group_def g 49 69 79 84; of_group_def g 64 75 82 85; of_group_def g 82 88 91 93

(* The same order by the labels of Dynamic World: trees 1, grass 2 and shrub 5, bare ground 7, crops 4, built-up land 6. *)
let (label_order @ total) (g : {g : int | 0 <= g && g <= 3}) :
    {u : unit | (let has (label : int) = number (cover_of_label label) g in
      has 1 < has 2 && has 2 = has 5 && has 5 < has 7 && has 7 < has 4 && has 4 < has 6)} =
  cover_of_label_def 1; cover_of_label_def 2; cover_of_label_def 5; cover_of_label_def 7; cover_of_label_def 4; cover_of_label_def 6; cover_order g

(* The labels of water and of flooded land, on every soil with a group: 100 when the rain on them runs off, and no number
   when it does not. *)
let (water_says @ total) (runs : bool) (label : {l : int | l = 0 || l = 3}) (soil : {c : int | 0 <= Join_spec.group c})
    (a : {a : answer | answer_of runs (cover_of_label label) (Join_spec.group soil) a}) :
    {u : unit | match a with Number n -> runs && n = 100 | Holds_all -> not runs | _ -> a === Differs && runs} =
  cover_of_label_def label; in_range 0 0 soil; answer_of_def runs (cover_of_label label) (Join_spec.group soil) a;
  number_def (cover_of_label label) (Join_spec.group soil)
