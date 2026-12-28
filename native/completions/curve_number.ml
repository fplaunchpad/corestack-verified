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
  | No_season     (* the season is not 0, 1 or 2 *)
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
let[@def] label_answer (runs : bool) (label : int) (soil : int) (a : answer) = answer_of runs (cover_of_label label) (Join_spec.group soil) a

let (of_label @ total) (runs : bool) (label : int) (soil : int) : {a : answer | label_answer runs label soil a} =
  let a = look_up runs (cover_of_label label) (Join_kernel.group_of soil) in
  ghost_ (label_answer_def runs label soil a); a

(* From a class of the yearly land cover map and a season, 0 kharif, 1 rabi or 2 summer. *)
let[@def] land_answer (runs : bool) (kind : int) (season : int) (soil : int) (a : answer) =
  if season < 0 || season > 2 then (match a with No_season -> true | _ -> false)
  else answer_of runs (Join_spec.cover kind season) (Join_spec.group soil) a

let (of_land @ total) (runs : bool) (kind : int) (season : int) (soil : int) : {a : answer | land_answer runs kind season soil a} =
  ghost_ (land_answer_def runs kind season soil No_season);
  if season < 0 || season > 2 then No_season
  else begin
    let a = look_up runs (Join_kernel.cover_of kind season) (Join_kernel.group_of soil) in
    ghost_ (land_answer_def runs kind season soil a); a
  end

(* {1 All land units of a watershed}  As one number: the curve number, 0 for water that holds all rain, and -1 when there is
   none, because the class or the soil is unknown or the table differs. *)

let[@def] code (a : answer) = match a with Number n -> n | Holds_all -> 0 | No_cover | No_group | No_season | Differs -> -1

(* The unit [i] of the land has the number [v] in season [s]. *)
let[@def] unit_has (l : Join_spec.terrain) (s : int) (i : int) (v : int) =
  let kind : int = Join_spec.cell l.kind i in
  let soil : int = Join_spec.cell l.soil i in
  v = code (look_up l.water_runs_off (Join_spec.cover kind s) (Join_spec.group soil))

(* Nothing for a season that there is not, or when the classes and the soils are not of the same units. *)
let[@def] are_units (l : Join_spec.terrain) (s : int) (o : int iarray option) =
  let fine : bool = 0 <= s && s <= 2 && Iarray.length l.soil = Iarray.length l.kind in
  match o with
  | None -> not fine
  | Some r -> fine && Iarray.length r = Iarray.length l.kind && Fill.every (unit_has l s) r 0 (Iarray.length l.kind)

let (units @ total) (l : Join_spec.terrain) (s : int) : {o : int iarray option | are_units l s o} =
  if 0 <= s && s <= 2 && Iarray.length l.soil = Iarray.length l.kind then begin
    let r = Fill.tabulate (unit_has l s) (Iarray.length l.kind) (fun i ->
      let kind = Join_kernel.get l.kind i in
      let soil = Join_kernel.get l.soil i in
      let v = code (look_up l.water_runs_off (Join_kernel.cover_of kind s) (Join_kernel.group_of soil)) in
      ghost_ (unit_has_def l s i v);
      v) l.kind in
    ghost_ (are_units_def l s (Some r));
    Some r
  end else begin ghost_ (are_units_def l s None); None end

let (in_range @ total) (kind : int) (s : int) (soil : int) :
    {u : unit | -1 <= Join_spec.cover kind s && Join_spec.cover kind s <= 7 && -1 <= Join_spec.group soil && Join_spec.group soil <= 3} =
  Join_spec.cover_def kind s; Join_spec.group_def soil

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
    (a : {a : answer | label_answer runs label soil a}) :
    {u : unit | match a with Number n -> runs && n = 100 | Holds_all -> not runs | _ -> a === Differs && runs} =
  label_answer_def runs label soil a; cover_of_label_def label; in_range 0 0 soil; answer_of_def runs (cover_of_label label) (Join_spec.group soil) a;
  number_def (cover_of_label label) (Join_spec.group soil)

(* {1 The answer in the words of the maps}

   What every code means, a second time: the labels of Dynamic World, the classes of the yearly map with the season, and
   the codes of the soil. The rows of the table of retentions are counted here: trees, grass, shrub, bare ground, crops,
   built-up land, each with the soils A to D, 101 bins of slope and three numbers, the second for average ground. *)

(* Codes 1 to 4 and 11 to 14 of the soil are A to D, and 0 is D. *)
let[@def] is_soil (soil : int) = (0 <= soil && soil <= 4) || (11 <= soil && soil <= 14)
let[@def] by_soil (soil : int) (a : int) (b : int) (c : int) (d : int) =
  match soil with 1 | 11 -> a | 2 | 12 -> b | 3 | 13 -> c | _ -> d

(* The curve number of each row for the soil. *)
let[@def] written (row : int) (soil : int) =
  match row with
  | 0 -> by_soil soil 30 55 70 77
  | 1 | 2 -> by_soil soil 39 61 74 80
  | 3 -> by_soil soil 49 69 79 84
  | 4 -> by_soil soil 64 75 82 85
  | _ -> by_soil soil 82 88 91 93

(* The retention in micrometres of a row, for a slope in bin 9 or in bin 10. *)
let[@def] retains (row : int) (soil : int) (bin : int) =
  Spec.read Table.ground 0 10_000_000 (-1) (1212 * row + 303 * by_soil soil 0 1 2 3 + 3 * bin + 1)

module Words = struct
  open Bigint
  (* Ground with the number [n] and the retention r has (r + 254 mm) * n = 25,400 mm. *)
  let[@def] near (bin_9 : int) (bin_10 : int) (n : int) =
    (of_int bin_10 + 254_000Z) * of_int n <= 25_400_000Z && 25_400_000Z <= (of_int bin_9 + 254_000Z) * of_int n
  let (same @ total) (lo : int) (hi : int) (n : int) : {u : unit | Stdlib.( = ) (near hi lo n) (Exact.between lo hi n)} =
    near_def hi lo n; Exact.between_def lo hi n;
    let _ : {u : unit | (of_int lo + 254_000Z) * of_int n = of_int lo * of_int n + 254_000Z * of_int n} = () in
    let _ : {u : unit | (of_int hi + 254_000Z) * of_int n = of_int hi * of_int n + 254_000Z * of_int n} = () in ()
end

(* The number of the row is the only one that the table allows. *)
let[@def] allowed (row : int) (soil : int) =
  let n : int = written row soil in
  let a : int = retains row soil 9 in
  let b : int = retains row soil 10 in
  Words.near a b n && not (Words.near a b (n - 1)) && not (Words.near a b (n + 1))

(* What the ground is: land with a row in the table, water or flooded land, or not known. *)
type ground = Row of int | Water | Unknown

let[@def] says (ground : ground) (runs : bool) (soil : int) (a : answer) =
  match ground with
  | Unknown -> (match a with No_cover -> true | _ -> false)
  | _ when not (is_soil soil) -> (match a with No_group -> true | _ -> false)
  | Water -> (match a with Number n -> runs && n = 100 | Holds_all -> not runs | _ -> false)
  | Row w -> (match a with Number n -> n = written w soil && allowed w soil | Differs -> not (allowed w soil) | _ -> false)

let[@def] ground_of_label (label : int) =
  match label with
  | 0 | 3 -> Water                       (* water, flooded vegetation *)
  | 1 -> Row 0 | 2 -> Row 1 | 5 -> Row 2 (* trees, grass, shrub *)
  | 7 -> Row 3 | 4 -> Row 4 | 6 -> Row 5 (* bare, crops, built *)
  | _ -> Unknown                         (* snow, and what is no label *)

let[@def] ground_of_land (kind : int) (season : int) =
  let crop : bool = (kind = 8 && season = 0) || (kind = 9 && season = 1) || (kind = 10 && season < 2) || kind = 11 in
  if crop then Row 4
  else match kind with
    | 1 -> Row 5                         (* built-up *)
    | 2 | 3 | 4 -> Water                 (* in one, two or three seasons *)
    | 6 | 13 -> Row 0                    (* trees, plantation *)
    | 7 -> Row 3                         (* bare *)
    | 5 | 8 | 9 | 10 | 12 -> Row 2       (* cropland without a crop in the season, shrub *)
    | _ -> Unknown

(* The same ground by the number of its cover. *)
let[@def] same_ground (ground : ground) (cover : int) =
  match ground with Unknown -> cover = -1 | Water -> cover = 6 || cover = 7 | Row w -> 0 <= w && w <= 5 && w = cover

let (in_words @ total) (runs : bool) (ground : ground) (cover : {c : int | same_ground ground c}) (soil : int)
    (a : {a : answer | answer_of runs cover (Join_spec.group soil) a}) : {u : unit | says ground runs soil a} =
  let g = Join_spec.group soil in
  same_ground_def ground cover; says_def ground runs soil a; is_soil_def soil; Join_spec.group_def soil; answer_of_def runs cover g a; number_def cover g;
  match ground with
  | Unknown -> ()
  | Water ->
    steeper_def runs cover g; flatter_def runs cover g;
    if 0 <= g && runs then begin
      let _ = entry runs cover g true in let _ = entry runs cover g false in
      Spec.entry_def Table.ground runs cover g 525 1; Spec.entry_def Table.ground runs cover g 475 1;
      fits_def 0 0 100; Exact.between_def 0 0 100; Exact.between_def 0 0 99; Exact.between_def 0 0 101
    end else ()
  | Row w ->
    if 0 <= g then begin
      let lo = steeper runs cover g in let hi = flatter runs cover g in
      steeper_def runs cover g; flatter_def runs cover g; Spec.entry_def Table.ground runs cover g 525 1; Spec.entry_def Table.ground runs cover g 475 1;
      Spec.bin_def 525; Spec.bin_def 475; Spec.place_def cover g 10; Spec.place_def cover g 9;
      by_soil_def soil 0 1 2 3; retains_def w soil 9; retains_def w soil 10; written_def w soil; allowed_def w soil;
      by_soil_def soil 30 55 70 77; by_soil_def soil 39 61 74 80; by_soil_def soil 49 69 79 84; by_soil_def soil 64 75 82 85; by_soil_def soil 82 88 91 93;
      of_group_def g 30 55 70 77; of_group_def g 39 61 74 80; of_group_def g 49 69 79 84; of_group_def g 64 75 82 85; of_group_def g 82 88 91 93;
      let n = number cover g in
      fits_def lo hi n; Words.same lo hi n; Words.same lo hi (n - 1); Words.same lo hi (n + 1)
    end else ()

(* For every label and every code of the soil. *)
let (label_says @ total) (runs : bool) (label : int) (soil : int) (a : {a : answer | label_answer runs label soil a}) :
    {u : unit | says (ground_of_label label) runs soil a} =
  label_answer_def runs label soil a; cover_of_label_def label; ground_of_label_def label; same_ground_def (ground_of_label label) (cover_of_label label);
  in_words runs (ground_of_label label) (cover_of_label label) soil a

(* For every class, season and code of the soil. *)
let[@def] land_says_that (runs : bool) (kind : int) (season : int) (soil : int) (a : answer) =
  if season = 0 || season = 1 || season = 2 then says (ground_of_land kind season) runs soil a
  else (match a with No_season -> true | _ -> false)

let (land_says @ total) (runs : bool) (kind : int) (season : int) (soil : int) (a : {a : answer | land_answer runs kind season soil a}) :
    {u : unit | land_says_that runs kind season soil a} =
  land_answer_def runs kind season soil a; land_says_that_def runs kind season soil a;
  if 0 <= season && season <= 2 then begin
    Join_spec.cover_def kind season; ground_of_land_def kind season; same_ground_def (ground_of_land kind season) (Join_spec.cover kind season);
    in_words runs (ground_of_land kind season) (Join_spec.cover kind season) soil a
  end else ()

(* Each number of a row of units has an answer behind it, for the class and the soil of the unit. *)
let (unit_says @ total) (l : Join_spec.terrain) (s : int) (r : {r : int iarray | are_units l s (Some r)}) (i : {i : int | 0 <= i && i < Iarray.length l.kind}) :
    {a : answer | land_says_that l.water_runs_off (item l.kind i) s (item l.soil i) a
      && (match a with Number n -> item r i = n && 1 <= n && n <= 100 | Holds_all -> item r i = 0 | No_season -> false | _ -> item r i = -1)} =
  are_units_def l s (Some r);
  let v = Iarray.Refined.get r i in
  Fill.every_at (unit_has l s) r i 0 (Iarray.length l.kind); unit_has_def l s i v; item_def r i; item_def l.kind i; item_def l.soil i;
  Join_spec.cell_def l.kind i; Join_spec.cell_def l.soil i;
  let kind = item l.kind i in let soil = item l.soil i in
  let a = look_up l.water_runs_off (Join_spec.cover kind s) (Join_spec.group soil) in
  land_answer_def l.water_runs_off kind s soil a; land_says l.water_runs_off kind s soil a; code_def a;
  land_says_that_def l.water_runs_off kind s soil a; says_def (ground_of_land kind s) l.water_runs_off soil a;
  (match ground_of_land kind s with
   | Row w -> written_def w soil; by_soil_def soil 30 55 70 77; by_soil_def soil 39 61 74 80; by_soil_def soil 49 69 79 84; by_soil_def soil 64 75 82 85; by_soil_def soil 82 88 91 93
   | _ -> ());
  a

(* No row of units, when and only when the season or the lengths are wrong. *)
let (no_units @ total) (l : Join_spec.terrain) (s : int) (o : {o : int iarray option | are_units l s o}) :
    {u : unit | match o with
      | None -> s < 0 || 2 < s || Iarray.length l.soil <> Iarray.length l.kind
      | Some r -> (s = 0 || s = 1 || s = 2) && Iarray.length l.soil = Iarray.length l.kind && Iarray.length r = Iarray.length l.kind} =
  are_units_def l s o
