(* The joined stages for callers outside Vox, which have arrays of whole numbers and
   nothing else. Every array and every number is checked when the program runs.

   An answer says whether the input was refused, and has its figures in one array, row
   after row. The contract of each function says which argument every figure comes from
   and in which place it is. The lists in an answer are the records that the contract
   speaks of. A caller has no need to read them. *)
open Join_spec
open Join_kernel
open Season_spec

let nothing : int iarray = Iarray.of_list []

(* {1 Runoff and balance} *)

(* Nine figures for each fortnight: the first day, counted from 1 July 2017, the number
   of days, rain, runoff, evapotranspiration, 1 if these three are known, the change of
   storage, 1 if the storage is known, the storage at the end. *)
let[@def] rec holds_periods (out : int iarray) (ps : Balance_spec.period list) (p : int) =
  match ps with
  | [] -> Iarray.length out = 9 * p
  | x :: rest ->
    cell out (9 * p) = x.first && cell out (9 * p + 1) = x.days && cell out (9 * p + 2) = x.rain
    && cell out (9 * p + 3) = x.runoff && cell out (9 * p + 4) = x.et
    && cell out (9 * p + 5) = (if x.known then 1 else 0) && cell out (9 * p + 6) = x.change
    && cell out (9 * p + 7) = (if x.storage_known then 1 else 0) && cell out (9 * p + 8) = x.storage
    && holds_periods out rest (p + 1)

let rec periods_flat (ps : Balance_spec.period list) : int list =
  match ps with
  | [] -> []
  | x :: rest ->
    x.first :: x.days :: x.rain :: x.runoff :: x.et :: (if x.known then 1 else 0) :: x.change
    :: (if x.storage_known then 1 else 0) :: x.storage :: periods_flat rest

type small = {p : int | 0 <= p && p <= 1_000_000}

let rec (check_periods @ total) (out : int iarray) (ps : Balance_spec.period list) (p : small) :
    {b : bool | not b || holds_periods out ps p} =
  ghost_ (holds_periods_def out ps p);
  match ps with
  | [] -> Iarray.length out = 9 * p
  | x :: rest ->
    get out (9 * p) = x.first && get out (9 * p + 1) = x.days && get out (9 * p + 2) = x.rain
    && get out (9 * p + 3) = x.runoff && get out (9 * p + 4) = x.et
    && get out (9 * p + 5) = (if x.known then 1 else 0) && get out (9 * p + 6) = x.change
    && get out (9 * p + 7) = (if x.storage_known then 1 else 0) && get out (9 * p + 8) = x.storage
    && p < 1_000_000 && check_periods out rest (p + 1)

(* [out] has the numbers of the list from place [i] up to and without [stop]. *)
let[@def] rec holds_list (out : int iarray) (l : int list) (i : int) (stop : int) =
  match l with
  | [] -> i = stop
  | v :: rest -> cell out i = v && holds_list out rest (i + 1) stop

let rec (check_list @ total) (out : int iarray) (l : int list) (i : small) (stop : int) :
    {b : bool | not b || holds_list out l i stop} =
  ghost_ (holds_list_def out l i stop);
  match l with
  | [] -> i = stop
  | v :: rest -> get out i = v && i < 1_000_000 && check_list out rest (i + 1) stop

type water = {
  refused : bool;
  figures : int iarray;
  no_data : int iarray;   (* for each year, the land that is left out of the runoff *)
  runoff : int iarray;    (* of each day from 1 July 2017 *)
  rain : int iarray;      (* of the same days *)
  left : int list;
}

let no_water = { refused = true; figures = nothing; no_data = nothing; runoff = nothing; rain = nothing; left = [] }

let[@def] land_of (kind : int iarray) (soil : int iarray) (gradient : int iarray) (area : int iarray)
    (years : int) (water_runs_off : bool) : terrain =
  { kind; soil; gradient; area; years; water_runs_off }

let water (kind : int iarray) (soil : int iarray) (gradient : int iarray) (area : int iarray)
    (years : int) (water_runs_off : bool) (rain : int iarray) (et : int iarray) :
    {a : water | a.refused
      || (good_water (land_of kind soil gradient area years water_runs_off) rain et
          && Iarray.length a.rain = 14 * Iarray.length et
          && Iarray.length a.runoff = 14 * Iarray.length et
          && holds_rain a.rain rain 0 (14 * Iarray.length et)
          && holds_runoff a.runoff (land_of kind soil gradient area years water_runs_off)
               (Iarray.length kind) rain 0 (14 * Iarray.length et)
          && holds_periods a.figures (fortnights a.rain a.runoff et (Iarray.length et)) 0
          && are_left_out a.left (land_of kind soil gradient area years water_runs_off) 0
          && Iarray.length a.no_data = years && holds_list a.no_data a.left 0 years)} =
  ghost_ (land_of_def kind soil gradient area years water_runs_off);
  let l : terrain = { kind; soil; gradient; area; years; water_runs_off } in
  let b = Water_join.water l rain et in
  if not b.accepted then no_water
  else begin
    let figures = Iarray.of_list (periods_flat b.periods) in
    let no_data = Iarray.of_list b.no_data in
    if check_periods figures b.periods 0 && Iarray.length no_data = years
       && check_list no_data b.no_data 0 years
    then { refused = false; figures; no_data; runoff = b.runoff; rain = b.rain; left = b.no_data }
    else no_water
  end

(* {1 Crops} *)

(* Seven figures for each year: land sown, land sown in kharif, land counted once for
   each crop, crops for each unit of sown land, sown land and crops for each unit of the
   largest sown land of any year, and all land. *)
let[@def] rec holds_crops (out : int iarray) (ys : Crops_spec.good list)
    (fs : Crops_spec.figures list) (j : int) =
  match ys with
  | [] -> (match fs with [] -> Iarray.length out = 7 * j | _ :: _ -> false)
  | y :: ys ->
    (match fs with
     | [] -> false
     | f :: fs ->
       cell out (7 * j) = f.sown_area && cell out (7 * j + 1) = f.kharif_area
       && cell out (7 * j + 2) = f.crop_area && cell out (7 * j + 3) = f.per_sown
       && cell out (7 * j + 4) = f.share && cell out (7 * j + 5) = f.per_largest
       && cell out (7 * j + 6) = y.zone && holds_crops out ys fs (j + 1))

let rec crops_flat (ys : Crops_spec.good list) (fs : Crops_spec.figures list) : int list =
  match ys with
  | [] -> []
  | y :: ys ->
    (match fs with
     | [] -> []
     | f :: fs ->
       f.sown_area :: f.kharif_area :: f.crop_area :: f.per_sown :: f.share :: f.per_largest
       :: y.zone :: crops_flat ys fs)

let rec (check_crops @ total) (out : int iarray) (ys : Crops_spec.good list)
    (fs : Crops_spec.figures list) (j : small) : {b : bool | not b || holds_crops out ys fs j} =
  ghost_ (holds_crops_def out ys fs j);
  match ys with
  | [] -> (match fs with [] -> Iarray.length out = 7 * j | _ :: _ -> false)
  | y :: ys ->
    (match fs with
     | [] -> false
     | f :: fs ->
       get out (7 * j) = f.sown_area && get out (7 * j + 1) = f.kharif_area
       && get out (7 * j + 2) = f.crop_area && get out (7 * j + 3) = f.per_sown
       && get out (7 * j + 4) = f.share && get out (7 * j + 5) = f.per_largest
       && get out (7 * j + 6) = y.zone && j < 1_000_000 && check_crops out ys fs (j + 1))

type crops = {
  refused : bool;
  figures : int iarray;
  of_years : Crops_spec.good list;
  rows : Crops_spec.figures list;
}

let no_crops : crops = { refused = true; figures = nothing; of_years = []; rows = [] }

let crops (areas : int iarray) (years : int) :
    {a : crops | a.refused
      || (good_areas areas years && are_years a.of_years areas 0 years
          && Crops_spec.all_right 0 (Crops_spec.largest 0 a.of_years) a.of_years a.rows
          && holds_crops a.figures a.of_years a.rows 0)} =
  if years < 0 || years > 80 then no_crops
  else begin
    let c = Season_join.crops areas years in
    if not c.accepted then no_crops
    else begin
      let figures = Iarray.of_list (crops_flat c.of_years c.figures) in
      if check_crops figures c.of_years c.figures 0
      then { refused = false; figures; of_years = c.of_years; rows = c.figures }
      else no_crops
    end
  end

(* {1 Drought} *)

(* The answers belong to the season that comes with them. *)
type sound = {d : Season_join.drought |
  d.labels === labels d.season && d.windows === classes d.season && d.dry_spell = spell d.season}

(* 49 figures for each year: the week of the onset, counted from standard week 19, or -1,
   the longest dry spell in weeks, the class of each of the 25 weeks, and the class of
   each of the 22 windows. The list has the years from [j] up to and without [years]. *)
let[@def] rec holds_droughts (out : int iarray) (ds : sound list) (x : weather)
    (areas : int iarray) (j : int) (years : int) =
  match ds with
  | [] -> j = years && Iarray.length out = 49 * years
  | d :: rest ->
    j < years && is_season d.season x areas j
    && cell out (49 * j) = d.season.onset && cell out (49 * j + 1) = spell d.season
    && holds_list out (labels d.season) (49 * j + 2) (49 * j + 27)
    && holds_list out (classes d.season) (49 * j + 27) (49 * j + 49)
    && holds_droughts out rest x areas (j + 1) years

let rec append (a : int list) (b : int list) : int list =
  match a with [] -> b | v :: rest -> v :: append rest b

let rec droughts_flat (ds : sound list) : int list =
  match ds with
  | [] -> []
  | d :: rest -> d.season.onset :: d.dry_spell :: append d.labels (append d.windows (droughts_flat rest))

type count = {j : int | 0 <= j && j <= 80}

let[@def] rec are_droughts (ds : sound list) (x : weather) (areas : int iarray)
    (j : int) (years : int) =
  match ds with
  | [] -> j = years
  | d :: rest -> j < years && is_season d.season x areas j && are_droughts rest x areas (j + 1) years

type seasons = { fine : bool; list : sound list }

let rec seasons (areas : int iarray) (x : weather) (years : count) (j : {j : count | j <= years}) :
    {s : seasons | s.fine = false
      || (are_droughts s.list x areas j years
          && (j = years || (good_areas areas years && good_weather x years)))} =
  if j = years then begin
    let none : sound list = [] in
    ghost_ (are_droughts_def none x areas j years);
    { fine = true; list = none }
  end
  else begin
    let d = Season_join.drought areas x years j in
    if not d.ok then { fine = false; list = [] }
    else begin
      let rest = seasons areas x years (j + 1) in
      let all : sound list = d :: rest.list in
      ghost_ (are_droughts_def all x areas j years);
      { fine = rest.fine; list = all }
    end
  end
[@@decreases let j : int = j in let years : int = years in if j < years then years - j else 0]

let rec (check_droughts @ total) (out : int iarray) (ds : sound list) (x : weather)
    (areas : int iarray) (j : count) (years : {y : count | are_droughts ds x areas j y}) :
    {b : bool | not b || holds_droughts out ds x areas j years} =
  ghost_ (holds_droughts_def out ds x areas j years; are_droughts_def ds x areas j years);
  match ds with
  | [] -> Iarray.length out = 49 * years
  | d :: rest ->
    get out (49 * j) = d.season.onset && get out (49 * j + 1) = d.dry_spell
    && check_list out d.labels (49 * j + 2) (49 * j + 27)
    && check_list out d.windows (49 * j + 27) (49 * j + 49)
    && check_droughts out rest x areas (j + 1) years

type drought = { refused : bool; figures : int iarray; of_seasons : sound list }

let no_drought : drought = { refused = true; figures = nothing; of_seasons = [] }

let[@def] weather_of (rain : int iarray) (normal : int iarray) (spi : int iarray)
    (spi_known : int iarray) (vci : int iarray) (mai : int iarray) (onset : int iarray) : weather =
  { rain; normal; spi; spi_known; vci; mai; onset }

let drought (areas : int iarray) (rain : int iarray) (normal : int iarray) (spi : int iarray)
    (spi_known : int iarray) (vci : int iarray) (mai : int iarray) (onset : int iarray) (years : int) :
    {a : drought | a.refused
      || (good_areas areas years && good_weather (weather_of rain normal spi spi_known vci mai onset) years
          && holds_droughts a.figures a.of_seasons (weather_of rain normal spi spi_known vci mai onset)
               areas 0 years)} =
  ghost_ (weather_of_def rain normal spi spi_known vci mai onset);
  let x : weather = { rain; normal; spi; spi_known; vci; mai; onset } in
  if years < 1 || years > 80 then no_drought
  else begin
    let s = seasons areas x years 0 in
    if not s.fine then no_drought
    else begin
      let figures = Iarray.of_list (droughts_flat s.list) in
      if check_droughts figures s.list x areas 0 years
      then { refused = false; figures; of_seasons = s.list }
      else no_drought
    end
  end
