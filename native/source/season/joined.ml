(* The way of native/source/whole with the weather worked out here: from the numbers of the files, images and daily rain to
   crops, drought, runoff and balance of one watershed. Definition and code.

   There is one outline, in degrees, for the maps of 10 m and for the images of 500 m. *)
open Weather_spec
open Weather_laws

(* The weather in [files] and the outline and unit in [sky] are not looked at. Both have the name of their watershed. *)
type input = { files : Source_spec.input; sky : Weather_spec.input }

let[@def] sky_of (i : input) : Weather_spec.input =
  let s : Cells_spec.site = i.sky.site in
  let site : Cells_spec.site = { region = Source_spec.region_of i.files.outline; degree = Shared_whole.Exact.degree (); grid =
    s.grid; images = s.images;
    rain = s.rain; cropland = s.cropland } in
  { i.sky with site }

let[@def] files_of (i : input) (x : Season_spec.weather) : Source_spec.input =
  let c : Source_spec.climate = i.files.climate in
  { i.files with climate = { name = c.name; rain = c.rain; et = c.et; weather = x } }

(* The maps are those of the seasons. The maps begin in 2017. *)
let[@def] same_years (i : input) = first i.sky = 2017 && Source_spec.years_of i.files.covers = count i.sky.seasons

(* The seasons of the list are those from [j] up to and without [m], with exact numbers and classes. *)
let[@def] rec all_exact (i : Weather_spec.input) (l : lists) (ds : Season_join.drought list) (j : int) (m : int) =
  match ds with [] -> m <= j | d :: rest -> j < m && Shared_season.is_exact i l j d.season && all_exact i l rest (j + 1) m

(* The drought of the figures. When it is missing the reason is a year with more than 10,000 km2, which
   [Source_spec.figures_right] looks at: the weather made here is always good. *)
let[@def] exact_figures (i : Weather_spec.input) (l : lists) (f : Source_spec.figures) =
  match f with
  | { dry = Some d; _ } -> all_exact i l d.drought 0 (count i.seasons)
  | { no_dry = Some (Zone _); _ } -> true
  | { dry = None; _ } -> false

type answer =
  | No_weather of condition
  | Other_name
  | Other_years
  | Answer of lists * Season_spec.weather * Source_spec.answer

(* [Source_spec.right] has the land, the labels and all that is not of the season. A refusal in it carries no figures. *)
let[@def] is_answer (i : input) (a : answer) =
  match a with
  | No_weather c -> not (satisfies (sky_of i) c)
  | Other_name -> not (Source_spec.same_name i.files.name i.sky.name)
  | Other_years -> not (same_years i)
  | Answer (l, x, r) ->
    good (sky_of i) && same_years i && Source_spec.same_name i.files.name i.sky.name && are_lists (sky_of i) l
        && is_weather (sky_of i) l x && Source_spec.right (files_of i x) r
    && (match r with Figures f -> exact_figures (sky_of i) l f | Refused _ -> true)

let rec (exact_from @ total) (i : fit) (l : {l : lists | are_lists i l}) (x : {x : Season_spec.weather | is_weather i l x})
  (s : Source_spec.scene) (cm2 : (int -> int) @ total)
    (j : {j : int | 0 <= j}) (m : {m : int | m <= 80 && m <= count i.seasons})
    (ds : {ds : Season_join.drought list | Source_spec.are_droughts ds x s cm2 j m}) : {u : unit | all_exact i l ds j m} =
  Source_spec.are_droughts_def ds x s cm2 j m; all_exact_def i l ds j m;
  match ds with
  | [] -> ()
  | d :: rest ->
    Source_spec.is_drought_def d x s cm2 j; Source_spec.is_season_def d.season x s cm2 j; Shared_season.cut_def d.season x j;
    Shared_season.season_is_exact i l x j d.season; exact_from i l x s cm2 (j + 1) m rest

(* Year [k] of a list that begins with year [j] is exact. *)
let[@def] rec nth_exact (i : Weather_spec.input) (l : lists) (ds : Season_join.drought list) (j : int) (k : int) =
  match ds with
  | [] -> false
  | d :: rest -> if k = j then Shared_season.is_exact i l k d.season else nth_exact i l rest (j + 1) k

let rec (each_exact @ total) (i : Weather_spec.input) (l : lists) (ds : Season_join.drought list) (j : int)
    (m : {m : int | all_exact i l ds j m}) (k : {k : int | j <= k && k < m}) : {u : unit | nth_exact i l ds j k} =
  all_exact_def i l ds j m; nth_exact_def i l ds j k;
  match ds with [] -> () | _ :: rest -> if k = j then () else each_exact i l rest (j + 1) m k

(* An answer is for one watershed, and what it says of drought holds for any season. *)
let (season_says @ total) (i : input) (l : lists) (x : Season_spec.weather)
    (r : {r : Source_spec.answer | is_answer i (Answer (l, x, r))})
    (k : {k : int | 0 <= k && k < count i.sky.seasons}) :
    {u : unit | Source_spec.same_name i.files.name i.sky.name
      && (match r with Figures { dry = Some d; _ } -> nth_exact (sky_of i) l d.drought 0 k | _ -> true)} =
  is_answer_def i (Answer (l, x, r)); sky_of_def i;
      (match r with Figures f -> exact_figures_def (sky_of i) l f | Refused _ -> ());
  match r with Figures { dry = Some d; _ } -> each_exact (sky_of i) l d.drought 0 (count i.sky.seasons) k | _ -> ()

(* The weather of the images, or why there is none. *)
type stage = Stop of answer | Ready of lists * Season_spec.weather

let[@def] is_stage (i : input) (s : stage) =
  match s with
  | Stop a -> is_answer i a && (match a with Answer _ -> false | _ -> true)
  | Ready (l, x) -> good (sky_of i) && same_years i && Source_spec.same_name i.files.name i.sky.name && are_lists (sky_of i) l
    && is_weather (sky_of i) l x

let weather (i : input) : {s : stage | is_stage i s} =
  let w = sky_of i in
  let stop (a : {a : answer | is_answer i a && (match a with Answer _ -> false | _ -> true)}) : {s : stage | is_stage i s} =
    let s = Stop a in ghost_ (is_stage_def i s); s in
  if not (Source_spec.same_name i.files.name i.sky.name) then begin let a = Other_name in ghost_ (is_answer_def i a); stop a end
  else if not (same_years i) then begin let a = Other_years in ghost_ (is_answer_def i a); stop a end
  else match Weather_kernel.run w with
  | Refused c -> let a = No_weather c in ghost_ (right_def w (Refused c); is_answer_def i a); stop a
  | Weather (l, x) -> let s = Ready (l, x) in ghost_ (right_def w (Weather (l, x)); is_stage_def i s); s

(* Figures that are right with this weather have its seasons, with any ground areas. *)
let (figures_exact @ total) (i : input) (l : lists) (x : {x : Season_spec.weather | is_stage i (Ready (l, x))})
    (cm2 : (int -> int) @ total) (f : {f : Source_spec.figures | let g = files_of i x in Source_spec.figures_right g cm2 f}) :
    {u : unit | exact_figures (sky_of i) l f} =
  let w = sky_of i in let g = files_of i x in
  is_stage_def i (Ready (l, x)); good_def w; satisfies_def w Years; same_years_def i; sky_of_def i;
  files_of_def i x; weather_is_good w l x;
  exact_figures_def w l f; Source_spec.figures_right_def g cm2 f;
  match f with
  | { dry = Some d; _ } -> Source_spec.dry_right_def g cm2 d; exact_from w l x (Source_spec.scene_of g) cm2 0
      (count w.seasons) d.drought
  | { no_dry = Some r; _ } -> Source_spec.lacks_dry_def g cm2 r
  | _ -> ()

let run (i : input) : {a : answer | is_answer i a} =
  let s = weather i in ghost_ (is_stage_def i s);
  match s with
  | Stop a -> a
  | Ready (l, x) ->
    let f = files_of i x in let r = Source_kernel.run f in let a = Answer (l, x, r) in
    ghost_ (is_answer_def i a; Source_spec.right_def f r; let at = Source_spec.ground_at f.ground in
      match r with Figures f -> figures_exact i l x at f | Refused _ -> ());
    a
