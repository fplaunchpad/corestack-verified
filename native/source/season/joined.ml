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

type answer =
  | No_weather of condition
  | Other_name
  | Other_years
  | Answer of lists * Season_spec.weather * Source_spec.answer

(* [Source_spec.right] has the land, the labels and all that is not of the season. A refusal in it carries no figures. The weather made
   here is always good, so drought is missing only for a year with more than 10,000 km2. *)
let[@def] is_answer (i : input) (a : answer) =
  match a with
  | No_weather c -> not (satisfies (sky_of i) c)
  | Other_name -> not (Source_spec.same_name i.files.name i.sky.name)
  | Other_years -> not (same_years i)
  | Answer (l, x, r) ->
    good (sky_of i) && same_years i && Source_spec.same_name i.files.name i.sky.name && are_lists (sky_of i) l && is_weather (sky_of i) l x && Source_spec.right (files_of i x) r
    && (match r with
        | Figures { dry = Some d; _ } -> all_exact (sky_of i) l d.drought 0 (count i.sky.seasons)
        | Figures { no_dry = Some (Zone j); _ } -> Source_spec.lacks_dry (files_of i x) (Zone j)
        | Figures { dry = None; _ } -> false
        | Refused _ -> true)

let rec (exact_from @ total) (i : fit) (l : {l : lists | are_lists i l}) (x : {x : Season_spec.weather | is_weather i l x})
  (s : Source_spec.scene)
    (j : {j : int | 0 <= j}) (m : {m : int | m <= 80 && m <= count i.seasons})
    (ds : {ds : Season_join.drought list | Source_spec.are_droughts ds x s j m}) : {u : unit | all_exact i l ds j m} =
  Source_spec.are_droughts_def ds x s j m; all_exact_def i l ds j m;
  match ds with
  | [] -> ()
  | d :: rest ->
    Source_spec.is_drought_def d x s j; Source_spec.is_season_def d.season x s j; Shared_season.cut_def d.season x j;
    Shared_season.season_is_exact i l x j d.season; exact_from i l x s (j + 1) m rest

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
let (season_says @ total) (i : input) (l : lists) (x : Season_spec.weather) (r : {r : Source_spec.answer | is_answer i (Answer (l, x, r))})
    (k : {k : int | 0 <= k && k < count i.sky.seasons}) :
    {u : unit | Source_spec.same_name i.files.name i.sky.name
      && (match r with Figures { dry = Some d; _ } -> nth_exact (sky_of i) l d.drought 0 k | _ -> true)} =
  is_answer_def i (Answer (l, x, r));
  match r with Figures { dry = Some d; _ } -> each_exact (sky_of i) l d.drought 0 (count i.sky.seasons) k | _ -> ()

let run (i : input) : {a : answer | is_answer i a} =
  let w = sky_of i in
  if not (Source_spec.same_name i.files.name i.sky.name) then begin let a = Other_name in ghost_ (is_answer_def i a); a end
  else if not (same_years i) then begin let a = Other_years in ghost_ (is_answer_def i a); a end
  else match Weather_kernel.run w with
  | Refused c -> let a = No_weather c in ghost_ (right_def w (Refused c); is_answer_def i a); a
  | Weather (l, x) ->
    let f = files_of i x in
    let r = Source_kernel.run f in
    let a = Answer (l, x, r) in
    ghost_ (
      right_def w (Weather (l, x)); good_def w; satisfies_def w Years; same_years_def i; sky_of_def i; files_of_def i x;
        is_answer_def i a;
      Source_spec.right_def f r;
      match r with
      | Figures { dry = Some d; _ } -> Source_spec.dry_right_def f d; exact_from w l x (Source_spec.scene_of f) 0
        (count w.seasons) d.drought
      | Figures { no_dry = Some l; _ } -> Source_spec.lacks_dry_def f l
      | Figures { dry = None; _ } | Refused _ -> ());
    a
