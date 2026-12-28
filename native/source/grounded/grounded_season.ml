(* The weather worked out by native/source/season and the ground areas worked out here, both at once: native/source/season/
   joined.ml under this layer. Neither the weather nor the ground areas are given. Definition and code. *)
open Parts
open Weather_spec
module G = Grounded_spec
module S = Source_spec

(* The weather in [files] and the outline and unit in [sky] are not looked at. Both have the name of their watershed. *)
type input = { files : G.input; sky : Weather_spec.input }

(* What [Joined] says of the images and the years uses no ground area. *)
let[@def] join_of (i : input) : Joined.input = { files = G.bare i.files; sky = i.sky }

let[@def] files_of (i : input) (x : Season_spec.weather) : G.input =
  let f : G.input = i.files in let c : S.climate = f.climate in
  { f with climate = { name = c.name; rain = c.rain; et = c.et; weather = x } }

type answer =
  | No_weather of condition
  | Other_name
  | Other_years
  | Not_ready of G.refusal                                     (* before the weather is looked at *)
  | Answer of lists * Season_spec.weather * G.answer

let[@def] is_answer (i : input) (a : answer) =
  let j = join_of i in
  match a with
  | No_weather c -> not (satisfies (Joined.sky_of j) c)
  | Other_name -> not (S.same_name i.files.name i.sky.name)
  | Other_years -> not (Joined.same_years j)
  | Not_ready f -> G.refusal_right i.files f
  | Answer (l, x, r) ->
    good (Joined.sky_of j) && Joined.same_years j && S.same_name i.files.name i.sky.name && are_lists (Joined.sky_of j) l
    && is_weather (Joined.sky_of j) l x
    && G.right (files_of i x) r
    && (match r with Figures f -> Joined.exact_figures (Joined.sky_of j) l f | Refused _ -> true)

(* The weather changes nothing of the scene, the frame and the conditions. *)
let (weather_apart @ total) (i : input) (x : Season_spec.weather) :
    {u : unit | let a = G.bare i.files in let b = G.bare (files_of i x) in Joined.files_of (join_of i) x === b
      && S.scene_of b === S.scene_of a && S.good b = S.good a && b.covers === a.covers} =
  let f = files_of i x in let a = G.bare i.files in let b = G.bare f in
  let e : S.ground = { frame = G.frame_of i.files.covers; first = 0; cm2 = G.no_area } in
  files_of_def i x; join_of_def i; Joined.files_of_def (join_of i) x; G.bare_def i.files; G.bare_def f;
  G.with_ground_def i.files e;
  G.with_ground_def f e; S.scene_of_def a; S.scene_of_def b; S.good_def a; S.good_def b;
  let one (c : S.condition) : {u : unit | S.holds c a = S.holds c b} = S.holds_def c a; S.holds_def c b in
  one Names; one Numbers; one Years; one Frames; one Bytes; one Cells; one Bins

let run (i : input) : {a : answer | is_answer i a} =
  let o = Grounded_kernel.prepare i.files in ghost_ (Grounded_kernel.is_ready_def i.files o);
  match o with
  | Stop f -> let a = Not_ready f in ghost_ (is_answer_def i a); a
  | Ready (w, ground) ->
    let j = join_of i in let s = Joined.weather j in
    ghost_ (Joined.is_stage_def j s; join_of_def i; G.bare_def i.files;
      G.with_ground_def i.files { frame = G.frame_of i.files.covers; first = 0; cm2 = G.no_area });
    match s with
    | Stop q ->
      ghost_ (Joined.is_answer_def j q);
      (match q with
       | No_weather c -> let a = No_weather c in ghost_ (is_answer_def i a); a
       | Other_name -> let a = Other_name in ghost_ (is_answer_def i a); a
       | Other_years -> let a = Other_years in ghost_ (is_answer_def i a); a
       | Answer _ -> let never : {n : int | n < n} = 0 in Not_ready (No_area (w, Size never)))
    | Ready (l, x) ->
      let g = files_of i x in let at = Earth.area (G.frame_of g.covers) in
      ghost_ (weather_apart i x; files_of_def i x; G.scene_def i.files);
      let f = Source_kernel.figures (G.bare g) at w ground in
      let a = Answer (l, x, Figures f) in
      ghost_ (Joined.figures_exact j l x at f; G.right_def g (Figures f); is_answer_def i a); a

(* {1 What the contract says of the input as it is}  In the words of [Joined], for the files with the bare ground and the images.
   Each reason is so, and figures are right for the files with the weather that the images give. *)
let (says @ total) (i : input) (a : {a : answer | is_answer i a}) :
    {u : unit | let j : Joined.input = { files = G.bare i.files; sky = i.sky } in let sky = Joined.sky_of j in match a with
      | No_weather c -> not (satisfies sky c)
      | Other_name -> not (S.same_name i.files.name i.sky.name)
      | Other_years -> not (Joined.same_years j)
      | Not_ready f -> G.right i.files (Refused f)
      | Answer (l, x, r) -> good sky && Joined.same_years j && S.same_name i.files.name i.sky.name && are_lists sky l
        && is_weather sky l x && G.right (files_of i x) r
        && (match r with Figures { dry = Some d; _ } -> Joined.all_exact sky l d.drought 0 (count i.sky.seasons) | _ -> true)} =
  is_answer_def i a; join_of_def i; let sky = Joined.sky_of (join_of i) in Joined.sky_of_def (join_of i);
  match a with
  | Not_ready f -> G.right_def i.files (Refused f)
  | Answer (l, _, Figures f) -> Joined.exact_figures_def sky l f
  | _ -> ()

(* Only the weather is another one. *)
let (files_are @ total) (i : input) (x : Season_spec.weather) :
    {u : unit | let f = files_of i x in f.name === i.files.name && f.outline === i.files.outline && f.covers === i.files.covers
      && f.soil === i.files.soil && f.slope === i.files.slope && f.bins === i.files.bins
      && (let c : S.climate = f.climate in let d : S.climate = i.files.climate in
          c.name === d.name && c.rain === d.rain && c.et === d.et && c.weather === x)} =
  files_of_def i x
