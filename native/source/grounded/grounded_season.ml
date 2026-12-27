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
    && (match r with
        | Figures { dry = Some d; _ } -> Joined.all_exact (Joined.sky_of j) l d.drought 0 (count i.sky.seasons)
        | Figures { no_dry = Some (Zone _); _ } -> true        (* [G.right] says why *)
        | Figures { dry = None; _ } -> false
        | Refused _ -> true)

module L = Grounded_laws

(* The weather changes nothing of the scene, so the same array serves. *)
let (served @ total) (i : input) (k : {k : L.good_case | k.i === i.files
      && Outline_answer.smallest (G.scene k.i).grid (G.scene k.i).region k.w}) (x : Season_spec.weather) :
    {c : L.good_case | c.i === files_of i x && c.cm2 === k.cm2 && c.w === k.w
      && Outline_answer.smallest (G.scene c.i).grid (G.scene c.i).region c.w
      && Joined.files_of { files = L.filled k; sky = i.sky } x === L.filled c} =
  let c : L.case = { i = files_of i x; first = k.first; cm2 = k.cm2; w = k.w } in
  ghost_ (
    files_of_def i x; L.serves_def k; L.serves_def c; Joined.files_of_def { files = L.filled k; sky = i.sky } x;
    L.filled_def k; L.filled_def c; L.ground_def k; L.ground_def c; G.with_ground_def k.i (L.ground k);
    G.with_ground_def c.i (L.ground c);
    let e : S.ground = { frame = G.frame_of k.i.covers; first = 0; cm2 = G.no_area } in
    G.scene_def k.i; G.scene_def c.i; G.bare_def k.i; G.bare_def c.i; G.with_ground_def k.i e; G.with_ground_def c.i e;
    S.scene_of_def (G.bare k.i); S.scene_of_def (G.bare c.i));
  c

let run (i : input) : {a : answer | is_answer i a} =
  match Grounded_kernel.prepare i.files with
  | Stop f -> let a = Not_ready f in ghost_ (Grounded_kernel.is_ready_def i.files (Stop f); is_answer_def i a); a
  | Ready k ->
    let q : Joined.input = { files = L.filled k; sky = i.sky } in
    ghost_ (
      let b = join_of i in
      Grounded_kernel.is_ready_def i.files (Ready k); join_of_def i; Joined.sky_of_def q; Joined.sky_of_def b;
      Joined.same_years_def q; Joined.same_years_def b; L.filled_def k; G.with_ground_def k.i (L.ground k); G.bare_def i.files;
      G.with_ground_def i.files { frame = G.frame_of i.files.covers; first = 0; cm2 = G.no_area });
    let o = Joined.run q in
    ghost_ (Joined.is_answer_def q o);
    match o with
    | No_weather c -> let a = No_weather c in ghost_ (is_answer_def i a); a
    | Other_name -> let a = Other_name in ghost_ (is_answer_def i a); a
    | Other_years -> let a = Other_years in ghost_ (is_answer_def i a); a
    | Answer (l, x, r) ->
      ghost_ (let c = served i k x in L.carried c r; L.seen_def r);
      match L.seen r with
      | Some v -> let a = Answer (l, x, v) in ghost_ (is_answer_def i a); a
      | None -> let never : {n : int | n < n} = 0 in Not_ready (No_area (k.w, Size never))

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
  is_answer_def i a; join_of_def i; match a with Not_ready f -> G.right_def i.files (Refused f) | _ -> ()

(* Only the weather is another one. *)
let (files_are @ total) (i : input) (x : Season_spec.weather) :
    {u : unit | let f = files_of i x in f.name === i.files.name && f.outline === i.files.outline && f.covers === i.files.covers
      && f.soil === i.files.soil && f.slope === i.files.slope && f.bins === i.files.bins
      && (let c : S.climate = f.climate in let d : S.climate = i.files.climate in
          c.name === d.name && c.rain === d.rain && c.et === d.et && c.weather === x)} =
  files_of_def i x
