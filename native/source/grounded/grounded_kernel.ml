(* From the numbers of the files to the figures of one watershed, with the ground areas worked out here. *)
open Stages
open Parts
open Shared_whole
open Grounded_spec
module S = Source_spec
module L = Source_laws

(* The smallest window that holds the outline with the areas of its rows, or why the input is refused. *)
type ready = Ready of Outline_answer.window * Zone.areas | Stop of refusal

let[@def] is_ready (i : input) (o : ready) =
  let f = frame_of i.covers in let s = scene i in
  match o with
  | Ready (w, a) -> S.good (bare i) && Outline_answer.window_right s.grid s.region w && Outline_answer.smallest s.grid s.region w
    && L.ground_held (Earth.area f) a w.row w.height && all_have f w.row w.height
  | Stop r -> refusal_right i r

let rec (all_held @ total) (a : int iarray) (f : frame) (row : int) (n : {n : int | Earth.holds a f row n}) :
    {u : unit | all_have f row n} =
  Earth.holds_def a f row n; all_have_def f row n; if n <= 0 then () else all_held a f row (n - 1)
[@@decreases let n : int = n in if 0 < n then n else 0]

let prepare (i : input) : {o : ready | is_ready i o} =
  let b = bare i in
  let stop (r : {r : refusal | refusal_right i r}) : {o : ready | is_ready i o} =
    let o = Stop r in ghost_ (is_ready_def i o); o in
  match Source_kernel.fault b with
  | Some c -> let r = Not c in ghost_ (refusal_right_def i r); stop r
  | None ->
    let s = scene i in let f = frame_of i.covers in
    let found = Outline_kernel.outline s.grid s.region in
    ghost_ (Outline_answer.right_def s.grid s.region found);
    match found with
    | Outline w ->
      ghost_ (Outline_answer.window_right_def s.grid s.region w; S.good_def b; S.holds_def Numbers b; bare_def i;
        with_ground_def i { frame = f; first = 0; cm2 = no_area });
      (match Earth.areas f w.row w.height with
       | Areas a ->
         let at = Earth.area f in
         let (value @ total) (k : {k : int | 0 <= k && k < w.height}) : {v : int | v = at (w.row + k)} =
           ghost_ (Earth.area_def f (w.row + k); Earth.held a f w.row w.height k; Ground_answer.at_def a k);
           Iarray.Refined.get a k in
         let ground = Source_layers.areas at w.row w.height value in let o = Ready (w, ground) in
         ghost_ (all_held a f w.row w.height; is_ready_def i o); o
       | Lack l -> let r = No_area (w, l) in ghost_ (refusal_right_def i r); stop r)
    | _ -> let r = No_window found in ghost_ (refusal_right_def i r); stop r

(* Not total: memory can run out, and it stops when library code fills an array wrongly. *)
let run (i : input) : {a : answer | right i a} =
  let o = prepare i in ghost_ (is_ready_def i o);
  match o with
  | Stop r -> let a = Refused r in ghost_ (right_def i a); a
  | Ready (w, ground) ->
    ghost_ (scene_def i); let at = Earth.area (frame_of i.covers) in
    let a = Figures (Source_kernel.figures (bare i) at w ground) in ghost_ (right_def i a); a
