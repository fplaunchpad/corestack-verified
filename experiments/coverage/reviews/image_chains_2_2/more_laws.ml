(* Two laws more. A scene that is put in at any place adds to a window what it adds alone: itself, whether it has a value, and the value. And a window has a figure exactly when one of its scenes has a value. *)
open Bigint
open Word_spec
open Asked_spec
open Chain_spec
let[@def] rec with_scene (i : t) (s : scene) (l : scene list) : scene list = match l with [] -> [ s ] | v :: r -> if i <= 0Z then s :: l else v :: with_scene (i - 1Z) s r
let[@def] sums (a : Means_spec.found) (b : Means_spec.found) (o : Means_spec.found) : bool = a.number = b.number + o.number && a.with_value = b.with_value + o.with_value && a.adds = b.adds + o.adds
let rec (scene_adds @ total) (c : chain) (trees : tree list) (w : Window_spec.window) (i : t) (s : scene) (l : scene list) :
    {u : unit | sums (Means_spec.found_in w (Means_spec.all_valued c trees (with_scene i s l))) (Means_spec.found_in w (Means_spec.all_valued c trees l)) (Means_spec.found_in w (Means_spec.all_valued c trees [ s ]))} =
  let v = Means_spec.all_valued c trees in let a = with_scene i s l in with_scene_def i s l; Means_spec.all_valued_def c trees a; Means_spec.all_valued_def c trees l; Means_spec.all_valued_def c trees [ s ]; Means_spec.all_valued_def c trees [];
  Means_spec.found_in_def w (v a); Means_spec.found_in_def w (v l); Means_spec.found_in_def w (v [ s ]); Means_spec.found_in_def w []; sums_def (Means_spec.found_in w (v a)) (Means_spec.found_in w (v l)) (Means_spec.found_in w (v [ s ]));
  match l with
  | [] -> ()
  | _ :: r -> if i <= 0Z then () else begin scene_adds c trees w (i - 1Z) s r; sums_def (Means_spec.found_in w (v (with_scene (i - 1Z) s r))) (Means_spec.found_in w (v r)) (Means_spec.found_in w (v [ s ])) end
let (has_figure @ total) (c : chain) (trees : tree list) (from : t) (behind : t) (later : t option list) :
    {u : unit | let v = Means_spec.all_valued c trees c.scenes in let f = Means_spec.found_in { Window_spec.from; behind } v in
      match Means_spec.figures c (many trees) v (Some from :: Some behind :: later) with n :: _ -> (n === None) === (f.with_value = 0Z) | [] -> false} =
  let v = Means_spec.all_valued c trees c.scenes in let w = { Window_spec.from; behind } in let f = Means_spec.found_in w v in Means_spec.figures_def c (many trees) v (Some from :: Some behind :: later); Means_spec.why_of_def f; Expect_laws.none_adds c trees w c.scenes
