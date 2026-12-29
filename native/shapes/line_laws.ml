(* The lines on which the laws of area_laws.ml say nothing are lines: in the equation of each of them one of x and y counts. So a point is on one of them only by
   accident, and the lines of an outline depend on nothing but the outline. *)
open Bigint
open Shape_spec
open Cell_spec
open Sort_laws
open Slab_laws
open Cell_laws
open Held_laws
open Area_laws

let rec (of_heights @ total) (l : {l : item list | all_pass Positive l}) (more : {k : level_line list | true_lines k}) : {u : unit | true_lines (height_lines l more)} =
  height_lines_def l more; all_pass_def Positive l; true_lines_def (height_lines l more); match l with [] -> () | h :: rest -> passes_def Positive h; of_heights rest more
let rec (of_sides @ total) (l : {l : side list | right_sides l}) (more : {k : level_line list | true_lines k}) : {u : unit | true_lines (side_lines l more)} =
  side_lines_def l more; right_sides_def l; true_lines_def (side_lines l more); match l with [] -> () | e :: rest -> right_side_def e; of_sides rest more
let (heights_positive @ total) (l : {l : side list | right_sides l}) (bottom : t) (top : {t_ : t | bottom < t_}) : {u : unit | all_pass Positive (heights_of (passing bottom top l) bottom top)} =
  let here = passing bottom top l in let s = { bottom_ = bottom; top_ = top } in let h = height top 1Z in let a = height bottom 1Z in let k = crossings bottom top here [ h ] in let raw = side_ends bottom top here k in
  let w = { x_ = 0Z; y_ = 0Z; n_ = 1Z } in let f = first_test s in let g = last_test s in
  heights_of_def here bottom top; few_right l bottom top; height_def top 1Z; height_def bottom 1Z; before_def h h; before_def a h;
  all_pass_def Positive [ h ]; all_pass_def f [ h ]; all_pass_def g [ h ]; all_pass_def Positive []; all_pass_def f []; all_pass_def g []; passes_def Positive h; passes_def f h; passes_def g h;
  crossings_right s here [ h ]; ends_right s here k; sorted_keeps Positive Weighted w raw
let rec (of_strips @ total) (l : {l : side list | right_sides l}) (u : t) (bottom : t) (top : t) : {u_ : unit | true_lines (strip_lines l u bottom top)} =
  strip_lines_def l u bottom top; true_lines_def []; true_lines_def [ { go_east = 0Z; go_north = 1Z; to_ = bottom } ]; true_lines_def (strip_lines l u bottom top);
  if 0Z < u && bottom < top then begin of_strips l u (bottom + u) top; heights_positive l bottom (bottom + u); of_heights (heights_of (passing bottom (bottom + u) l) bottom (bottom + u)) (strip_lines l u (bottom + u) top) end else ()
[@@decreases if bottom < top then top - bottom else 0Z]
let (of_range @ total) (g : range) : {u : unit | true_lines (lines_in g)} =
  let l = sides_of_both g.pair in let v = strip_height (passing g.bottom_of g.top_of l) g.bottom_of g.top_of in
  lines_in_def g; both_right g.pair; lines_between_def l g.bottom_of g.top_of; of_strips l v g.bottom_of g.top_of; of_sides l (strip_lines l v g.bottom_of g.top_of)
let (true_told @ total) (o : outline) (p : outline) : {u : unit | true_lines (lines_of o) && true_lines (lines_of_both o p)} =
  lines_of_def o; lines_of_both_def o p; of_range (range_of o); of_range (range_of_both o p)
