(* The cells of one slab: what was passed east of a cell is what counts for each of its points, no point is in two cells, and a point in none is west
   of all sides, east of all, or on the line of one. *)
open Bigint
open Shape_spec
open Cell_spec
open Point_laws
open Sort_laws
open Slab_laws

(* {1 What was passed} *)

let[@def] agrees (s : passed) (q : sum) (v : t) : bool =
  match q with Of_part p -> v mod 2Z = (if has_number s.odd p then 1Z else 0Z) | Of_ring (p, r) -> turns_of s.wound p r = v | Weighted -> s.sum = v
let rec (without_it @ total) (l : t list) (v : t) (w : t) : {u : unit | has_number (without l v) w === (w <> v && has_number l w)} =
  without_def l v; has_number_def l w; has_number_def (without l v) w; match l with [] -> () | _ :: rest -> without_it rest v w
let rec (without_that @ total) (l : wound list) (p : t) (r : t) (p2 : t) (r2 : t) : {u : unit | turns_of (without_ring l p r) p2 r2 = (if p = p2 && r = r2 then 0Z else turns_of l p2 r2)} =
  without_ring_def l p r; turns_of_def l p2 r2; turns_of_def (without_ring l p r) p2 r2; match l with [] -> () | _ :: rest -> without_that rest p r p2 r2
let (passed_one @ total) (s : passed) (e : side) (q : sum) (v : {v : t | agrees s q v}) : {u : unit | agrees (pass s e) q (v + weight_at q e)} =
  let r = pass s e in pass_def s e; agrees_def s q v; agrees_def r q (v + weight_at q e); weight_at_def q e;
  match q with
  | Of_part p -> without_it s.odd e.of_part p; has_number_def (e.of_part :: s.odd) p
  | Of_ring (p, g) -> without_that s.wound e.of_part e.of_ring p g; let k = turns_of s.wound e.of_part e.of_ring + e.climbs in turns_of_def ({ p = e.of_part; r = e.of_ring; k } :: without_ring s.wound e.of_part e.of_ring) p g
  | Weighted -> ()
let (nothing_passed @ total) (q : sum) : {u : unit | agrees (start ()) q 0Z} = start_def (); agrees_def (start ()) q 0Z; match q with Of_part p -> has_number_def [] p | Of_ring (p, r) -> turns_of_def [] p r | Weighted -> ()

(* {1 Points in cells} *)

let[@def] strictly_in_cell (c : cell) (w : height_spot) : bool = is_between c.bottom c.top w && east_of_side c.to_west.of_ w && west_of_side c.to_east.of_ w
(* A cell that has the point has passed sides with this sum, and has an area. *)
let[@def] rec all_agree (q : sum) (total : t) (l : cell list) (w : height_spot) : bool = match l with [] -> true | c :: rest -> (not (strictly_in_cell c w) || (agrees c.held q total && has_area c)) && all_agree q total rest w
(* How many cells have the point. *)
let[@def] rec having (l : cell list) (w : height_spot) : t = match l with [] -> 0Z | c :: rest -> having rest w + (if strictly_in_cell c w then 1Z else 0Z)

type slab_items = { a_ : item; b_ : item; w_ : height_spot }
let[@def] slab_right (g : slab_items) (l : item list) : bool =
  good_slab g.a_ g.b_ && is_between g.a_ g.b_ g.w_ && rising l && all_pass (There (mid_above g.a_ g.b_, mid_below g.a_ g.b_, g.a_, g.b_)) l && all_pass (Calm_all (l, g.a_, g.b_)) l
let (slab_next @ total) (g : slab_items) (e : item) (rest : {l : item list | slab_right g (e :: l)}) :
    {u : unit | slab_right g rest && right_side e.of_ && (match rest with [] -> true | f :: _ -> right_side f.of_ && not_east f.of_ e.of_ g.w_)} =
  let l = e :: rest in let a = g.a_ in let b = g.b_ in let q = There (mid_above a b, mid_below a b, a, b) in let r = Calm_all (l, a, b) in
  slab_right_def g l; slab_right_def g rest; rising_def l; all_pass_def q l; all_pass_def r l; passes_def q e; passes_def r e; calm_less rest e rest a b; calm_with_def e.of_ l a b;
  match rest with [] -> () | f :: later -> all_pass_def q rest; passes_def q f; calm_with_def e.of_ rest a b; keeps_order e f a b g.w_
(* Two sides that have a point between them are apart at the middle. *)
let (is_wide @ total) (g : slab_items) (e : item) (f : item) (rest : {l : item list | slab_right g (e :: f :: l) && west_of_side e.of_ g.w_ && east_of_side f.of_ g.w_}) (held : passed) :
    {u : unit | has_area { bottom = g.a_; top = g.b_; to_west = f; to_east = e; held }} =
  let l = e :: f :: rest in let a = g.a_ in let b = g.b_ in let q = There (mid_above a b, mid_below a b, a, b) in let r = Calm_all (l, a, b) in let c = { bottom = a; top = b; to_west = f; to_east = e; held } in
  slab_right_def g l; rising_def l; all_pass_def q l; all_pass_def q (f :: rest); all_pass_def r l; all_pass_def r (f :: rest); passes_def q e; passes_def q f; passes_def r e; passes_def r f; calm_with_def e.of_ l a b; calm_with_def e.of_ (f :: rest) a b; either_way e.of_ f.of_ a b;
  (if before f e then begin keeps_order f e a b g.w_; west_of_both e.of_ f.of_ g.w_; west_of_side_def f.of_ g.w_; east_of_side_def f.of_ g.w_ end else ());
  before_def f e; has_area_def c; cell_area_def c; product (f.above * e.below - e.above * f.below) (b.above * a.below - a.above * b.below)
(* East of the first or on it is east of all or on them. *)
let rec (none_further @ total) (g : slab_items) (q : sum) (e : item) (rest : {l : item list | slab_right g (e :: l) && not (west_of_side e.of_ g.w_)}) : {u : unit | east_tally q (e :: rest) g.w_ = 0Z} =
  east_tally_def q (e :: rest) g.w_; slab_next g e rest; east_tally_def q [] g.w_;
  match rest with [] -> () | f :: later -> west_of_both f.of_ e.of_ g.w_; none_further g q f later
let rec (cells_right @ total) (g : slab_items) (q : sum) (total : t) (held : passed) (v : {v : t | agrees held q v}) (e : item)
    (rest : {l : item list | slab_right g (e :: l) && (not (west_of_side e.of_ g.w_) || total = v + east_tally q l g.w_)}) (more : {l : cell list | all_agree q total l g.w_}) :
    {u : unit | let l = row g.a_ g.b_ held e rest more in let k = having l g.w_ - having more g.w_ in all_agree q total l g.w_ && (k = 0Z || k = 1Z)
      && (if west_of_side e.of_ g.w_ then k = 1Z || not (all_pass (Off g.w_) rest) || all_pass (West g.w_) rest else k = 0Z)} =
  let w = g.w_ in let l = row g.a_ g.b_ held e rest more in row_def g.a_ g.b_ held e rest more; slab_next g e rest; all_pass_def (West w) rest; all_pass_def (Off w) rest; east_tally_def q rest w;
  match rest with
  | [] -> ()
  | f :: later ->
    let c = { bottom = g.a_; top = g.b_; to_west = f; to_east = e; held } in
    all_agree_def q total l w; having_def l w; strictly_in_cell_def c w; (if strictly_in_cell c w then is_wide g e f later held else ()); west_of_both f.of_ e.of_ w; passes_def (West w) f; on_line_of_def f.of_ w; passes_def (Off w) f; slab_right_def g rest;
    west_of_side_def f.of_ w; east_of_side_def f.of_ w;
    (if west_of_side f.of_ w then () else none_further g q f later);
    passed_one held f.of_ q v; cells_right g q total (pass held f.of_) (v + weight_at q f.of_) f later more

(* {1 One slab} *)

(* A row between heights that do not have the point between them. *)
let rec (row_apart @ total) (q : sum) (total : t) (a : item) (b : item) (w : {w : height_spot | not (is_between a b w)}) (held : passed) (e : item) (l : item list) (more : {l : cell list | all_agree q total l w}) :
    {u : unit | let k = row a b held e l more in all_agree q total k w && having k w = having more w} =
  let k = row a b held e l more in row_def a b held e l more;
  match l with [] -> () | f :: later -> all_agree_def q total k w; having_def k w; strictly_in_cell_def { bottom = a; top = b; to_west = f; to_east = e; held } w; row_apart q total a b w (pass held f.of_) f later more
let (slab_apart @ total) (q : sum) (total : t) (l : side list) (a : item) (b : item) (w : {w : height_spot | not (is_between a b w)}) (more : {l : cell list | all_agree q total l w}) :
    {u : unit | let k = slab l a b more in all_agree q total k w && having k w = having more w} =
  slab_def l a b more; match sorted (at_height (mid_above a b) (mid_below a b) l) with [] -> () | e :: rest -> row_apart q total a b w (pass (start ()) e.of_) e rest more
let (slab_told @ total) (q : sum) (l : side list) (a : item) (b : {b : item | 0Z < a.below && 0Z < b.below && sides_clear l a b && pairs_calm l a b}) (w : {w : height_spot | is_between a b w}) (more : {k : cell list | all_agree q (tally q l w) k w}) :
    {u : unit | let k = slab l a b more in let n = having k w - having more w in let items = at_height (mid_above a b) (mid_below a b) l in all_agree q (tally q l w) k w && (n = 0Z || n = 1Z)
      && (n = 1Z || not (all_pass (Off w) items) || all_pass (West w) items || tally q l w = 0Z)} =
  let m = mid_above a b in let d = mid_below a b in let items = at_height m d l in let s = sorted items in let r = There (m, d, a, b) in
  slab_is_good a b w; slab_def l a b more; picked_items q l a b w; all_calm l a b; sorted_keeps r q w items; sorted_keeps (Calm_all (items, a, b)) q w items; calm_sorted s items a b w; sorted_rises items; sorted_keeps (West w) q w items;
  let g = { a_ = a; b_ = b; w_ = w } in slab_right_def g s; east_tally_def q s w; all_pass_def (West w) s; all_pass_def (Off w) s; sorted_keeps (Off w) q w items;
  match s with
  | [] -> ()
  | e :: rest ->
    let held = pass (start ()) e.of_ in nothing_passed q; passed_one (start ()) e.of_ q 0Z; passes_def (West w) e;
    (if west_of_side e.of_ w then () else none_further g q e rest); cells_right g q (tally q l w) held (weight_at q e.of_) e rest more
