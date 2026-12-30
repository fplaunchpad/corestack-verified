(* The walls that [walls_of] gives are in order, and for each point of the row those to the east of it turn once around it when it is in the shape, and not at
   all when it is not. *)
open Bigint
open In_shapes
open Shape_spec
open Cell_spec
open Point_laws
open Sort_laws
open Slab_laws
open Border_spec
open Count_laws
open Spot_laws
open Meet_laws
open Wall_laws
open Seen_laws

(* {1 The items of a row}  in order at its middle, and no two of them cross in it. *)

let[@def] sound_item (e : item) (a : item) (b : item) : bool = passes (There (mid_above a b, mid_below a b, a, b)) e
let[@def] rec sound (l : item list) (a : item) (b : item) : bool =
  match l with [] -> true | e :: rest -> sound_item e a b && calm_with e.of_ rest a b && (match rest with [] -> true | f :: _ -> before e f) && sound rest a b
let rec (is_sound @ total) (l : item list) (a : item) (b : {b : item | rising l && all_pass (There (mid_above a b, mid_below a b, a, b)) l && all_pass (Calm_all (l, a, b)) l}) : {u : unit | sound l a b} =
  sound_def l a b; rising_def l; all_pass_def (There (mid_above a b, mid_below a b, a, b)) l; let q = Calm_all (l, a, b) in all_pass_def q l;
  match l with [] -> () | e :: rest -> sound_item_def e a b; passes_def q e; calm_with_def e.of_ l a b; calm_less rest e rest a b; is_sound rest a b
let (item_place @ total) (e : item) (f : item) (a : item) (b : {b : item | good_slab a b && sound_item e a b && sound_item f a b}) :
    {u : unit | 0Z < e.below && 0Z < f.below && e.below = e.of_.rise && f.below = f.of_.rise && before e f === not (is_west e.of_ f.of_ (mid a b))} =
  let m = mid_above a b in let d = mid_below a b in let q = There (m, d, a, b) in sound_item_def e a b; sound_item_def f a b; passes_def q e; passes_def q f; right_side_def e.of_; right_side_def f.of_;
  mid_def a b; height_def m d; let h = mid a b in is_west_def e.of_ f.of_ h; place_def e.of_ h; place_def f.of_ h; before_def e f
(* [e] and a later item: at one place of the middle they are in one line, and else the later one is to the west of it in the row. *)
let (one_place_one_line @ total) (e : {e : side | 0Z < e.rise}) (f : {f : side | 0Z < f.rise && true}) (a : item) (b : {b : item | good_slab a b && not (is_west e f (mid a b)) && not (is_west f e (mid a b)) && not (cross_between e f a b)}) : {u : unit | one_line e f} =
  let h = mid a b in mid_between a b; is_west_def e f h; is_west_def f e h; gap_def e f h; meets_never e f a b h
let (stays_in_order @ total) (e : {e : side | 0Z < e.rise}) (f : {f : side | 0Z < f.rise}) (a : item) (b : {b : item | good_slab a b && not (is_west e f (mid a b)) && not (cross_between e f a b)}) (w : {w : height_spot | from_base a b w}) :
    {u : unit | (west_of_side e w || not (west_of_side f w)) && (is_west f e (mid a b) || (one_line e f && west_of_side e w === west_of_side f w)) && (not (is_west f e (mid a b)) || clear_west e f a b)} =
  let h = height_at w in in_row_is a b w; from_base_def a b w; beneath_def a w; level_def a w; beneath_def b w; level_def b w; clear_west_def e f a b;
  if is_west f e (mid a b) then begin stays_west e f a b h; west_told e f h w end else begin one_place_one_line e f a b; same_line e f w end
(* The items that come later. *)
let[@def] rec all_later (e : side) (l : item list) (a : item) (b : item) : bool = match l with [] -> true | f :: rest -> 0Z < f.of_.rise && clear_west e f.of_ a b && all_later e rest a b
let rec (later_west @ total) (e : item) (l : item list) (a : item) (b : {b : item | good_slab a b && sound_item e a b && calm_with e.of_ l a b && sound l a b && (match l with [] -> true | f :: _ -> not (before f e))}) : {u : unit | all_later e.of_ l a b} =
  all_later_def e.of_ l a b; calm_with_def e.of_ l a b; sound_def l a b;
  match l with [] -> () | f :: rest -> item_place e f a b; item_place f e a b; clear_west_def e.of_ f.of_ a b;
    (match rest with [] -> () | g :: _ -> sound_def rest a b; item_place g e a b; item_place f g a b; if before g e then reach_over f g e else ()); later_west e rest a b

(* {1 The walls}  are some of the items. *)

let[@def] rec pass_all (held : passed) (l : item list) : passed = match l with [] -> held | e :: rest -> pass_all (pass held e.of_) rest
let rec (walls_later @ total) (e : side) (fill : fill) (held : passed) (inside : bool) (l : item list) (a : item) (b : {b : item | all_later e l a b}) : {u : unit | all_clear e (walls_of fill held inside l) a b} =
  let k = walls_of fill held inside l in walls_of_def fill held inside l; all_later_def e l a b; all_clear_def e k a b;
  match l with [] -> () | f :: rest -> let past = pass held f.of_ in let next = is_in fill past in
    if (match rest with [] -> false | g :: _ -> before g f) then walls_later e fill past inside rest a b
    else begin walls_later e fill past next rest a b; all_clear_def e ({ along = f.of_; north = next } :: walls_of fill past next rest) a b end
let rec (walls_good @ total) (fill : fill) (held : passed) (inside : bool) (l : item list) (a : item) (b : {b : item | good_slab a b && sound l a b && not (is_in fill (pass_all held l)) && (match l with [] -> not inside | _ -> true)}) :
    {u : unit | good_walls inside (walls_of fill held inside l) a b} =
  let k = walls_of fill held inside l in walls_of_def fill held inside l; sound_def l a b; good_walls_def inside k a b; pass_all_def held l;
  match l with [] -> () | e :: rest -> let past = pass held e.of_ in let next = is_in fill past in pass_all_def past rest; item_place e e a b;
    if (match rest with [] -> false | g :: _ -> before g e) then walls_good fill past inside rest a b
    else begin later_west e rest a b; walls_good fill past next rest a b; walls_later e.of_ fill past next rest a b end

(* {1 What turns around a point} *)

let rec (goes_east_first @ total) (l : item list) (a : item) (b : {b : item | good_slab a b && sound l a b}) (w : {w : height_spot | from_base a b w}) : {u : unit | east_first w l && (match l with [] -> true | e :: _ -> west_of_side e.of_ w || none_west w l)} =
  east_first_def w l; none_west_def w l; sound_def l a b;
  match l with [] -> () | e :: rest -> goes_east_first rest a b w; none_west_def w rest; calm_with_def e.of_ rest a b;
    match rest with [] -> () | f :: _ -> sound_def rest a b; item_place e f a b; stays_in_order e.of_ f.of_ a b w
let rec (no_turns @ total) (fill : fill) (held : passed) (inside : bool) (l : item list) (w : {w : height_spot | none_west w l}) : {u : unit | wall_turns w (walls_of fill held inside l) = 0Z} =
  let k = walls_of fill held inside l in walls_of_def fill held inside l; none_west_def w l; wall_turns_def w k;
  match l with [] -> () | e :: rest -> let past = pass held e.of_ in let next = is_in fill past in
    if (match rest with [] -> false | g :: _ -> before g e) then no_turns fill past inside rest w
    else begin no_turns fill past next rest w; wall_turns_def w ({ along = e.of_; north = next } :: walls_of fill past next rest) end
let rec (walls_turn @ total) (fill : fill) (held : passed) (inside : bool) (l : item list) (a : item) (b : {b : item | good_slab a b && sound l a b})
    (w : {w : height_spot | from_base a b w && (inside === is_in fill held || (match l with [] -> false | e :: _ -> west_of_side e.of_ w))}) :
    {u : unit | wall_turns w (walls_of fill held inside l) = one_if (is_in fill (held_east w held l)) - one_if inside} =
  let k = walls_of fill held inside l in walls_of_def fill held inside l; wall_turns_def w k; held_east_def w held l; sound_def l a b;
  match l with [] -> () | e :: rest ->
    if west_of_side e.of_ w then begin
      let past = pass held e.of_ in let next = is_in fill past in
      if (match rest with [] -> false | g :: _ -> before g e) then begin
        (match rest with [] -> () | g :: _ -> sound_def rest a b; item_place e g a b; item_place g e a b; calm_with_def e.of_ rest a b; stays_in_order e.of_ g.of_ a b w);
        walls_turn fill past inside rest a b w end
      else begin walls_turn fill past next rest a b w; wall_turns_def w ({ along = e.of_; north = next } :: walls_of fill past next rest) end end
    else begin goes_east_first l a b w; no_turns fill held inside l w end
