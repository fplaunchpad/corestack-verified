(* The cells of a list of sides: for a point strictly within a cell the sides that were passed are those that count for it, no point is strictly within
   two cells, and a point in none lies on one of finitely many lines, or no side counts for it, or it is west of all sides at its height. *)
open Bigint
open Outline_spec
open Cell_spec
open Point_laws
open Sort_laws
open Slab_laws
open Row_laws

(* {1 Lines}  of the points (x / n, y / n) with [go_east] x + [go_north] y = [to_] n. *)

type level_line = { go_east : t; go_north : t; to_ : t }
let[@def] on_line (l : level_line) (w : height_spot) : bool = l.go_east * w.x_ + l.go_north * w.y_ = l.to_ * w.n_
let[@def] rec on_lines (l : level_line list) (w : height_spot) : bool = match l with [] -> false | k :: rest -> on_line k w || on_lines rest w
let[@def] rec true_lines (l : level_line list) : bool = match l with [] -> true | k :: rest -> (k.go_east <> 0Z || k.go_north <> 0Z) && true_lines rest
let[@def] rec height_lines (l : item list) (more : level_line list) : level_line list = match l with [] -> more | h :: rest -> { go_east = 0Z; go_north = h.below; to_ = h.above } :: height_lines rest more
let[@def] rec side_lines (l : side list) (more : level_line list) : level_line list = match l with [] -> more | e :: rest -> { go_east = e.rise; go_north = 0Z - e.lean; to_ = e.cut } :: side_lines rest more
let[@def] heights_of (here : side list) (bottom : t) (top : t) : item list = sorted (side_ends bottom top here (crossings bottom top here [ height top 1Z ]))
let[@def] rec strip_lines (l : side list) (u : t) (bottom : t) (top : t) : level_line list =
  let first = { go_east = 0Z; go_north = 1Z; to_ = bottom } in
  if 0Z < u && bottom < top then
    let next = if top < bottom + u then top else bottom + u in first :: height_lines (heights_of (passing bottom next l) bottom next) (strip_lines l u next top)
  else [ first ]
[@@decreases if bottom < top then top - bottom else 0Z]

let rec (height_lines_have @ total) (l : item list) (more : level_line list) (w : height_spot) : {u : unit | not (on_lines more w) || on_lines (height_lines l more) w} =
  height_lines_def l more; on_lines_def (height_lines l more) w; match l with [] -> () | _ :: rest -> height_lines_have rest more w
let rec (side_lines_have @ total) (l : side list) (more : level_line list) (w : height_spot) : {u : unit | not (on_lines more w) || on_lines (side_lines l more) w} =
  side_lines_def l more; on_lines_def (side_lines l more) w; match l with [] -> () | _ :: rest -> side_lines_have rest more w
let[@def] at_height_of (h : item) (w : height_spot) : bool = h.above * w.n_ = w.y_ * h.below
let[@def] rec at_some_height (l : item list) (w : height_spot) : bool = match l with [] -> false | h :: rest -> at_height_of h w || at_some_height rest w
let rec (heights_on_lines @ total) (l : item list) (more : level_line list) (w : {w : height_spot | at_some_height l w}) : {u : unit | on_lines (height_lines l more) w} =
  height_lines_def l more; let k = height_lines l more in on_lines_def k w; at_some_height_def l w;
  match l with [] -> () | h :: rest -> at_height_of_def h w; on_line_def { go_east = 0Z; go_north = h.below; to_ = h.above } w; if at_height_of h w then () else heights_on_lines rest more w
let[@def] rec on_a_side (l : side list) (w : height_spot) : bool = match l with [] -> false | e :: rest -> on_line_of e w || on_a_side rest w
let rec (sides_on_lines @ total) (l : side list) (more : level_line list) (w : {w : height_spot | on_a_side l w}) : {u : unit | on_lines (side_lines l more) w} =
  side_lines_def l more; let k = side_lines l more in on_lines_def k w; on_a_side_def l w;
  match l with [] -> () | e :: rest ->
    on_line_of_def e w; west_of_side_def e w; east_of_side_def e w; on_line_def { go_east = e.rise; go_north = 0Z - e.lean; to_ = e.cut } w; if on_line_of e w then () else sides_on_lines rest more w

(* {1 Is_from items to sides} *)

(* Each side at the height of the point is east of it. *)
let[@def] rec all_east (l : side list) (w : height_spot) : bool = match l with [] -> true | e :: rest -> (not (spans e w) || west_of_side e w) && all_east rest w
let rec (items_to_sides @ total) (l : side list) (a : item) (b : {b : item | good_slab a b && sides_clear l a b}) (w : {w : height_spot | is_between a b w}) :
    {u : unit | let k = at_height (mid_above a b) (mid_below a b) l in (not (all_pass (West w) k) || all_east l w) && (all_pass (Off w) k || on_a_side l w)} =
  let m = mid_above a b in let d = mid_below a b in let k = at_height m d l in
  at_height_def m d l; sides_clear_def l a b; all_pass_def (West w) k; all_pass_def (Off w) k; all_east_def l w; on_a_side_def l w; mid_right a b; is_between_def a b w;
  match l with [] -> () | e :: later ->
    items_to_sides later a b w; there_or_not e a b m d; there_or_not e a b w.y_ w.n_; spans_def e w; let i = { above = 0Z - (e.cut * d + m * e.lean); below = e.rise; of_ = e } in passes_def (West w) i; passes_def (Off w) i

(* {1 One strip} *)

let[@def transparent] not_above (w : height_spot) (a : item) : bool = w.y_ * a.below <= a.above * w.n_
let rec (slabs_above @ total) (q : t) (total : t) (l : side list) (a : {a : item | 0Z < a.below}) (heights : {h : item list | rising (a :: h) && all_pass Positive h}) (w : {w : height_spot | not_above w a}) (more : {l : cell list | all_agree q total l w}) :
    {u : unit | let k = slabs l a heights more in all_agree q total k w && having k w = having more w} =
  slabs_def l a heights more; rising_def (a :: heights); all_pass_def Positive heights;
  match heights with [] -> () | b :: later ->
    passes_def Positive b; before_def a b; is_between_def a b w;
    let _ : {u : unit | not_above w b} = scaled b.below (w.y_ * a.below) (a.above * w.n_); scaled w.n_ (a.above * b.below) (b.above * a.below); scaled a.below (w.y_ * b.below) (b.above * w.n_);
      let _ : {u : unit | b.below * (w.y_ * a.below) = a.below * (w.y_ * b.below) && b.below * (a.above * w.n_) = w.n_ * (a.above * b.below) && w.n_ * (b.above * a.below) = a.below * (b.above * w.n_)} = () in () in
    slabs_above q total l b later w more; slab_apart q total l a b w (slabs l b later more)
let[@def] cells_are_told (n : t) (q : t) (l : side list) (w : height_spot) : bool = n = 1Z || on_a_side l w || all_east l w || tally q l w = 0Z
(* [all] are all heights of the strip, and the last of them is the top. *)
let[@def] rec ends_with (l : item list) (top : t) : bool = match l with [] -> false | h :: rest -> (match rest with [] -> h.above = top * h.below | _ -> ends_with rest top)
let rec (slabs_told @ total) (q : t) (s : span) (l : {l : side list | right_sides l}) (all : {k : item list | k === heights_of l s.bottom_ s.top_ && all_pass Positive k && all_pass (last_test s) k})
    (a : {a : item | 0Z < a.below && s.bottom_ * a.below <= a.above}) (heights : {h : item list | rising (a :: h) && all_pass Positive h && all_pass (last_test s) h && in_order_of all a h})
    (w : {w : height_spot | a.above * w.n_ <= w.y_ * a.below}) (more : {k : cell list | all_agree q (tally q l w) k w}) :
    {u : unit | let k = slabs l a heights more in let n = having k w - having more w in all_agree q (tally q l w) k w && (n = 0Z || n = 1Z)
      && (cells_are_told n q l w || at_height_of a w || at_some_height heights w || not (ends_with heights s.top_) || s.top_ * w.n_ <= w.y_)} =
  slabs_def l a heights more; rising_def (a :: heights); all_pass_def Positive heights; all_pass_def (last_test s) heights; let total = tally q l w in at_height_of_def a w; at_some_height_def heights w; ends_with_def heights s.top_;
  match heights with [] -> () | b :: later ->
    passes_def Positive b; passes_def (last_test s) b; height_def s.top_ 1Z; before_def b (height s.top_ 1Z); before_def a b; is_between_def a b w; at_height_of_def b w;
    if w.y_ * b.below < b.above * w.n_ then begin
      slabs_above q total l b later w more;
      if a.above * w.n_ < w.y_ * a.below then begin
        let raw = side_ends s.bottom_ s.top_ l (crossings s.bottom_ s.top_ l [ height s.top_ 1Z ]) in
        heights_of_def l s.bottom_ s.top_; in_span_def s a b; all_outside all a b later; sorted_keeps (Outside (a, b)) q w raw; ends_clear s l (crossings s.bottom_ s.top_ l [ height s.top_ 1Z ]) a b; pairs_clear s l [ height s.top_ 1Z ] a b;
        let next = slabs l b later more in slab_is_good a b w; slab_told q l a b w next; items_to_sides l a b w; cells_are_told_def (having (slab l a b next) w - having more w) q l w end
      else slab_apart q total l a b w (slabs l b later more) end
    else begin
      placed_on all a b later; rising_def (b :: later); scaled b.below (s.bottom_ * a.below) a.above; scaled a.below (s.bottom_ * b.below) b.above;
      let _ : {u : unit | b.below * (s.bottom_ * a.below) = a.below * (s.bottom_ * b.below)} = () in
      slabs_told q s l all b later w more; slab_apart q total l a b w (slabs l b later more);
      (match later with [] -> scaled b.below (s.top_ * w.n_) w.y_; (let _ : {u : unit | b.below * (s.top_ * w.n_) = (s.top_ * b.below) * w.n_} = () in ()) | _ -> ()) end
(* The top is among the heights, and none is after it, so it is the last. *)
let rec (ends_at_top @ total) (l : {l : item list | rising l && all_pass Positive l}) (top : {t_ : t | all_pass (Until (height t_ 1Z)) l && not (all_pass (Is_below (height t_ 1Z)) l)}) : {u : unit | ends_with l top} =
  let h = height top 1Z in ends_with_def l top; rising_def l; all_pass_def Positive l; all_pass_def (Until h) l; all_pass_def (Is_below h) l; height_def top 1Z;
  match l with [] -> () | p :: rest ->
    passes_def Positive p; passes_def (Until h) p; passes_def (Is_below h) p; before_def p h; before_def h p; all_pass_def (Is_below h) rest;
    (match rest with [] -> () | r :: _ -> all_pass_def Positive rest; passes_def Positive r; passes_def (Is_below h) r; (if before h p then reach_over h p r else ()); ends_at_top rest top)
let rec (few_sides @ total) (q : t) (l : side list) (bottom : t) (top : t) (w : {w : height_spot | bottom * w.n_ < w.y_ && w.y_ < top * w.n_}) :
    {u : unit | let k = passing bottom top l in tally q k w = tally q l w && all_east k w === all_east l w && (not (on_a_side k w) || on_a_side l w)} =
  let k = passing bottom top l in passing_def bottom top l; tally_def q l w; tally_def q k w; all_east_def l w; all_east_def k w; on_a_side_def l w; on_a_side_def k w;
  match l with [] -> () | e :: later -> few_sides q later bottom top w; counts_def e w; spans_def e w; scaled w.n_ top e.low; scaled w.n_ e.high bottom; scaled w.n_ e.low top; scaled w.n_ bottom e.high
let rec (few_right @ total) (l : {l : side list | right_sides l}) (bottom : t) (top : t) : {u : unit | right_sides (passing bottom top l)} =
  passing_def bottom top l; right_sides_def l; right_sides_def (passing bottom top l); match l with [] -> () | _ :: later -> few_right later bottom top
(* Points at the top or above it are in no cell. *)
let rec (slabs_below @ total) (q : t) (total : t) (l : side list) (s : span) (a : item) (heights : {h : item list | all_pass Positive h && all_pass (last_test s) h}) (w : {w : height_spot | s.top_ * w.n_ <= w.y_}) (more : {l : cell list | all_agree q total l w}) :
    {u : unit | let k = slabs l a heights more in all_agree q total k w && having k w = having more w} =
  slabs_def l a heights more; all_pass_def Positive heights; all_pass_def (last_test s) heights; height_def s.top_ 1Z;
  match heights with [] -> () | b :: later ->
    passes_def Positive b; passes_def (last_test s) b; before_def b (height s.top_ 1Z); is_between_def a b w;
    scaled w.n_ b.above (s.top_ * b.below); scaled b.below (s.top_ * w.n_) w.y_; let _ : {u : unit | w.n_ * (s.top_ * b.below) = b.below * (s.top_ * w.n_)} = () in
    slabs_below q total l s b later w more; slab_apart q total l a b w (slabs l b later more)
(* What is put in front of the top leaves it there. *)
let (inner_keep_top @ total) (s : span) (v : t) (rest : item list) (h : {h : item | not (all_pass (Is_below h) rest)}) : {u : unit | not (all_pass (Is_below h) (inner s.bottom_ s.top_ v rest))} = inner_kept s v rest (Is_below h)
let rec (ends_keep_top @ total) (s : span) (l : side list) (rest : item list) (h : {h : item | not (all_pass (Is_below h) rest)}) : {u : unit | not (all_pass (Is_below h) (side_ends s.bottom_ s.top_ l rest))} =
  side_ends_def s.bottom_ s.top_ l rest; match l with [] -> () | e :: later -> ends_keep_top s later rest h; let more = side_ends s.bottom_ s.top_ later rest in inner_keep_top s e.high more h; inner_keep_top s e.low (inner s.bottom_ s.top_ e.high more) h
let (crossing_keeps_top @ total) (s : span) (e : side) (f : side) (rest : item list) (h : {h : item | not (all_pass (Is_below h) rest)}) : {u : unit | not (all_pass (Is_below h) (crossing s.bottom_ s.top_ e f rest))} =
  if all_pass (Is_below h) (crossing s.bottom_ s.top_ e f rest) then is_cut_past s e f rest (Is_below h) else ()
let rec (crossings_of_keep_top @ total) (s : span) (e : side) (l : side list) (rest : item list) (h : {h : item | not (all_pass (Is_below h) rest)}) : {u : unit | not (all_pass (Is_below h) (crossings_of s.bottom_ s.top_ e l rest))} =
  crossings_of_def s.bottom_ s.top_ e l rest; match l with [] -> () | f :: later -> crossings_of_keep_top s e later rest h; crossing_keeps_top s e f (crossings_of s.bottom_ s.top_ e later rest) h
let rec (crossings_past_top @ total) (s : span) (l : side list) (rest : item list) (h : {h : item | not (all_pass (Is_below h) rest)}) : {u : unit | not (all_pass (Is_below h) (crossings s.bottom_ s.top_ l rest))} =
  crossings_def s.bottom_ s.top_ l rest; match l with [] -> () | e :: later -> crossings_past_top s later rest h; crossings_of_keep_top s e later (crossings s.bottom_ s.top_ later rest) h
let (crossings_keep_top @ total) (s : span) (l : side list) (h : {h : item | not (all_pass (Is_below h) [ h ])}) : {u : unit | not (all_pass (Is_below h) (crossings s.bottom_ s.top_ l [ h ]))} = crossings_past_top s l [ h ] h
let (strip_told @ total) (q : t) (l : {l : side list | right_sides l}) (bottom : t) (top : {t_ : t | bottom < t_}) (w : height_spot) (more : {k : cell list | all_agree q (tally q l w) k w}) :
    {u : unit | let k = strip l bottom top more in let n = having k w - having more w in all_agree q (tally q l w) k w && (n = 0Z || n = 1Z) && (n = 0Z || (bottom * w.n_ < w.y_ && w.y_ < top * w.n_))
      && (cells_are_told n q l w || w.y_ <= bottom * w.n_ || at_some_height (heights_of (passing bottom top l) bottom top) w || top * w.n_ <= w.y_)} =
  let here = passing bottom top l in let s = { bottom_ = bottom; top_ = top } in let h = height top 1Z in let a = height bottom 1Z in let raw = side_ends bottom top here (crossings bottom top here [ h ]) in let heights = heights_of here bottom top in
  strip_def l bottom top more; heights_of_def here bottom top; few_right l bottom top; height_def top 1Z; height_def bottom 1Z; before_def h h; before_def a h;
  let f = first_test s in let g = last_test s in
  all_pass_def Positive [ h ]; all_pass_def f [ h ]; all_pass_def g [ h ]; all_pass_def (Is_below h) [ h ]; all_pass_def Positive []; all_pass_def f []; all_pass_def g []; passes_def Positive h; passes_def f h; passes_def g h; passes_def (Is_below h) h;
  crossings_right s here [ h ]; ends_right s here (crossings bottom top here [ h ]);
  sorted_keeps Positive q w raw; sorted_keeps f q w raw; sorted_keeps g q w raw; sorted_keeps (Is_below h) q w raw; sorted_rises raw; crossings_keep_top s here h; ends_keep_top s here (crossings bottom top here [ h ]) h; ends_at_top heights top;
  rising_def (a :: heights); all_pass_def f heights; (match heights with [] -> () | b :: _ -> passes_def f b); placed_first heights a; at_height_of_def a w;
  if w.y_ <= bottom * w.n_ then slabs_above q (tally q l w) here a heights w more
  else if top * w.n_ <= w.y_ then slabs_below q (tally q l w) here s a heights w more
  else begin few_sides q l bottom top w; slabs_told q s here heights a heights w more; let n = having (strip l bottom top more) w - having more w in cells_are_told_def n q here w; cells_are_told_def n q l w end

(* {1 All strips} *)

let rec (strips_above @ total) (q : t) (l : {l : side list | right_sides l}) (u : t) (bottom : t) (top : t) (w : {w : height_spot | w.y_ <= bottom * w.n_}) : {u_ : unit | let k = strips l u bottom top in all_agree q (tally q l w) k w && having k w = 0Z} =
  strips_def l u bottom top; all_agree_def q (tally q l w) [] w; having_def [] w;
  if 0Z < u && bottom < top then begin let next = if top < bottom + u then top else bottom + u in scaled w.n_ bottom next; strips_above q l u next top w; strip_told q l bottom next w (strips l u next top) end else ()
[@@decreases if bottom < top then top - bottom else 0Z]
let rec (strips_told @ total) (q : t) (l : {l : side list | right_sides l}) (u : {u : t | 0Z < u}) (bottom : t) (top : t) (w : height_spot) :
    {u_ : unit | let k = strips l u bottom top in let n = having k w in all_agree q (tally q l w) k w && (n = 0Z || n = 1Z)
      && (cells_are_told n q l w || on_lines (strip_lines l u bottom top) w || w.y_ < bottom * w.n_ || top * w.n_ <= w.y_)} =
  let k = strips l u bottom top in strips_def l u bottom top; all_agree_def q (tally q l w) [] w; having_def [] w; strip_lines_def l u bottom top; let lines = strip_lines l u bottom top in on_lines_def lines w;
  let first = { go_east = 0Z; go_north = 1Z; to_ = bottom } in on_line_def first w; on_lines_def [] w;
  if bottom < top then begin
    let next = if top < bottom + u then top else bottom + u in let later = strips l u next top in let hs = heights_of (passing bottom next l) bottom next in let more = strip_lines l u next top in
    strips_told q l u next top w; strip_told q l bottom next w later; height_lines_have hs more w; (if at_some_height hs w then heights_on_lines hs more w else ());
    (if w.y_ < next * w.n_ then strips_above q l u next top w else ()); cells_are_told_def (having k w - having later w) q l w; cells_are_told_def (having k w) q l w; cells_are_told_def (having later w) q l w end
  else scaled w.n_ top bottom
[@@decreases if bottom < top then top - bottom else 0Z]

(* No side is there below the lowest height or from the highest on. *)
let rec (lowest_is @ total) (v : t) (l : side list) (w : {w : height_spot | w.y_ < lowest v l * w.n_}) : {u : unit | w.y_ < v * w.n_ && (match l with [] -> true | e :: _ -> w.y_ < e.low * w.n_) && (match l with [] -> true | _ :: rest -> w.y_ < lowest v rest * w.n_)} =
  lowest_def v l; match l with [] -> () | e :: rest -> least_def e.low (lowest v rest); scaled w.n_ (lowest v l) e.low; scaled w.n_ (lowest v l) (lowest v rest); lowest_is v rest w
let rec (highest_is @ total) (v : t) (l : side list) (w : {w : height_spot | highest v l * w.n_ <= w.y_}) : {u : unit | v * w.n_ <= w.y_ && (match l with [] -> true | e :: _ -> e.high * w.n_ <= w.y_) && (match l with [] -> true | _ :: rest -> highest v rest * w.n_ <= w.y_)} =
  highest_def v l; match l with [] -> () | e :: rest -> most_def e.high (highest v rest); scaled w.n_ e.high (highest v l); scaled w.n_ (highest v rest) (highest v l); highest_is v rest w
let rec (none_below @ total) (q : t) (v : t) (l : side list) (w : {w : height_spot | w.y_ < lowest v l * w.n_}) : {u : unit | tally q l w = 0Z} =
  tally_def q l w; lowest_is v l w; match l with [] -> () | e :: rest -> counts_def e w; spans_def e w; none_below q v rest w
let rec (none_above @ total) (q : t) (v : t) (l : side list) (w : {w : height_spot | highest v l * w.n_ <= w.y_}) : {u : unit | tally q l w = 0Z} =
  tally_def q l w; highest_is v l w; match l with [] -> () | e :: rest -> counts_def e w; spans_def e w; none_above q v rest w
let rec (count_up @ total) (l : side list) : {u : unit | 0Z <= count l} = count_def l; match l with [] -> () | _ :: rest -> count_up rest
let (height_above_0 @ total) (l : side list) (bottom : t) (top : t) : {u : unit | top < bottom || 0Z < strip_height l bottom top} =
  strip_height_def l bottom top; count_up l; least_def (count l / 16Z) 1000Z
let[@def] lines_between (l : side list) (bottom : t) (top : t) : level_line list = side_lines l (strip_lines l (strip_height (passing bottom top l) bottom top) bottom top)
(* All cells between two heights. *)
let (between_told @ total) (q : t) (l : {l : side list | right_sides l}) (bottom : t) (top : t) (w : height_spot) :
    {u : unit | let k = strips l (strip_height (passing bottom top l) bottom top) bottom top in let n = having k w in all_agree q (tally q l w) k w && (n = 0Z || n = 1Z)
      && (n = 1Z || on_lines (lines_between l bottom top) w || all_east l w || tally q l w = 0Z || w.y_ < bottom * w.n_ || top * w.n_ <= w.y_)} =
  let u = strip_height (passing bottom top l) bottom top in let k = strips l u bottom top in let more = strip_lines l u bottom top in lines_between_def l bottom top; side_lines_have l more w; height_above_0 (passing bottom top l) bottom top; cells_are_told_def (having k w) q l w;
  if bottom <= top then begin strips_told q l u bottom top w; if on_a_side l w then sides_on_lines l more w else () end
  else begin strips_def l u bottom top; all_agree_def q (tally q l w) [] w; having_def [] w; scaled w.n_ top bottom end
