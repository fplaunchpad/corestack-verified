(* The two statements of section 4 say the same, and no second answer is right. *)
open Land_spec
open Handed
open Works_spec
open Works_plain
open Villages_plain
open In_places

(* {1 Texts}  The words that native/village_texts reads are those of the text. *)

let rec (signs_are @ total) (l : Bigint.t list) : {u : unit | In_texts.Cell_spec.length l = many l && In_texts.Plain.amount (signs_of l) = many l && signs_in l = many l && Bigint.( <= ) 0Z (many l)} =
  In_texts.Cell_spec.length_def l; many_def l; signs_of_def l; signs_in_def l; In_texts.Plain.amount_def (signs_of l); match l with [] -> () | _ :: r -> signs_are r
let rec (shifted @ total) (w : Bigint.t option) (l : Bigint.t option list) (i : {i : Bigint.t | Bigint.( <= ) 0Z i}) (a : Bigint.t list) :
    {u : unit | In_texts.Place_laws.nums_at (w :: l) (Bigint.add i 1Z) a === In_texts.Place_laws.nums_at l i a} =
  In_texts.Place_laws.nums_at_def (w :: l) (Bigint.add i 1Z) a; In_texts.Place_laws.nums_at_def l i a; In_texts.Plain.number_at_def (w :: l) (Bigint.add i 1Z); match a with [] -> () | _ :: r -> shifted w l (Bigint.add i 1Z) r
let rec (signs_stand @ total) (l : Bigint.t list) : {u : unit | In_texts.Place_laws.nums_at (signs_of l) 0Z l} =
  signs_of_def l; In_texts.Place_laws.nums_at_def (signs_of l) 0Z l; In_texts.Plain.number_at_def (signs_of l) 0Z; match l with [] -> () | c :: r -> signs_stand r; shifted (Some c) (signs_of r) 0Z r
let (text_stands @ total) (b : In_texts.Cell_spec.bag) : {u : unit | In_texts.Place_laws.bag_stands (text_words b) 0Z b} =
  let w = text_words b in text_words_def b; In_texts.Place_laws.bag_stands_def w 0Z b; In_texts.Plain.behind_bag_def w 0Z; In_texts.Plain.amount_def w; In_texts.Plain.odd_at_def w 0Z; In_texts.Plain.number_at_def w 0Z; In_texts.Plain.amount_def [];
  match b with In_texts.Cell_spec.Blank -> () | In_texts.Cell_spec.Full l -> signs_are l; signs_stand l; shifted (Some (many l)) (signs_of l) 0Z l
let (year_is @ total) (w : work) : {u : unit | match year_in w.stamp with None -> not (is_dated w) | Some y -> is_dated w && y = year_said w} =
  let l = text_words w.stamp in is_dated_def w; year_said_def w; year_in_def w.stamp; text_stands w.stamp; In_texts.Stamp_laws.stamp_is l 0Z w.stamp
let (kind_is @ total) (w : work) : {u : unit | kind_said w = In_texts.Words_spec.kind_of w.sort} =
  let l = text_words w.sort in kind_said_def w; In_texts.Words_spec.kind_of_def w.sort; text_stands w.sort; In_texts.Stamp_laws.kind_is l 0Z w.sort 1Z

(* {1 The regions of a work}  A region holds a position when one of its lines does. *)

let rec (land_holds @ total) (p : Form_spec.corner) (v : int) (l : Form_spec.line list) : {u : unit | Shapes_plain.is_in p (Shapes_plain.land_of v l) === holds p v l} =
  Shapes_plain.land_of_def v l; holds_def p v l; Shapes_plain.is_in_def p [];
  match l with [] -> () | h :: r -> land_holds p v r; Plain_regions.in_onto p (if Shapes_plain.has v h then Shapes_plain.parts_of h else []) (Shapes_plain.land_of v r)
let (inside_is @ total) (p : Form_spec.corner) (v : int) (l : Form_spec.line list) : {u : unit | Shape_spec.inside p (Region_spec.all_parts v l) === holds p v l} =
  land_holds p v l; Plain_regions.land_told v l; Plain_shapes.in_told p (Region_spec.all_parts v l)
let (weaker @ total) (low : int) (n : {n : int | low < n}) (h : {h : int list | Region_laws.grows n h}) : {u : unit | Region_laws.grows low h} = Region_laws.grows_def low h; Region_laws.grows_def n h
(* The numbers of the regions that hold it grow, and are those of the lines that do. *)
let rec (holding_is @ total) (p : Form_spec.corner) (l : Form_spec.line list) (low : int) (s : {s : int list | Region_laws.grows low s}) (v : int) :
    {u : unit | let h = holding p (Region_spec.regions_for s l) in Region_laws.grows low h && Region_laws.member v h === (Region_laws.member v s && holds p v l)} =
  let r = Region_spec.regions_for s l in Region_spec.regions_for_def s l; holding_def p r; Region_laws.grows_def low s; Region_laws.grows_def low []; Region_laws.member_def v s; Region_laws.member_def v [];
  match s with
  | [] -> ()
  | n :: more -> holding_is p l n more v; inside_is p n l; let h = holding p (Region_spec.regions_for more l) in Region_laws.grows_def low (n :: h); Region_laws.member_def v (n :: h); weaker low n h
let rec (held_has @ total) (p : Form_spec.corner) (v : int) (l : Form_spec.line list) : {u : unit | not (holds p v l) || Region_spec.has_number v l} =
  holds_def p v l; Region_spec.has_number_def v l; match l with [] -> () | h :: r -> held_has p v r; Plain_regions.has_told v h
let (all_holding @ total) (p : Form_spec.corner) (l : {l : Form_spec.line list | Villages_laws.fine l}) (v : int) :
    {u : unit | let h = holding p (Region_spec.regions l) in Region_laws.grows 0 h && Region_laws.member v h === holds p v l} =
  Villages_laws.fine_def l; Region_spec.regions_def l; let s = Region_spec.numbers_of l in Plain_regions.all_told 0 l (fun v -> Villages_laws.positive l v); Region_laws.numbers_told l v; held_has p v l; holding_is p l 0 s v

(* A line that holds it, and what follows from one. *)
let rec (lower_one @ total) (p : Form_spec.corner) (v : int) (l : {l : Form_spec.line list | lower_holds p v l}) : {n : int | n < v && holds p n l} =
  lower_holds_def p v l;
  match l with
  | [] -> 0
  | h :: r ->
    is_lower_def v h;
    if lower_holds p v r then (let n = lower_one p v r in holds_def p n l; n) else (match h.Form_spec.number with None -> 0 | Some n -> holds_def p n l; Shapes_plain.has_def n h; n)
let rec (lower_is @ total) (p : Form_spec.corner) (v : int) (n : {n : int | n < v}) (l : {l : Form_spec.line list | holds p n l}) : {u : unit | lower_holds p v l} =
  lower_holds_def p v l; holds_def p n l; match l with [] -> () | h :: r -> is_lower_def v h; Shapes_plain.has_def n h; if holds p n r then lower_is p v n r else ()
let rec (some_one @ total) (p : Form_spec.corner) (l : {l : Form_spec.line list | Villages_laws.from_1 l && some_holds p l}) : {n : int | holds p n l} =
  some_holds_def p l; Villages_laws.from_1_def l;
  match l with
  | [] -> 0
  | h :: r -> if some_holds p r then (let n = some_one p r in holds_def p n l; n) else (match h.Form_spec.number with None -> 0 | Some n -> holds_def p n l; Shapes_plain.has_def n h; n)
let rec (some_is @ total) (p : Form_spec.corner) (n : int) (l : {l : Form_spec.line list | holds p n l}) : {u : unit | some_holds p l} =
  some_holds_def p l; holds_def p n l; match l with [] -> () | _ :: r -> if holds p n r then some_is p n r else ()

let rec (times_is @ total) (n : int) (low : int) (h : {h : int list | Region_laws.grows low h}) : {u : unit | times n h = (if Region_laws.member n h then 1Z else 0Z)} =
  times_def n h; Region_laws.member_def n h; Region_laws.grows_def low h; match h with [] -> () | v :: r -> times_is n v r; if n = v then Region_laws.above v r n else ()
(* With [shared] 0 only the lowest number is left. *)
let (lowest_is @ total) (p : Form_spec.corner) (l : {l : Form_spec.line list | Villages_laws.fine l}) (v : int) :
    {u : unit | times v (lowest (holding p (Region_spec.regions l))) = (if holds p v l && not (lower_holds p v l) then 1Z else 0Z)} =
  let h = holding p (Region_spec.regions l) in all_holding p l v; lowest_def h; times_def v (lowest h); times_def v []; Region_laws.member_def v h; Region_laws.grows_def 0 h;
  match h with
  | [] -> ()
  | x :: more ->
    all_holding p l x; Region_laws.member_def x h;
    if v = x then (if lower_holds p v l then (let n = lower_one p v l in all_holding p l n; Region_laws.member_def n h; Region_laws.above x more n) else ())
    else if Region_laws.member v more then (if v < x then Region_laws.above x more v else lower_is p v x l) else ()
let (homes_are @ total) (shared : {s : Bigint.t | Bigint.( <= ) 0Z s && Bigint.( <= ) s 1Z}) (l : {l : Form_spec.line list | Villages_laws.fine l}) (w : work) (v : int) :
    {u : unit | let h = homes_of shared (Region_spec.regions l) w.where in times v h = (if is_for shared l v w then 1Z else 0Z) && is_nowhere l w === (match h with [] -> true | _ :: _ -> false)} =
  homes_of_def shared (Region_spec.regions l) w.where; is_for_def shared l v w; is_nowhere_def l w; times_def v [];
  match w.where with
  | None -> ()
  | Some c ->
    let p = corner_of c in let h = holding p (Region_spec.regions l) in all_holding p l v; times_is v 0 h; lowest_is p l v; lowest_def h; Villages_laws.fine_def l;
    (if some_holds p l then (let n = some_one p l in all_holding p l n; Region_laws.member_def n h) else ());
    (match h with [] -> () | x :: _ -> all_holding p l x; Region_laws.member_def x h; some_is p x l)

(* {1 The counts} *)

let (settled_is @ total) (q : jobs) (l : {l : Form_spec.line list | Villages_laws.fine l && Bigint.( <= ) 0Z q.shared && Bigint.( <= ) q.shared 1Z && Bigint.( <= ) 0Z q.unknown && Bigint.( <= ) q.unknown 2Z}) (w : work) (f : {f : Bigint.t | Bigint.( <= ) 0Z f && Bigint.( <= ) f 4Z}) :
    {u : unit | let s = settle q (Region_spec.regions l) w in (Bigint.equal s.fate_ f) === is_case q l f w} =
  settle_def q (Region_spec.regions l) w; let year = year_in w.stamp in let kind = In_texts.Words_spec.kind_of w.sort in let homes = homes_of q.shared (Region_spec.regions l) w.where in
  fate_def q.from q.upto q.unknown year kind (match homes with [] -> false | _ :: _ -> true); is_case_def q l f w; in_time_def q w; is_dropped_def q w; year_is w; kind_is w; homes_are q.shared l w 0
let (one_count @ total) (q : jobs) (l : {l : Form_spec.line list | Villages_laws.fine l && Bigint.( <= ) 0Z q.shared && Bigint.( <= ) q.shared 1Z && Bigint.( <= ) 0Z q.unknown && Bigint.( <= ) q.unknown 2Z}) (w : work) (v : int)
    (year : {y : Bigint.t | Bigint.( <= ) q.from y && Bigint.( <= ) y q.upto}) (c : {c : Bigint.t | Bigint.( <= ) 0Z c && Bigint.( <= ) c 7Z}) :
    {u : unit | let s = settle q (Region_spec.regions l) w in
      (if Bigint.equal s.fate_ 4Z && is_year s.year year && Bigint.equal s.column_ c then times v s.homes else 0Z)
      = (if is_dated w && Bigint.equal (year_said w) year && stands_in q.unknown (kind_said w) c && is_for q.shared l v w then 1Z else 0Z)} =
  let s = settle q (Region_spec.regions l) w in settle_def q (Region_spec.regions l) w; settled_is q l w 4Z; is_case_def q l 4Z w; in_time_def q w; is_dropped_def q w; year_is w; kind_is w; homes_are q.shared l w v;
  is_year_def s.year year; column_def q.unknown (In_texts.Words_spec.kind_of w.sort); stands_in_def q.unknown (kind_said w) c; is_for_def q.shared l v w; is_nowhere_def l w; times_def v []
let[@def] good (q : jobs) (l : Form_spec.line list) : bool = Villages_laws.fine l && Bigint.( <= ) 0Z q.shared && Bigint.( <= ) q.shared 1Z && Bigint.( <= ) 0Z q.unknown && Bigint.( <= ) q.unknown 2Z
let rec (counts_are @ total) (q : jobs) (l : {l : Form_spec.line list | good q l}) (v : int) (year : {y : Bigint.t | Bigint.( <= ) q.from y && Bigint.( <= ) y q.upto}) (c : {c : Bigint.t | Bigint.( <= ) 0Z c && Bigint.( <= ) c 7Z}) (m : work list) :
    {u : unit | works_of q l v year c m = count v year c (settle_all q (Region_spec.regions l) m)} =
  good_def q l; works_of_def q l v year c m; settle_all_def q (Region_spec.regions l) m; count_def v year c (settle_all q (Region_spec.regions l) m); match m with [] -> () | w :: r -> counts_are q l v year c r; one_count q l w v year c
let rec (cases_are @ total) (q : jobs) (l : {l : Form_spec.line list | good q l}) (f : {f : Bigint.t | Bigint.( <= ) 0Z f && Bigint.( <= ) f 4Z}) (m : work list) : {u : unit | how_many q l f m = with_fate f (settle_all q (Region_spec.regions l) m)} =
  good_def q l; how_many_def q l f m; settle_all_def q (Region_spec.regions l) m; with_fate_def f (settle_all q (Region_spec.regions l) m); match m with [] -> () | w :: r -> cases_are q l f r; settled_is q l w f
let rec (places_are @ total) (m : work list) : {u : unit | without_place m = unplaced m} = without_place_def m; unplaced_def m; match m with [] -> () | _ :: r -> places_are r

(* {1 The parts of an answer}  Each part is right only where it is what the definition gives, and that is right. *)

let[@def] all_of (q : jobs) (l : Form_spec.line list) : settled list = settle_all q (Region_spec.regions l) q.works
let rec (kinds_only @ total) (q : jobs) (l : {l : Form_spec.line list | good q l}) (v : int) (year : {y : Bigint.t | Bigint.( <= ) q.from y && Bigint.( <= ) y q.upto}) (c : {c : Bigint.t | Bigint.( <= ) 0Z c}) (sum : Bigint.t) (a : Bigint.t option list) :
    {u : unit | match kinds_told q l v year c sum a with Wrong -> true | Fine (s, b) -> a === kinds_out v year c (all_of q l) b && s = Bigint.add sum (kinds_sum v year c (all_of q l))} =
  kinds_told_def q l v year c sum a; all_of_def q l; let s = all_of q l in kinds_sum_def v year c s; (match kinds_told q l v year c sum a with Wrong -> () | Fine (_, b) -> kinds_out_def v year c s b);
  if Bigint.( <= ) 8Z c then () else match a with [] -> () | None :: _ -> () | Some n :: a -> counts_are q l v year c q.works; if Bigint.equal n (works_of q l v year c q.works) then kinds_only q l v year (Bigint.add c 1Z) (Bigint.add sum n) a else ()
[@@decreases if Bigint.( <= ) 8Z c then 0Z else Bigint.sub 8Z c]
let rec (kinds_right @ total) (q : jobs) (l : {l : Form_spec.line list | good q l}) (v : int) (year : {y : Bigint.t | Bigint.( <= ) q.from y && Bigint.( <= ) y q.upto}) (c : {c : Bigint.t | Bigint.( <= ) 0Z c}) (sum : Bigint.t) (b : Bigint.t option list) :
    {u : unit | kinds_told q l v year c sum (kinds_out v year c (all_of q l) b) === Fine (Bigint.add sum (kinds_sum v year c (all_of q l)), b)} =
  all_of_def q l; let s = all_of q l in kinds_out_def v year c s b; kinds_sum_def v year c s; kinds_told_def q l v year c sum (kinds_out v year c s b);
  if Bigint.( <= ) 8Z c then () else begin counts_are q l v year c q.works; kinds_right q l v year (Bigint.add c 1Z) (Bigint.add sum (count v year c s)) b end
[@@decreases if Bigint.( <= ) 8Z c then 0Z else Bigint.sub 8Z c]
let rec (years_only @ total) (q : jobs) (l : {l : Form_spec.line list | good q l}) (v : int) (year : {y : Bigint.t | Bigint.( <= ) q.from y}) (sum : Bigint.t) (a : Bigint.t option list) :
    {u : unit | match years_told q l v year sum a with Wrong -> true | Fine (s, b) -> a === years_out v year q.upto (all_of q l) b && s = Bigint.add sum (years_sum v year q.upto (all_of q l))} =
  years_told_def q l v year sum a; let s = all_of q l in years_sum_def v year q.upto s; (match years_told q l v year sum a with Wrong -> () | Fine (_, b) -> years_out_def v year q.upto s b);
  if Bigint.( < ) q.upto year then () else begin kinds_only q l v year 0Z sum a; match kinds_told q l v year 0Z sum a with Wrong -> () | Fine (sum, b) -> years_only q l v (Bigint.add year 1Z) sum b end
[@@decreases if Bigint.( < ) q.upto year then 0Z else Bigint.sub (Bigint.add q.upto 1Z) year]
let rec (years_right @ total) (q : jobs) (l : {l : Form_spec.line list | good q l}) (v : int) (year : {y : Bigint.t | Bigint.( <= ) q.from y}) (sum : Bigint.t) (b : Bigint.t option list) :
    {u : unit | years_told q l v year sum (years_out v year q.upto (all_of q l) b) === Fine (Bigint.add sum (years_sum v year q.upto (all_of q l)), b)} =
  let s = all_of q l in years_out_def v year q.upto s b; years_sum_def v year q.upto s; years_told_def q l v year sum (years_out v year q.upto s b);
  if Bigint.( < ) q.upto year then () else begin let more = years_out v (Bigint.add year 1Z) q.upto s b in kinds_right q l v year 0Z sum more; years_right q l v (Bigint.add year 1Z) (Bigint.add sum (kinds_sum v year 0Z s)) b end
[@@decreases if Bigint.( < ) q.upto year then 0Z else Bigint.sub (Bigint.add q.upto 1Z) year]

let[@def] ends_of (q : jobs) (s : settled list) : Bigint.t option list = [ Some (with_fate 0Z s); Some (with_fate 1Z s); Some (with_fate 2Z s); Some (with_fate 3Z s); Some (with_fate 4Z s); Some (unplaced q.works) ]
let (ends_are @ total) (q : jobs) (l : {l : Form_spec.line list | good q l}) (a : Bigint.t option list) : {u : unit | ends_told q l a === (a === ends_of q (all_of q l))} =
  ends_told_def q l a; all_of_def q l; ends_of_def q (all_of q l); cases_are q l 0Z q.works; cases_are q l 1Z q.works; cases_are q l 2Z q.works; cases_are q l 3Z q.works; cases_are q l 4Z q.works; places_are q.works;
  match a with
  | u :: o :: d :: n :: c :: p :: [] -> is_value_def u (how_many q l 0Z q.works); is_value_def o (how_many q l 1Z q.works); is_value_def d (how_many q l 2Z q.works); is_value_def n (how_many q l 3Z q.works); is_value_def c (how_many q l 4Z q.works); is_value_def p (without_place q.works)
  | _ -> ()
let rec (areas_are @ total) (q : jobs) (l : {l : Form_spec.line list | good q l}) (low : int) (k : Bigint.t) (s : {s : int list | Region_laws.grows low s}) (a : Bigint.t option list)
    (fact : ((w : {w : int | low < w}) -> {u : unit | Region_laws.member w s === Region_spec.has_number w l})) :
    {u : unit | areas_told q l low k a === (let r = Region_spec.regions_for s l in k === many r && a === areas_out q r (all_of q l) (ends_of q (all_of q l)))} =
  let r = Region_spec.regions_for s l in let all = all_of q l in let rest = ends_of q all in
  areas_told_def q l low k a; Region_spec.regions_for_def s l; many_def r; areas_out_def q r all rest; Region_laws.grows_def low s; Plain_regions.head_told low l s (fun w -> fact w);
  match s with
  | [] -> ends_are q l a
  | v :: more ->
    let later = Region_spec.regions_for more l in Land_laws.many_up later;
    let total = years_sum v q.from q.upto all in let next = areas_out q later all rest in let mine = Some total :: Some (Works_spec.low total q.enough) :: next in
    low_def total q.enough; years_right q l v q.from 0Z mine; areas_are q l v (Bigint.sub k 1Z) more next (fun w -> fact w; Plain_regions.rest_told v more w); is_value_def (Some total) total; is_value_def (Some (Works_spec.low total q.enough)) (if Bigint.( <= ) q.enough total then 0Z else 1Z);
    (match a with
     | [] -> ()
     | n :: b ->
       is_value_def n (Bigint.of_int v); years_only q l v q.from 0Z b;
       (match years_told q l v q.from 0Z b with
        | Fine (sum, t :: few :: c) -> is_value_def t sum; is_value_def few (if Bigint.( <= ) q.enough sum then 0Z else 1Z); areas_are q l v (Bigint.sub k 1Z) more c (fun w -> fact w; Plain_regions.rest_told v more w)
        | _ -> ()))
let (works_are @ total) (q : {q : jobs | good q (lines_of q.areas)}) (a : Bigint.t option list) : {u : unit | works_told q a === (a === works_answer q)} =
  let l = lines_of q.areas in works_told_def q a; works_answer_def q; all_of_def q l; ends_of_def q (all_of q l); good_def q l; Villages_laws.fine_def l;
  let s = Region_spec.numbers_of l in Region_spec.regions_def l; Plain_regions.all_told 0 l (fun v -> Villages_laws.positive l v);
  match a with Some k :: b -> areas_are q l 0 k s b (fun w -> Region_laws.numbers_told l w) | _ -> ()

(* {1 Refusals} *)

let rec (works_counted @ total) (m : work list) : {u : unit | how_many_works m = many m} = how_many_works_def m; many_def m; match m with [] -> () | _ :: r -> works_counted r
let (long_is @ total) (b : In_texts.Cell_spec.bag) : {u : unit | is_long b === not (is_short b)} = is_long_def b; is_short_def b; match b with In_texts.Cell_spec.Blank -> () | In_texts.Cell_spec.Full l -> signs_are l
let rec (all_long @ total) (m : work list) : {u : unit | some_long m === not (all_short m)} = some_long_def m; all_short_def m; match m with [] -> () | w :: r -> all_long r; long_is w.stamp; long_is w.sort
let rec (outside_is @ total) (m : work list) : {u : unit | work_outside m === not (works_in m)} = work_outside_def m; works_in_def m; match m with [] -> () | w :: r -> outside_is r; (match w.where with None -> () | Some c -> Land_laws.far_is c)
let (refusal_is @ total) (q : jobs) :
    {u : unit | works_refusal q === (if bad_words q then 11Z else if too_much q then 12Z else if out_of_range q then 13Z else 0Z) && (not (Bigint.equal (works_refusal q) 0Z) || good q (lines_of q.areas))} =
  works_refusal_def q; bad_words_def q; too_much_def q; out_of_range_def q; in__def 1_900Z q.from 2_200Z; in__def 1_900Z q.upto 2_200Z; in__def 0Z q.unknown 2Z; in__def 0Z q.shared 1Z; in__def 0Z q.enough 1_000_000Z;
  Plain.outside_def 1_900Z q.from q.upto; Plain.outside_def q.from q.upto 2_200Z; Plain.outside_def 0Z q.unknown 2Z; Plain.outside_def 0Z q.shared 1Z; Plain.outside_def 0Z q.enough 1_000_000Z;
  Villages_laws.sheds_counted q.areas; works_counted q.works; Villages_laws.sheds_are q.areas; all_long q.works; outside_is q.works; good_def q (lines_of q.areas); Villages_laws.fine_def (lines_of q.areas)
