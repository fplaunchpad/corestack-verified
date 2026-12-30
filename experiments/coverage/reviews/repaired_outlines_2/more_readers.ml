(* What an answer is as a whole, and what some words of the laws of readers.ml stand for, with the numbers written out. *)
open Bigint

(* {1 The answer as a whole} *)

(* A line that is no question gets the number 2 and nothing else. *)
let (no_question_gets_2 @ total) (l : Word_spec.word list) : {u : unit | match Reading.question_in l with Asked_form.Nothing -> Question_spec.reply l === [ Some 2Z ] | Asked_form.Question _ -> true} =
  Question_spec.reply_def l; Cell_spec.refuse_def 2Z
(* A question that is refused gets its number and nothing else: an answer begins with 0, or it is one number. *)
let (refused_by_its_number_alone @ total) (q : Asked_form.question) :
    {u : unit | let a = Question_spec.reply (Asked_form.asked q) in Plain.out a 0Z === Some 0Z || a === [ Some 11Z ] || a === [ Some 12Z ] || a === [ Some 13Z ]} =
  Reading.question_back q; Question_spec.reply_def (Asked_form.asked q); Question_spec.answered_def q; let why = Question_spec.refusal q in Question_spec.refusal_def q; Cell_spec.refuse_def why;
  let a = Question_spec.reply (Asked_form.asked q) in Plain.out_def a 0Z
(* The outlines of the question are numbered in their order from 1 on. *)
let (numbered_from_1 @ total) (o : Land_spec.outline option) (l : Land_spec.outline option list) (i : {i : t | 1Z <= i}) :
    {u : unit | Answer_plain.outline_at (o :: l) 1Z === Some o && Answer_plain.outline_at (o :: l) (i + 1Z) === Answer_plain.outline_at l i} =
  Answer_plain.outline_at_def (o :: l) 1Z; Answer_plain.outline_at_def (o :: l) (i + 1Z)
let rec (next_place @ total) (fill : t) (p : t) (l : Land_spec.outline option list) (i : {i : t | 1Z <= i}) :
    {u : unit | match Answer_plain.outline_at l i with None -> true | Some o -> Answer_plain.place_from fill p l (i + 1Z) = Answer_plain.place_from fill p l i + 2Z + 8Z * Edge_spec.length (Rule_plain.edges_of fill o)} =
  Answer_plain.outline_at_def l i; Answer_plain.place_from_def fill p l i; Answer_plain.place_from_def fill p l (i + 1Z);
  match l with [] -> () | o :: r -> Rule_plain.how_wide_def fill o; if i = 1Z then Answer_plain.place_from_def fill (p + Rule_plain.how_wide fill o) r 1Z else next_place fill (p + Rule_plain.how_wide fill o) r (i - 1Z)
(* The first one stands behind the 0, and each other one behind the one before it, which has 2 values and 8 for each edge. *)
let (one_behind_the_other @ total) (q : Asked_form.question) (i : {i : t | 1Z <= i}) :
    {u : unit | Answer_plain.place_of q 1Z = 1Z && (match Answer_plain.outline_at q.Asked_form.lands i with None -> true | Some o -> Answer_plain.place_of q (i + 1Z) = Answer_plain.place_of q i + 2Z + 8Z * Edge_spec.length (Rule_plain.edges_of q.Asked_form.fill o))} =
  Answer_plain.place_of_def q 1Z; Answer_plain.place_of_def q i; Answer_plain.place_of_def q (i + 1Z); Answer_plain.place_from_def q.Asked_form.fill 1Z q.Asked_form.lands 1Z; next_place q.Asked_form.fill 1Z q.Asked_form.lands i
let rec (many_up @ total) (l : Land_spec.outline option list) : {u : unit | 0Z <= Land_spec.many l} = Land_spec.many_def l; match l with [] -> () | _ :: r -> many_up r
let rec (end_of @ total) (fill : t) (a : t option list) (p : t) (l : {l : Land_spec.outline option list | Rule_plain.outlines_told fill a p l}) : {u : unit | Plain.size a = Answer_plain.place_from fill p l (Land_spec.many l + 1Z)} =
  Rule_plain.outlines_told_def fill a p l; Land_spec.many_def l; Answer_plain.place_from_def fill p l (Land_spec.many l + 1Z); match l with [] -> () | o :: r -> many_up r; end_of fill a (p + Rule_plain.how_wide fill o) r
(* Nothing stands behind the last outline. *)
let (nothing_behind_the_last @ total) (q : Asked_form.question) :
    {u : unit | let a = Question_spec.reply (Asked_form.asked q) in not (Plain.out a 0Z === Some 0Z) || Plain.size a = Answer_plain.place_of q (Land_spec.many q.Asked_form.lands + 1Z)} =
  Answer_laws.reply_is q; let a = Question_spec.reply (Asked_form.asked q) in Rule_plain.right_for_def q a; Answer_plain.place_of_def q (Land_spec.many q.Asked_form.lands + 1Z);
  if Rule_plain.why_refused q = 0Z then end_of q.Asked_form.fill a 1Z q.Asked_form.lands else ()
(* The number of values, and that of edges, count each once. *)
let (size_counts @ total) (v : t option) (a : t option list) : {u : unit | Plain.size (v :: a) = Plain.size a + 1Z && Plain.size [] = 0Z} = Plain.size_def (v :: a); Plain.size_def []
let (length_counts @ total) (e : Edge_spec.arrow) (l : Edge_spec.arrow list) : {u : unit | Edge_spec.length (e :: l) = Edge_spec.length l + 1Z && Edge_spec.length [] = 0Z} = Edge_spec.length_def (e :: l); Edge_spec.length_def []

(* {1 The words of a line} *)

(* The section, the way and the number of the outlines, and then the outlines in their order: here one with a part of one ring of two corners, and one that is not there. *)
let (a_line @ total) (fill : t) (x : t) (y : t) (z : t) (w : t) :
    {u : unit | let c = { Area_spec.x = x; y } in let d = { Area_spec.x = z; y = w } in
      Asked_form.asked { Asked_form.fill; lands = [ Some [ [ [ c; d ] ] ]; None ] } ===
        [ Word_spec.Word (Some 6Z); Word_spec.Word (Some fill); Word_spec.Word (Some 2Z); Word_spec.Word (Some 1Z); Word_spec.Word (Some 1Z); Word_spec.Word (Some 2Z); Word_spec.Word (Some x); Word_spec.Word (Some y); Word_spec.Word (Some z); Word_spec.Word (Some w); Word_spec.Word None ]} =
  let c = { Area_spec.x = x; y } in let d = { Area_spec.x = z; y = w } in let r1 : Land_spec.ring = [ d ] in let r : Land_spec.ring = c :: r1 in let r0 : Land_spec.ring = [] in let p : Land_spec.part = [ r ] in let p0 : Land_spec.part = [] in let o : Land_spec.outline = [ p ] in let o0 : Land_spec.outline = [] in
  let l0 : Land_spec.outline option list = [] in let l1 = None :: l0 in let l = Some o :: l1 in let q = { Asked_form.fill; lands = l } in Asked_form.asked_def q;
  Land_spec.many_def l; Land_spec.many_def l1; Land_spec.many_def l0; Land_spec.many_def r; Land_spec.many_def r1; Land_spec.many_def r0; Land_spec.many_def p; Land_spec.many_def p0; Land_spec.many_def o; Land_spec.many_def o0;
  let e0 : Word_spec.word list = [] in let e = Word_spec.Word None :: e0 in Asked_form.put_lands_def l e0; Asked_form.put_lands_def l1 e0; Asked_form.put_lands_def l0 e0; Land_spec.put_land_def (Some o) e; Land_spec.put_land_def None e0;
  Land_spec.put_outline_def o e; Land_spec.put_parts_def o e; Land_spec.put_parts_def o0 e; Land_spec.put_rings_def p e; Land_spec.put_rings_def p0 e; Land_spec.put_corners_def r e; Land_spec.put_corners_def r1 e; Land_spec.put_corners_def r0 e

(* {1 The shape}  Its x is the longitude and its y the latitude of the question, and the first ring of a part stays the first. *)

let (corner_by_corner @ total) (c : Area_spec.corner) (r : Land_spec.ring) :
    {u : unit | Question_spec.ring_of (c :: r) === { In_shapes__Shape_spec.x = c.Area_spec.x; y = c.Area_spec.y } :: Question_spec.ring_of r && Question_spec.ring_of [] === []} =
  Question_spec.ring_of_def (c :: r); Question_spec.ring_of_def []; Question_spec.corner_of_def c
let (ring_by_ring @ total) (r : Land_spec.ring) (p : Land_spec.part) :
    {u : unit | Question_spec.part_of (r :: p) === Question_spec.ring_of r :: Question_spec.part_of p && Question_spec.part_of [] === []} = Question_spec.part_of_def (r :: p); Question_spec.part_of_def []
let (part_by_part @ total) (p : Land_spec.part) (o : Land_spec.outline) : {u : unit | Question_spec.shape_of (p :: o) === Question_spec.part_of p :: Question_spec.shape_of o && Question_spec.shape_of [] === []} =
  Question_spec.shape_of_def (p :: o); Question_spec.shape_of_def []

(* {1 The limits}  What [refused_when] of readers.ml calls a wrong way, too large and off. *)

let (which_ways @ total) (q : Asked_form.question) : {u : unit | Refused_laws.bad_way q === not (q.Asked_form.fill = 0Z || q.Asked_form.fill = 1Z || q.Asked_form.fill = 2Z)} = Refused_laws.bad_way_def q
let (how_large @ total) (q : Asked_form.question) :
    {u : unit | let k = Refused_laws.tally_of q in Refused_laws.too_large q === (1_000_000Z < Land_spec.many q.Asked_form.lands || 100_000_000Z < k.Refused_laws.parts + k.Refused_laws.rings + k.Refused_laws.corners)} =
  Refused_laws.too_large_def q; Refused_laws.tally_of_def q; Refused_laws.all_is q.Asked_form.lands { Refused_laws.outlines = 0Z; parts = 0Z; rings = 0Z; corners = 0Z }
let (how_far @ total) (c : Area_spec.corner) :
    {u : unit | not (Refused_laws.is_off None) && Refused_laws.is_off (Some c) === not (-180_000_000_000_000_000Z <= c.Area_spec.x && c.Area_spec.x <= 180_000_000_000_000_000Z && -60_000_000_000_000_000Z <= c.Area_spec.y && c.Area_spec.y <= 60_000_000_000_000_000Z)} =
  Refused_laws.is_off_def None; Refused_laws.is_off_def (Some c)

(* {1 Holes} *)

(* With odd a ring more turns the answer for the points that it has alone. With round a hole takes away all points that it goes round. With side it takes away its own sum, and the sum of one ring is its turns by its direction. *)
let (hole_with_odd @ total) (r : In_shapes__Shape_spec.ring) (p : In_shapes__Shape_spec.part) (x : t) (y : t) :
    {u : unit | let odd = In_shapes__Shape_spec.Odd in In_shapes__Shape_spec.is_filled odd [ r :: p ] x y === not (In_shapes__Shape_spec.is_filled odd [ [ r ] ] x y === In_shapes__Shape_spec.is_filled odd [ p ] x y)} =
  let odd = In_shapes__Shape_spec.Odd in let m = r :: p in let k : In_shapes__Shape_spec.part = [ r ] in let n : In_shapes__Shape_spec.part = [] in let none : In_shapes__Shape_spec.outline = [] in let a : In_shapes__Shape_spec.outline = [ m ] in let b : In_shapes__Shape_spec.outline = [ k ] in let c : In_shapes__Shape_spec.outline = [ p ] in
  In_shapes__Shape_spec.is_filled_def odd a x y; In_shapes__Shape_spec.is_filled_def odd b x y; In_shapes__Shape_spec.is_filled_def odd c x y; In_shapes__Shape_spec.in_outline_def a x y; In_shapes__Shape_spec.in_outline_def b x y; In_shapes__Shape_spec.in_outline_def c x y; In_shapes__Shape_spec.in_outline_def none x y;
  In_shapes__Shape_spec.in_part_def m x y; In_shapes__Shape_spec.in_part_def k x y; In_shapes__Shape_spec.in_part_def n x y
let (hole_with_round @ total) (r : In_shapes__Shape_spec.ring) (h : In_shapes__Shape_spec.ring) (p : In_shapes__Shape_spec.part) (x : t) (y : t) :
    {u : unit | let round = In_shapes__Shape_spec.Round in In_shapes__Shape_spec.is_filled round [ r :: h :: p ] x y === (In_shapes__Shape_spec.is_filled round [ r :: p ] x y && not (In_shapes__Shape_spec.is_filled round [ [ h ] ] x y))} =
  let round = In_shapes__Shape_spec.Round in let s = h :: p in let m = r :: s in let k = r :: p in let n : In_shapes__Shape_spec.part = [] in let g : In_shapes__Shape_spec.part = [ h ] in let none : In_shapes__Shape_spec.outline = [] in
  let a : In_shapes__Shape_spec.outline = [ m ] in let b : In_shapes__Shape_spec.outline = [ k ] in let c : In_shapes__Shape_spec.outline = [ g ] in
  In_shapes__Shape_spec.is_filled_def round a x y; In_shapes__Shape_spec.is_filled_def round b x y; In_shapes__Shape_spec.is_filled_def round c x y; In_shapes__Shape_spec.in_round_def a x y; In_shapes__Shape_spec.in_round_def b x y; In_shapes__Shape_spec.in_round_def c x y; In_shapes__Shape_spec.in_round_def none x y;
  In_shapes__Shape_spec.still_def s x y; In_shapes__Shape_spec.still_def n x y
let (hole_with_side @ total) (r : In_shapes__Shape_spec.ring) (h : In_shapes__Shape_spec.ring) (p : In_shapes__Shape_spec.part) (x : t) (y : t) :
    {u : unit | In_shapes__Shape_spec.side_sum [ r :: h :: p ] x y = In_shapes__Shape_spec.side_sum [ r :: p ] x y - In_shapes__Shape_spec.side_sum [ [ h ] ] x y
      && In_shapes__Shape_spec.side_sum [ [ r ] ] x y = (if 0Z < In_shapes__Shape_spec.circling (In_shapes__Shape_spec.ring_edges r) then In_shapes__Shape_spec.turns (In_shapes__Shape_spec.ring_edges r) x y else 0Z - In_shapes__Shape_spec.turns (In_shapes__Shape_spec.ring_edges r) x y)
      && In_shapes__Shape_spec.is_filled In_shapes__Shape_spec.Side [ [ r ] ] x y === (1Z <= In_shapes__Shape_spec.side_sum [ [ r ] ] x y)} =
  let s = h :: p in let m = r :: s in let k = r :: p in let n : In_shapes__Shape_spec.part = [] in let g : In_shapes__Shape_spec.part = [ h ] in let i : In_shapes__Shape_spec.part = [ r ] in let none : In_shapes__Shape_spec.outline = [] in
  let a : In_shapes__Shape_spec.outline = [ m ] in let b : In_shapes__Shape_spec.outline = [ k ] in let c : In_shapes__Shape_spec.outline = [ g ] in let d : In_shapes__Shape_spec.outline = [ i ] in
  In_shapes__Shape_spec.is_filled_def In_shapes__Shape_spec.Side d x y; In_shapes__Shape_spec.side_sum_def a x y; In_shapes__Shape_spec.side_sum_def b x y; In_shapes__Shape_spec.side_sum_def c x y; In_shapes__Shape_spec.side_sum_def d x y; In_shapes__Shape_spec.side_sum_def none x y;
  In_shapes__Shape_spec.holes_sum_def s x y; In_shapes__Shape_spec.holes_sum_def n x y; In_shapes__Shape_spec.direction_def r; In_shapes__Shape_spec.direction_def h
