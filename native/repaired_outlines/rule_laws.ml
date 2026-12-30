(* The answer of question_spec.ml is right for every line, and no other list of values is. The names are those that native/watershed_texts asks for. *)
open Bigint
open Word_spec
open Land_spec
open Asked_form
open Edge_spec
open Plain
open Rule_plain

type values = t option list
let rec (size_up @ total) (a : values) : {u : unit | 0Z <= size a} = size_def a; match a with [] -> () | _ :: r -> size_up r
let (alone_is @ total) (a : values) (why : t) : {u : unit | alone a why === (a === Cell_spec.refuse why)} =
  Cell_spec.refuse_def why; alone_def a why; size_def a; size_def []; gives_def a 0Z why; out_def a 0Z; match a with [] -> () | _ :: r -> size_up r; size_def r; (match r with [] -> () | _ :: s -> size_up s)

(* {1 Places}  The values from place [i] on, where [i] is at most the number of values. *)

let[@def] rec rest_from (a : values) (i : t) : values = if i <= 0Z then a else match a with [] -> [] | _ :: r -> rest_from r (i - 1Z)
let rec (place_told @ total) (a : values) (i : {i : t | 0Z <= i && i <= size a}) :
    {u : unit | match rest_from a i with [] -> size a = i && out a i === None | v :: r -> i + 1Z <= size a && out a i === v && rest_from a (i + 1Z) === r} =
  rest_from_def a i; rest_from_def a (i + 1Z); size_def a; out_def a i; match a with [] -> () | _ :: r -> size_up r; if i = 0Z then rest_from_def r 0Z else place_told r (i - 1Z)
let (value_told @ total) (a : values) (i : {i : t | 0Z <= i && i <= size a}) (v : t) (r : values) :
    {u : unit | (rest_from a i === Some v :: r) === (gives a i v && rest_from a (i + 1Z) === r) && (not (gives a i v) || i + 1Z <= size a)} = place_told a i; gives_def a i v

(* {1 A corner, a ring, a part, an outline, all outlines} *)

let (fraction_told @ total) (a : values) (i : {i : t | 0Z <= i && i <= size a}) (f : Area_spec.fraction) (r : values) :
    {u : unit | (rest_from a i === Some f.Area_spec.n :: Some f.Area_spec.d :: r) === (fraction_at a i f && rest_from a (i + 2Z) === r) && (not (fraction_at a i f) || i + 2Z <= size a)} =
  fraction_at_def a i f; value_told a i f.Area_spec.n (Some f.Area_spec.d :: r); if gives a i f.Area_spec.n then value_told a (i + 1Z) f.Area_spec.d r else ()
let (one_corner_told @ total) (a : values) (i : {i : t | 0Z <= i && i <= size a}) (p : point) (r : values) :
    {u : unit | let is = fraction_at a i p.px && fraction_at a (i + 2Z) p.py in (rest_from a i === Question_spec.corner_out p r) === (is && rest_from a (i + 4Z) === r) && (not is || i + 4Z <= size a)} =
  Question_spec.corner_out_def p r; fraction_told a i p.px (Some p.py.Area_spec.n :: Some p.py.Area_spec.d :: r); if fraction_at a i p.px then fraction_told a (i + 2Z) p.py r else ()
let rec (corners_up @ total) (r : Part_plain.ring_) : {u : unit | 0Z <= Part_plain.corners_in r} = Part_plain.corners_in_def r; match r with [] -> () | _ :: s -> corners_up s
let rec (all_corners_told @ total) (a : values) (i : {i : t | 0Z <= i && i <= size a}) (k : Part_plain.ring_) (r : values) :
    {u : unit | let m = 4Z * Part_plain.corners_in k in (rest_from a i === Question_spec.corners_out k r) === (corners_from a i k && rest_from a (i + m) === r) && (not (corners_from a i k) || i + m <= size a)} =
  Question_spec.corners_out_def k r; corners_from_def a i k; Part_plain.corners_in_def k;
  match k with [] -> () | p :: later -> Rule_plain.corner_told_def a i p; one_corner_told a i p (Question_spec.corners_out later r); if Rule_plain.corner_told a i p then all_corners_told a (i + 4Z) later r else ()
let (one_ring_told @ total) (a : values) (i : {i : t | 0Z <= i && i <= size a}) (k : Part_plain.ring_) (r : values) :
    {u : unit | 1Z <= ring_wide k && (rest_from a i === Some (Part_plain.corners_in k) :: Question_spec.corners_out k r) === (ring_told a i k && rest_from a (i + ring_wide k) === r) && (not (ring_told a i k) || i + ring_wide k <= size a)} =
  let n = Part_plain.corners_in k in corners_up k; ring_told_def a i k; ring_wide_def k; value_told a i n (Question_spec.corners_out k r); if gives a i n then all_corners_told a (i + 1Z) k r else ()
let rec (rings_wide_up @ total) (p : Part_plain.part_) : {u : unit | 0Z <= rings_wide p} = rings_wide_def p; match p with [] -> () | r :: s -> corners_up r; ring_wide_def r; rings_wide_up s
let rec (parts_wide_up @ total) (l : Part_plain.part_ list) : {u : unit | 0Z <= parts_wide l} = parts_wide_def l; match l with [] -> () | p :: s -> rings_wide_up p; parts_wide_up s
let rec (all_rings_told @ total) (a : values) (i : {i : t | 0Z <= i && i <= size a}) (k : Part_plain.part_) (r : values) :
    {u : unit | 0Z <= rings_wide k && (rest_from a i === Question_spec.rings_out k r) === (rings_from a i k && rest_from a (i + rings_wide k) === r) && (not (rings_from a i k) || i + rings_wide k <= size a)} =
  Question_spec.rings_out_def k r; rings_from_def a i k; rings_wide_def k;
  match k with [] -> () | p :: later -> one_ring_told a i p (Question_spec.rings_out later r); rings_wide_up later; if ring_told a i p then all_rings_told a (i + ring_wide p) later r else ()
let rec (all_parts_told @ total) (a : values) (i : {i : t | 0Z <= i && i <= size a}) (k : Part_plain.part_ list) (r : values) :
    {u : unit | 0Z <= parts_wide k && (rest_from a i === Question_spec.parts_out k r) === (parts_from a i k && rest_from a (i + parts_wide k) === r) && (not (parts_from a i k) || i + parts_wide k <= size a)} =
  Question_spec.parts_out_def k r; parts_from_def a i k; parts_wide_def k;
  match k with [] -> () | p :: later ->
    part_told_def a i p; rings_wide_up p; parts_wide_up later; let n = Part_plain.rings_in p in let more = Question_spec.parts_out later r in value_told a i n (Question_spec.rings_out p more);
    if gives a i n then begin all_rings_told a (i + 1Z) p more; if rings_from a (i + 1Z) p then all_parts_told a (i + 1Z + rings_wide p) later r else () end else ()
let (an_outline_told @ total) (fill : t) (a : values) (i : {i : t | 0Z <= i && i <= size a}) (o : outline option) (r : values) :
    {u : unit | 2Z <= how_wide fill o && (rest_from a i === Question_spec.outline_out (Question_spec.fill_of fill) o r) === (outline_told fill a i o && rest_from a (i + how_wide fill o) === r) && (not (outline_told fill a i o) || i + how_wide fill o <= size a)} =
  let l = given_of fill o in given_of_def fill o; Question_spec.outline_out_def (Question_spec.fill_of fill) o r; outline_told_def fill a i o; how_wide_def fill o; reason_of_def fill o;
  (match o with None -> () | Some s -> parts_of_def fill s; Question_spec.found_out_def (parts_of fill s) r); parts_told_def a (i + 1Z) l; Part_plain.parts_in_def l; Question_spec.parts_out_def l r; parts_wide_up l;
  let why = reason_of fill o in let m = Question_spec.parts_out l r in let n = Part_plain.parts_in l in
  value_told a i why (Some n :: m); if gives a i why then begin value_told a (i + 1Z) n m; if gives a (i + 1Z) n then all_parts_told a (i + 2Z) l r else () end else ()
let rec (outlines_are @ total) (fill : t) (a : values) (i : {i : t | 0Z <= i && i <= size a}) (l : outline option list) :
    {u : unit | (rest_from a i === Question_spec.outlines_out (Question_spec.fill_of fill) l) === outlines_told fill a i l} =
  let f = Question_spec.fill_of fill in Question_spec.outlines_out_def f l; outlines_told_def fill a i l;
  match l with
  | [] -> place_told a i
  | o :: r -> an_outline_told fill a i o (Question_spec.outlines_out f r); if outline_told fill a i o then outlines_are fill a (i + how_wide fill o) r else ()

(* {1 Refusals and lines} *)

let rec (sizes_are @ total) (l : outline option list) : {u : unit | things_in l = Question_spec.lands_size l && some_outside l === not (Question_spec.lands_in l)} =
  things_in_def l; some_outside_def l; Question_spec.lands_size_def l; Question_spec.lands_in_def l; match l with [] -> () | _ :: r -> sizes_are r
let (question_right @ total) (q : question) (a : values) : {u : unit | right_for q a === (a === Question_spec.answered q)} =
  right_for_def q a; Question_spec.answered_def q; Question_spec.refusal_def q; why_refused_def q; sizes_are q.lands; in__def 0Z q.fill 2Z; let why = why_refused q in alone_is a why;
  if why <> 0Z then () else begin size_up a; rest_from_def a 0Z; value_told a 0Z 0Z (Question_spec.outlines_out (Question_spec.fill_of q.fill) q.lands); if gives a 0Z 0Z then outlines_are q.fill a 1Z q.lands else () end
let (line_right @ total) (l : word list) (a : values) : {u : unit | right l a === (a === Question_spec.reply l)} =
  right_def l a; Question_spec.reply_def l; match Reading.question_in l with Nothing -> alone_is a 2Z | Question q -> question_right q a

let (reply_is_right @ total) (l : word list) : {u : unit | right l (Question_spec.reply l)} = line_right l (Question_spec.reply l)
let (one_answer @ total) (l : word list) (a : {a : t option list | right l a}) (b : {b : t option list | right l b}) : {u : unit | a === b} = line_right l a; line_right l b
(* A right answer has a value at least. *)
let (never_empty @ total) (l : word list) (a : {a : t option list | right l a}) : {u : unit | match a with [] -> false | _ :: _ -> true} =
  line_right l a; Question_spec.reply_def l; Cell_spec.refuse_def 2Z; match Reading.question_in l with Nothing -> () | Question q -> Question_spec.answered_def q; Cell_spec.refuse_def (Question_spec.refusal q)
