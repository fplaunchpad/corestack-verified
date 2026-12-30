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

(* {1 An edge, the edges of an outline, all outlines} *)

let (fraction_told @ total) (a : values) (i : {i : t | 0Z <= i && i <= size a}) (f : Area_spec.fraction) (r : values) :
    {u : unit | (rest_from a i === Some f.Area_spec.n :: Some f.Area_spec.d :: r) === (fraction_at a i f && rest_from a (i + 2Z) === r) && (not (fraction_at a i f) || i + 2Z <= size a)} =
  fraction_at_def a i f; value_told a i f.Area_spec.n (Some f.Area_spec.d :: r); if gives a i f.Area_spec.n then value_told a (i + 1Z) f.Area_spec.d r else ()
let (corner_told @ total) (a : values) (i : {i : t | 0Z <= i && i <= size a}) (p : point) (r : values) :
    {u : unit | let is = fraction_at a i p.px && fraction_at a (i + 2Z) p.py in (rest_from a i === Question_spec.corner_out p r) === (is && rest_from a (i + 4Z) === r) && (not is || i + 4Z <= size a)} =
  Question_spec.corner_out_def p r; fraction_told a i p.px (Some p.py.Area_spec.n :: Some p.py.Area_spec.d :: r); if fraction_at a i p.px then fraction_told a (i + 2Z) p.py r else ()
let (one_edge_told @ total) (a : values) (i : {i : t | 0Z <= i && i <= size a}) (e : arrow) (r : values) :
    {u : unit | (rest_from a i === Question_spec.corner_out e.from_ (Question_spec.corner_out e.to_ r)) === (edge_told a i e && rest_from a (i + 8Z) === r) && (not (edge_told a i e) || i + 8Z <= size a)} =
  edge_told_def a i e; corner_told a i e.from_ (Question_spec.corner_out e.to_ r); if fraction_at a i e.from_.px && fraction_at a (i + 2Z) e.from_.py then corner_told a (i + 4Z) e.to_ r else ()
let rec (all_edges_told @ total) (a : values) (i : {i : t | 0Z <= i && i <= size a}) (l : arrow list) (r : values) :
    {u : unit | (rest_from a i === Question_spec.edges_out l r) === (edges_from a i l && rest_from a (i + 8Z * length l) === r) && (not (edges_from a i l) || i + 8Z * length l <= size a)} =
  Question_spec.edges_out_def l r; edges_from_def a i l; length_def l;
  match l with [] -> () | e :: later -> one_edge_told a i e (Question_spec.edges_out later r); if edge_told a i e then all_edges_told a (i + 8Z) later r else ()
let (an_outline_told @ total) (fill : t) (a : values) (i : {i : t | 0Z <= i && i <= size a}) (o : outline option) (r : values) :
    {u : unit | (rest_from a i === Question_spec.outline_out (Question_spec.fill_of fill) o r) === (outline_told fill a i o && rest_from a (i + how_wide fill o) === r) && (not (outline_told fill a i o) || i + how_wide fill o <= size a)} =
  let l = edges_of fill o in edges_of_def fill o; Question_spec.outline_out_def (Question_spec.fill_of fill) o r; outline_told_def fill a i o; how_wide_def fill o; reason_is_def a i o (length l);
  length_def l; length_up l; Question_spec.edges_out_def l r; (match l with [] -> () | _ :: m -> length_up m);
  let why = match o with None -> 1Z | Some _ -> if length l = 0Z then 2Z else 0Z in let m = Question_spec.edges_out l r in
  value_told a i why (Some (length l) :: m); if gives a i why then begin value_told a (i + 1Z) (length l) m; if gives a (i + 1Z) (length l) then all_edges_told a (i + 2Z) l r else () end else ()
let rec (outlines_are @ total) (fill : t) (a : values) (i : {i : t | 0Z <= i && i <= size a}) (l : outline option list) :
    {u : unit | (rest_from a i === Question_spec.outlines_out (Question_spec.fill_of fill) l) === outlines_told fill a i l} =
  let f = Question_spec.fill_of fill in Question_spec.outlines_out_def f l; outlines_told_def fill a i l;
  match l with
  | [] -> place_told a i
  | o :: r -> an_outline_told fill a i o (Question_spec.outlines_out f r); how_wide_def fill o; length_up (edges_of fill o); if outline_told fill a i o then outlines_are fill a (i + how_wide fill o) r else ()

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
