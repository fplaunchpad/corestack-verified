(* The answer to a question is right by plain.ml, and plain.ml allows one answer only. *)
open Bigint
open Question_spec
module P = Plain

(* {1 Reasons} *)

let (refused_or_not @ total) (q : question) :
    {u : unit | match q with
      | Too_many _ -> true
      | _ -> let why = refusal q in if why = 0Z then P.is_accepted q else P.is_refused q why} =
  let why = refusal q in refusal_def q; P.is_refused_def q why; P.is_accepted_def q; P.first_reason_def q; let k = P.first_reason q in
  let step (w : t) (left : t) : {u : unit | P.none_before q w left === (left <= 0Z || (not (P.is_wrong q (w - 1Z)) && P.none_before q (w - 1Z) (left - 1Z)))} = P.none_before_def q w left in
  let six (w : t) (l : t) : {u : unit | not (l <= 6Z) || (P.none_before q w l === ((l <= 0Z || not (P.is_wrong q (w - 1Z))) && (l <= 1Z || not (P.is_wrong q (w - 2Z))) && (l <= 2Z || not (P.is_wrong q (w - 3Z)))
      && (l <= 3Z || not (P.is_wrong q (w - 4Z))) && (l <= 4Z || not (P.is_wrong q (w - 5Z))) && (l <= 5Z || not (P.is_wrong q (w - 6Z)))))} =
    step w l; step (w - 1Z) (l - 1Z); step (w - 2Z) (l - 2Z); step (w - 3Z) (l - 3Z); step (w - 4Z) (l - 4Z); step (w - 5Z) (l - 5Z); step (w - 6Z) (l - 6Z) in
  six why (why - k); six (k + 6Z) 6Z;
  P.is_wrong_def q (k + 0Z); P.is_wrong_def q (k + 1Z); P.is_wrong_def q (k + 2Z); P.is_wrong_def q (k + 3Z); P.is_wrong_def q (k + 4Z); P.is_wrong_def q (k + 5Z);
  match q with
  | Too_many _ -> ()
  | Lengths (g, r, s) -> Stream_laws.stream_refused g r s; Stream_plain.stream_wrong_def g r s 27Z
  | Map m -> Raster_laws.map_refused m
  | Class c -> P.texts_of_def c; Rock_laws.rock_long_is (P.texts_of c) c.list c.may; Rock_laws.out_is (-1_000_000Z) 1_000_000Z c.may; Rock_laws.factors_are c.list
  | Yields (_, l) -> Yield_laws.too_long_is l; Yield_laws.unknown_is l 1Z 1Z; let v = Yield_spec.first_unknown l 1Z in Yield_laws.unknown_is l 1Z v; Yield_laws.known_after l 1Z

(* {1 The answer} *)

let (told @ total) (q : {q : question | match q with Too_many (why, _) -> why = 21Z || why = 31Z | _ -> true}) :
    {u : unit | let why = refusal q in P.says q (if why <> 0Z then why :: detail q why else 0Z :: answer q)} @ ghost = ghost_ (
  let why = refusal q in let a = if why <> 0Z then why :: detail q why else 0Z :: answer q in P.says_def q a; detail_def q why; answer_def q; P.is_answer_def q (answer q); refusal_def q; refused_or_not q;
  match q with
  | Too_many (reason, _) -> P.is_refused_def q why; P.is_wrong_def q why; P.first_reason_def q; P.none_before_def q why (why - P.first_reason q)
  | Lengths (g, r, s) -> if why = 0Z then begin Stream_spec.stream_refusal_def g r s; Stream_laws.streams_told g r s end else Stream_laws.stream_refused g r s
  | Map m -> if why = 0Z then Raster_laws.map_told m else Raster_laws.map_refused m
  | Class c ->
    P.texts_of_def c; P.choices_of_def c; let k = P.choices_of c in let r = P.texts_of c in Rock_laws.rock_of_def k r; Rock_laws.rock_told k r c.may c.list
  | Yields (take, l) ->
    let v = Yield_spec.first_unknown l 1Z in Yield_laws.known_after l 1Z;
    if why = 0Z then Yield_laws.figures_right take l 1Z else if why = 72Z then Yield_laws.unknown_is l 1Z v else ())

(* {1 One answer} *)

let rec (not_before @ total) (q : question) (why : t) (left : t) (v : {v : t | v < why && why - left <= v && P.is_wrong q v}) : {u : unit | not (P.none_before q why left)} =
  P.none_before_def q why left; if v = why - 1Z then () else not_before q (why - 1Z) (left - 1Z) v
[@@decreases if left <= 0Z then 0Z else left]
let (from_first @ total) (q : question) (why : {w : t | P.is_wrong q w}) : {u : unit | let k = P.first_reason q in k <= why && why < k + 6Z} =
  P.is_wrong_def q why; P.first_reason_def q; match q with Lengths (g, r, s) -> Stream_plain.stream_wrong_def g r s why | Map m -> Raster_plain.map_wrong_def m why | _ -> ()
let (one_reason @ total) (q : question) (v : {v : t | P.is_refused q v}) (w : {w : t | P.is_refused q w}) : {u : unit | v = w && not (P.is_accepted q)} =
  P.is_refused_def q v; P.is_refused_def q w; P.is_accepted_def q; let k = P.first_reason q in from_first q v; from_first q w; not_before q (k + 6Z) 6Z v;
  if v < w then not_before q w (w - k) v else if w < v then not_before q v (v - k) w else ()
let (one_says @ total) (q : question) (a : {a : t list | P.says q a}) (b : {b : t list | P.says q b}) : {u : unit | a === b} @ ghost = ghost_ (
  P.says_def q a; P.says_def q b;
  match a, b with
  | v :: x, w :: y ->
    if v <> 0Z && w <> 0Z then begin one_reason q v w; match q, x, y with Yields (_, l), [ p ], [ p' ] -> Yield_laws.one_place l p p' | _ -> () end
    else if v <> 0Z then one_reason q v v else if w <> 0Z then one_reason q w w
    else begin
      P.is_answer_def q x; P.is_answer_def q y;
      match q with
      | Too_many _ -> ()
      | Lengths (g, r, s) ->
        P.is_accepted_def q; P.first_reason_def q; P.none_before_def q 28Z 6Z; P.none_before_def q 27Z 5Z; P.none_before_def q 26Z 4Z; P.none_before_def q 25Z 3Z; P.none_before_def q 24Z 2Z; P.is_wrong_def q 23Z;
        Stream_plain.stream_wrong_def g r s 23Z; Raster_plain.beyond_def 0Z g.Stream_spec.area 100_000_000_000_000_000Z; Stream_laws.one_streams g r s x y
      | Map m -> Raster_laws.one_map m x y
      | Class c -> Rock_laws.one_rock (P.choices_of c) (P.texts_of c) c.may c.list x y
      | Yields (take, l) -> Yield_laws.one_answer take l x y
    end
  | _ -> ())
