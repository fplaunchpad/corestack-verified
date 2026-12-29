(* Section 7: the answer of mix_spec.ml is right by mix_plain.ml, and no other is. *)
open Bigint
open Word_spec
open Cell_spec
open Mix_spec
open Plain
open Mix_plain
open Place_laws

let (five_stand @ total) (l : word list) (p : t) (a1 : cell) (a2 : cell) (a3 : cell) (a4 : cell) (a5 : cell) (rest : {r : cell list | stand l p (a1 :: a2 :: a3 :: a4 :: a5 :: r)}) :
    {u : unit | is_at l p a1 && is_at l (p + 2Z) a2 && is_at l (p + 4Z) a3 && is_at l (p + 6Z) a4 && is_at l (p + 8Z) a5 && stand l (p + 10Z) rest} =
  stand_def l p (a1 :: a2 :: a3 :: a4 :: a5 :: rest); stand_def l (p + 2Z) (a2 :: a3 :: a4 :: a5 :: rest); stand_def l (p + 4Z) (a3 :: a4 :: a5 :: rest); stand_def l (p + 6Z) (a4 :: a5 :: rest); stand_def l (p + 8Z) (a5 :: rest)

(* {1 The two largest} *)

(* The numbers of the five shares, in a list, with the leaders of the definition and the ranks. *)
let (leaders_are @ total) (l : word list) (p : t) (a1 : cell) (a2 : cell) (a3 : cell) (a4 : cell)
    (a5 : {a5 : cell | num a1 = number_at l p && num a2 = number_at l (p + 2Z) && num a3 = number_at l (p + 4Z) && num a4 = number_at l (p + 6Z) && num a5 = number_at l (p + 8Z)}) :
    {u : unit | let c = [ a1; a2; a3; a4; a5 ] in let first = leads 0Z 1Z c in let second = leads first.place 1Z c in
      is_ranked l p 0Z first.place && is_ranked l p 1Z second.place && first.share = number_at l (p + 2Z * first.place - 2Z) && alike first.share c = equal_count l p first.share} =
  let c = [ a1; a2; a3; a4; a5 ] in let c2 = [ a2; a3; a4; a5 ] in let c3 = [ a3; a4; a5 ] in let c4 = [ a4; a5 ] in let c5 = [ a5 ] in
  let unroll (skip : t) : {u : unit | leads skip 1Z c === (let r5 = if 5Z <> skip then { place = 5Z; share = num a5 } else { place = 0Z; share = 0Z } in
      let r4 = if 4Z <> skip && (r5.place = 0Z || r5.share <= num a4) then { place = 4Z; share = num a4 } else r5 in let r3 = if 3Z <> skip && (r4.place = 0Z || r4.share <= num a3) then { place = 3Z; share = num a3 } else r4 in
      let r2 = if 2Z <> skip && (r3.place = 0Z || r3.share <= num a2) then { place = 2Z; share = num a2 } else r3 in if 1Z <> skip && (r2.place = 0Z || r2.share <= num a1) then { place = 1Z; share = num a1 } else r2)} =
    leads_def skip 1Z c; leads_def skip 2Z c2; leads_def skip 3Z c3; leads_def skip 4Z c4; leads_def skip 5Z c5; leads_def skip 6Z [] in
  unroll 0Z; let first = leads 0Z 1Z c in unroll first.place; let second = leads first.place 1Z c in
  let v = first.share in alike_def v c; alike_def v c2; alike_def v c3; alike_def v c4; alike_def v c5; alike_def v []; equal_count_def l p v;
  flag_is (num a1 = v); flag_is (num a2 = v); flag_is (num a3 = v); flag_is (num a4 = v); flag_is (num a5 = v);
  let ranks (q : t) : {u : unit | in_front_of l p q = (let f (r : t) = if number_at l q < number_at l r || (number_at l r = number_at l q && r < q) then 1Z else 0Z in f p + f (p + 2Z) + f (p + 4Z) + f (p + 6Z) + f (p + 8Z))} =
    in_front_of_def l p q; leads_over_def l p q; leads_over_def l (p + 2Z) q; leads_over_def l (p + 4Z) q; leads_over_def l (p + 6Z) q; leads_over_def l (p + 8Z) q in
  is_ranked_def l p 0Z first.place; is_ranked_def l p 1Z second.place; ranks (p + 2Z * first.place - 2Z); ranks (p + 2Z * second.place - 2Z)

let (figure_told @ total) (a : t option list) (o : t) (r : t) (v : t) (says : bool)
    (f : {f : cell | f === over r v && out a o === f.v && out a (o + 1Z) === Some f.why && (r <> 0Z || (says && true))}) : {u : unit | is_figure_that a o r says && (r <> 0Z || value a o = v)} =
  over_def r v; missing_def r; known_def v; is_figure_that_def a o r says; gives_def a (o + 1Z) r; is_none_def a o; value_def a o
let (leaders_told @ total) (l : word list) (p : t) (a1 : cell) (a2 : cell) (a3 : cell) (a4 : cell) (a5 : {a5 : cell | stand l p [ a1; a2; a3; a4; a5 ]}) (a : t option list) (o : {o : t | 0Z <= o})
    (more : {r : t option list | tail a o === two_largest [ a1; a2; a3; a4; a5 ] r}) : {u : unit | leaders_say l a p o && tail a (o + 6Z) === more} =
  let c = [ a1; a2; a3; a4; a5 ] in two_largest_def c more; leaders_say_def l a p o; five_stand l p a1 a2 a3 a4 a5 []; folds_are l p c; count_def c; count_def [ a2; a3; a4; a5 ]; count_def [ a3; a4; a5 ]; count_def [ a4; a5 ]; count_def [ a5 ]; count_def [];
  let first = leads 0Z 1Z c in let second = leads first.place 1Z c in let same = alike first.share c in let ok = sum c <> 0Z in
  let r = or_else (first_missing c) (no_answer_if (sum c = 0Z)) in no_answer_if_def (sum c = 0Z); no_answer_if_def (not ok);
  figure_is c ok first.place; figure_is c ok second.place; figure_is c ok same;
  let f1 = figure c ok first.place in let f2 = figure c ok second.place in let f3 = figure c ok same in
  let r3 = put f3 more in let r2 = put f2 r3 in put_told a o f1 r2; put_told a (o + 2Z) f2 r3; put_told a (o + 4Z) f3 more;
  let _ : {u : unit | r <> 0Z || (is_ranked l p 0Z first.place && is_ranked l p 1Z second.place && first.share = number_at l (p + 2Z * first.place - 2Z) && same = equal_count l p first.share)} =
    if r <> 0Z then () else begin
      or_else_def (first_missing c) (no_answer_if (sum c = 0Z)); first_missing_def c; first_missing_def [ a2; a3; a4; a5 ]; first_missing_def [ a3; a4; a5 ]; first_missing_def [ a4; a5 ]; first_missing_def [ a5 ]; first_missing_def [];
      num_is l p a1; num_is l (p + 2Z) a2; num_is l (p + 4Z) a3; num_is l (p + 6Z) a4; num_is l (p + 8Z) a5; leaders_are l p a1 a2 a3 a4 a5 end in
  over_def r first.place; over_def r second.place; missing_def r; known_def first.place; known_def second.place; value_def a o; value_def a (o + 2Z);
  figure_told a o r first.place (is_ranked l p 0Z (value a o)) f1; figure_told a (o + 2Z) r second.place (is_ranked l p 1Z (value a (o + 2Z))) f2;
  over_def r same; over_def r (equal_count l p (number_at l (p + 2Z * value a o - 2Z))); over_told a (o + 4Z) r (equal_count l p (number_at l (p + 2Z * value a o - 2Z)))

(* {1 The answer} *)

let (ten_told @ total) (l : word list) (a1 : cell) (a2 : cell) (a3 : cell) (a4 : cell) (a5 : cell) (b1 : cell) (b2 : cell) (b3 : cell) (b4 : cell) (b5 : {b5 : cell | stand l 5Z [ a1; a2; a3; a4; a5; b1; b2; b3; b4; b5 ]})
    (a : {a : t option list | tail a 1Z === put (differ (level (number_at l 1Z) (number_at l 2Z)) [ a1; a2; a3; a4; a5 ] [ b1; b2; b3; b4; b5 ]) (two_largest [ a1; a2; a3; a4; a5 ] (two_largest [ b1; b2; b3; b4; b5 ] []))}) : {u : unit | mix_says l a} =
  let a' = [ a1; a2; a3; a4; a5 ] in let b' = [ b1; b2; b3; b4; b5 ] in let all = [ a1; a2; a3; a4; a5; b1; b2; b3; b4; b5 ] in let h = level (number_at l 1Z) (number_at l 2Z) in
  five_stand l 5Z a1 a2 a3 a4 a5 b'; five_stand l 15Z b1 b2 b3 b4 b5 []; stand_def l 25Z [];
  stand_def l 5Z a'; stand_def l 7Z [ a2; a3; a4; a5 ]; stand_def l 9Z [ a3; a4; a5 ]; stand_def l 11Z [ a4; a5 ]; stand_def l 13Z [ a5 ]; stand_def l 15Z [];
  let f = differ h a' b' in let g2 = two_largest b' [] in let g1 = two_largest a' g2 in put_told a 1Z f g1; leaders_told l 5Z a1 a2 a3 a4 a5 a 3Z g2; leaders_told l 15Z b1 b2 b3 b4 b5 a 9Z [];
  mix_says_def l a; size_def [];
  joined_def a' b'; joined_def [ a2; a3; a4; a5 ] b'; joined_def [ a3; a4; a5 ] b'; joined_def [ a4; a5 ] b'; joined_def [ a5 ] b'; joined_def [] b';
  count_def all; count_def [ a2; a3; a4; a5; b1; b2; b3; b4; b5 ]; count_def [ a3; a4; a5; b1; b2; b3; b4; b5 ]; count_def [ a4; a5; b1; b2; b3; b4; b5 ]; count_def [ a5; b1; b2; b3; b4; b5 ];
  count_def b'; count_def [ b2; b3; b4; b5 ]; count_def [ b3; b4; b5 ]; count_def [ b4; b5 ]; count_def [ b5 ]; count_def [];
  count_def a'; count_def [ a2; a3; a4; a5 ]; count_def [ a3; a4; a5 ]; count_def [ a4; a5 ]; count_def [ a5 ]; folds_are l 5Z all; folds_are l 5Z a'; folds_are l 15Z b';
  level_def (number_at l 1Z) (number_at l 2Z); threshold_def l; watershed_total_def l; tehsil_total_def l; differ_def h a' b'; differ_reason_def l; differs_def l; same_parts_def l;
  let s = sum a' in let q = sum b' in let first = first_missing all in no_answer_if_def (s = 0Z || q = 0Z); let none = no_answer_if (s = 0Z || q = 0Z) in or_else_def first none; or_else_def (or_else first none) (if differs l = 2Z then 6Z else 0Z);
  let r = differ_reason l in let v = differs l in missing_def first; missing_def 5Z; missing_def 6Z; five_def a' b' h;
  let _ : {u : unit | f === over r v} =
    over_def r v; missing_def r; known_def v;
    if first <> 0Z || s = 0Z || q = 0Z then () else begin
      first_missing_def all; first_missing_def [ a2; a3; a4; a5; b1; b2; b3; b4; b5 ]; first_missing_def [ a3; a4; a5; b1; b2; b3; b4; b5 ]; first_missing_def [ a4; a5; b1; b2; b3; b4; b5 ]; first_missing_def [ a5; b1; b2; b3; b4; b5 ];
      first_missing_def b'; first_missing_def [ b2; b3; b4; b5 ]; first_missing_def [ b3; b4; b5 ]; first_missing_def [ b4; b5 ]; first_missing_def [ b5 ]; first_missing_def [];
      num_is l 5Z a1; num_is l 7Z a2; num_is l 9Z a3; num_is l 11Z a4; num_is l 13Z a5; num_is l 15Z b1; num_is l 17Z b2; num_is l 19Z b3; num_is l 21Z b4; num_is l 23Z b5;
      same_part_def l 5Z; same_part_def l 7Z; same_part_def l 9Z; same_part_def l 11Z; same_part_def l 13Z;
      same_mix_def s q a' b'; same_mix_def s q [ a2; a3; a4; a5 ] [ b2; b3; b4; b5 ]; same_mix_def s q [ a3; a4; a5 ] [ b3; b4; b5 ]; same_mix_def s q [ a4; a5 ] [ b4; b5 ]; same_mix_def s q [ a5 ] [ b5 ]; same_mix_def s q [] [];
      flag_is (not (same_parts l)); flag_def (not (same_parts l)); known_def (five a' b' h); known_def (one_if (not (same_mix s q a' b')))
    end in
  over_told a 1Z r v;
  leaders_say_def l a 15Z 9Z; let r' = or_else (first_why l 15Z 25Z) (no_answer_if (known_total l 15Z 25Z = 0Z)) in is_figure_def a 13Z r' (equal_count l 15Z (number_at l (15Z + 2Z * value a 9Z - 2Z))); reaches a 14Z r'; tail_size a 15Z

let (ten_cells @ total) (l : word list) (c : {c : cell list | stand l 5Z c && count c = 10Z})
    (a : {a : t option list | tail a 1Z === (let x = first_cells 5Z c in let y = cells_behind 5Z c in put (differ (level (number_at l 1Z) (number_at l 2Z)) x y) (two_largest x (two_largest y [])))}) (u : unit) : {u : unit | mix_says l a} =
  ignore u;
  let more (r : cell list) : {u : unit | match r with [] -> count r = 0Z | _ :: s -> count r = 1Z + count s && 0Z <= count s} = count_def r; match r with [] -> () | _ :: s -> count_up s in
  more c; match c with [] -> () | a1 :: c -> more c; match c with [] -> () | a2 :: c -> more c; match c with [] -> () | a3 :: c -> more c; match c with [] -> () | a4 :: c -> more c; match c with [] -> () | a5 :: c ->
  more c; match c with [] -> () | b1 :: c -> more c; match c with [] -> () | b2 :: c -> more c; match c with [] -> () | b3 :: c -> more c; match c with [] -> () | b4 :: c -> more c; match c with [] -> () | b5 :: c ->
  more c; match c with
  | _ :: _ -> ()
  | [] ->
    let b' = [ b1; b2; b3; b4; b5 ] in
    first_cells_def 5Z (a1 :: a2 :: a3 :: a4 :: a5 :: b'); first_cells_def 4Z (a2 :: a3 :: a4 :: a5 :: b'); first_cells_def 3Z (a3 :: a4 :: a5 :: b'); first_cells_def 2Z (a4 :: a5 :: b'); first_cells_def 1Z (a5 :: b'); first_cells_def 0Z b';
    cells_behind_def 5Z (a1 :: a2 :: a3 :: a4 :: a5 :: b'); cells_behind_def 4Z (a2 :: a3 :: a4 :: a5 :: b'); cells_behind_def 3Z (a3 :: a4 :: a5 :: b'); cells_behind_def 2Z (a4 :: a5 :: b'); cells_behind_def 1Z (a5 :: b'); cells_behind_def 0Z b';
    ten_told l a1 a2 a3 a4 a5 b1 b2 b3 b4 b5 a

let (mix_told @ total) (l : word list) : {u : unit | let a = mix_reply l in settled (mix_question l) (mix_argument l) (mix_size l) (mix_range l) (mix_says l a) a} =
  let a = mix_reply l in settled_def (mix_question l) (mix_argument l) (mix_size l) (mix_range l) (mix_says l a) a;
  mix_reply_def l; mix_question_def l; mix_argument_def l; mix_size_def l; mix_range_def l; answer_is a; size_def [];
  amount_up l; rest_at_def l 0Z; step l 0Z; step l 1Z; step l 2Z; step l 3Z; step l 4Z;
  match l with
  | _ :: _ :: _ :: _ :: _ :: rest ->
    word_is l 3Z; word_is l 4Z; amount_rest l 5Z; amount_up rest; argument_is l 1Z 0Z 1Z; argument_is l 2Z 0Z 1_000Z;
    if mix_question l then begin
      let c = cells_of rest in cells_are l 5Z (number_at l 3Z + number_at l 4Z) 0Z 1_000_000Z;
      if mix_argument l || mix_size l || mix_range l then () else ten_cells l c a ()
    end else ()
  | _ -> ()

(* {1 No other answer} *)

let (ranks_one @ total) (l : word list) (p : t) (rank : {r : t | r = 0Z || r = 1Z}) (x : {x : t | is_ranked l p rank x}) (y : {y : t | is_ranked l p rank y}) : {u : unit | x = y} =
  is_ranked_def l p rank x; is_ranked_def l p rank y;
  let ranks (q : t) : {u : unit | in_front_of l p q = (let f (r : t) = if number_at l q < number_at l r || (number_at l r = number_at l q && r < q) then 1Z else 0Z in f p + f (p + 2Z) + f (p + 4Z) + f (p + 6Z) + f (p + 8Z))} =
    in_front_of_def l p q; leads_over_def l p q; leads_over_def l (p + 2Z) q; leads_over_def l (p + 4Z) q; leads_over_def l (p + 6Z) q; leads_over_def l (p + 8Z) q in
  ranks (p + 2Z * x - 2Z); ranks (p + 2Z * y - 2Z)
let (leaders_one @ total) (l : word list) (a : t option list) (b : t option list) (p : t) (o : {o : t | 0Z <= o && same_before a b o && leaders_say l a p o && leaders_say l b p o}) : {u : unit | same_before a b (o + 6Z)} =
  leaders_say_def l a p o; leaders_say_def l b p o; let r = or_else (first_why l p (p + 10Z)) (no_answer_if (known_total l p (p + 10Z) = 0Z)) in let v = value a o in let w = value b o in let v' = value a (o + 2Z) in let w' = value b (o + 2Z) in
  is_figure_that_def a o r (is_ranked l p 0Z v); is_figure_that_def b o r (is_ranked l p 0Z w); is_figure_that_def a (o + 2Z) r (is_ranked l p 1Z v'); is_figure_that_def b (o + 2Z) r (is_ranked l p 1Z w');
  (if r = 0Z then begin ranks_one l p 0Z v w; ranks_one l p 1Z v' w' end else ()); that_more a b o r; that_more a b (o + 2Z) r;
  let k = equal_count l p (number_at l (p + 2Z * v - 2Z)) in is_none_def a o; is_none_def b o; value_def a o; value_def b o; figure_more a b (o + 4Z) r k
let (mix_one @ total) (l : word list) (a : {a : t option list | gives a 0Z 0Z && mix_says l a}) (b : {b : t option list | gives b 0Z 0Z && mix_says l b}) : {u : unit | a === b} =
  mix_says_def l a; mix_says_def l b; same_before_def a b 0Z; one_more a b 0Z 0Z; figure_more a b 1Z (differ_reason l) (differs l); leaders_one l a b 5Z 3Z; leaders_one l a b 15Z 9Z; same_list a b
