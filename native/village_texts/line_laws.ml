(* Sections 3, 7, 8, 9, 13 and 14, in which each line of table 1 has its own numbers: those of the definition are right by plain_answers.ml. *)
open Bigint
open Cell_spec
open Rule_spec
open Question_spec
open Plain
open Plain_texts
open Plain_answers
open Place_laws
open Refusal_laws
open Cell_laws

let (blank_is @ total) (l : word list) (i : t) (v : {v : t | v = number_at l i}) : {u : unit | (plain v).why = blank_at l i && (plain v).v = v} = blank_at_def l i; plain_is v

let (fish_told @ total) (l : word list) (p : t) (x : {x : t list | nums_at l p x && length x = 3Z}) (a : t list) (o : t) (rest : {r : t list | is_tail a o (fish (number_at l 1Z) (plain (field x 0Z)) (plain (field x 1Z)) (plain (field x 2Z)) r)}) :
    {u : unit | fish_says l p a o && is_tail a (o + 4Z) rest} =
  field_at l p x 0Z; field_at l p x 1Z; field_at l p x 2Z; let f = field x 0Z in let g = field x 1Z in let h = field x 2Z in blank_is l p f; blank_is l (p + 1Z) g; blank_is l (p + 2Z) h;
  let r = plain f in let z = plain g in let t = plain h in let limit = number_at l 1Z in fish_def limit r z t rest; fish_says_def l p a o; first_missing_def [ r; z; t ]; first_missing_def [ z; t ]; first_missing_def [ t ]; first_missing_def [];
  let why = first_missing [ r; z; t ] in let b1 = r.v > limit in let b2 = z.v > limit in let b3 = t.v <> -1Z in one_if_def b1; one_if_def b2; one_if_def b3; one_if_def (b1 && b2 && b3);
  let s = 34Z * one_if b1 + 33Z * one_if b2 + 33Z * one_if b3 in let y = one_if (b1 && b2 && b3) in over_is why s; over_is why y;
  figure_told a o (over why s) (put (over why y) rest) why s; figure_told a (o + 2Z) (over why y) rest why y; is_figure_def a o why s

let (class_told @ total) (c : figure) (reason : {r : t | c.why = r}) (class_ : {k : t | c.v = (if reason = 0Z then k else gone ())}) (a : t list) (o : t) (rest : {r : t list | is_tail a o (put_class c r)}) : {u : unit | class_says reason class_ a o && is_tail a (o + 3Z) rest} =
  put_class_def c rest; figure_told a o c (score c :: rest) reason class_; one_told a (o + 2Z) (score c) rest; class_says_def reason class_ a o; score_def c
let (topic_told @ total) (l : word list) (p : t) (v : {v : t | v = number_at l p}) (b : {b : bag | bag_stands l (p + 1Z) b}) (a : t list) (o : t)
    (rest : {r : t list | is_tail a o (put_class (class_of (number_at l 1Z) (number_at l 2Z) (number_at l 3Z) (number_at l 4Z) b v) r) && number_at l 2Z <= number_at l 3Z && 0Z <= number_at l 1Z && number_at l 1Z <= 2Z && 0Z <= number_at l 4Z && number_at l 4Z <= 1Z}) :
    {u : unit | topic_says l p a o && is_tail a (o + 3Z) rest} =
  let low = number_at l 2Z in let high = number_at l 3Z in let use = number_at l 1Z in let top = number_at l 4Z in let c = class_of use low high top b v in
  class_of_def use low high top b v; class_by_number_def low high top v; Stamp_laws.class_is l (p + 1Z) b; topic_says_def l p a o; number_class_def l v; blank_at_def l p; missing_def 4Z; known_def 1Z; known_def 2Z; known_def 3Z;
  let name = named_class l (p + 1Z) in if use = 1Z || (use = 2Z && name = 0Z) then class_told c (blank_at l p) (number_class l v) a o rest else class_told c (if name = 0Z then 4Z else if name = -1Z then 6Z else 0Z) name a o rest
let (school_told @ total) (l : word list) (p : t) (x : {x : t list | nums_at l p x && length x = 2Z}) (a : t list) (o : t) (rest : {r : t list | is_tail a o (put_class (schools (number_at l 1Z) (number_at l 2Z) (plain (field x 0Z)) (plain (field x 1Z))) r)}) :
    {u : unit | school_says l p a o && is_tail a (o + 3Z) rest} =
  field_at l p x 0Z; field_at l p x 1Z; let e = plain (field x 0Z) in let h = plain (field x 1Z) in blank_is l p (field x 0Z); blank_is l (p + 1Z) (field x 1Z); let le = number_at l 1Z in let lh = number_at l 2Z in
  schools_def le lh e h; school_says_def l p a o; first_missing_def [ e; h ]; first_missing_def [ h ]; first_missing_def []; let why = first_missing [ e; h ] in let v = if e.v > le && h.v > lh then 3Z else if e.v < le && h.v < lh then 1Z else 2Z in
  over_is why v; class_told (schools le lh e h) why v a o rest

let (group_is @ total) (l : word list) (i : t) (v : {v : t | v = number_at l i}) : {u : unit | is_present (plain v) === is_group l i && presence (plain v) = group_flag l i} =
  plain_is v; is_present_def (plain v); is_group_def l i; presence_def (plain v); group_flag_def l i; one_if_def (is_present (plain v))
let (mixed_told @ total) (l : word list) (p : t) (x : {x : t list | nums_at l p x && length x = 4Z}) (a : t list) (o : t)
    (rest : {r : t list | let f (j : t) = plain (field x j) in is_tail a o (put (mixture [ f 0Z; f 1Z; f 2Z; f 3Z ]) (presence (f 0Z) :: presence (f 1Z) :: presence (f 2Z) :: presence (f 3Z) :: r))}) : {u : unit | mixed_says l p a o && is_tail a (o + 6Z) rest} =
  field_at l p x 0Z; field_at l p x 1Z; field_at l p x 2Z; field_at l p x 3Z; let a1 = field x 0Z in let a2 = field x 1Z in let a3 = field x 2Z in let a4 = field x 3Z in
  group_is l p a1; group_is l (p + 1Z) a2; group_is l (p + 2Z) a3; group_is l (p + 3Z) a4; plain_is a1; plain_is a2; plain_is a3; plain_is a4;
  let c1 = plain a1 in let c2 = plain a2 in let c3 = plain a3 in let c4 = plain a4 in let all = [ c1; c2; c3; c4 ] in
  mixture_def all; mixed_says_def l p a o; present_def all; present_def [ c2; c3; c4 ]; present_def [ c3; c4 ]; present_def [ c4 ]; present_def []; knowns_def all; knowns_def [ c2; c3; c4 ]; knowns_def [ c3; c4 ]; knowns_def [ c4 ]; knowns_def [];
  count_def all; count_def [ c2; c3; c4 ]; count_def [ c3; c4 ]; count_def [ c4 ]; count_def []; one_if_def (is_present c1); one_if_def (is_present c2); one_if_def (is_present c3); one_if_def (is_present c4); one_if_def (c1.why = 0Z); one_if_def (c2.why = 0Z); one_if_def (c3.why = 0Z); one_if_def (c4.why = 0Z);
  known_def 1Z; known_def 2Z; missing_def 4Z; missing_def 5Z;
  let m = mixture all in let r4 = presence c4 :: rest in let r3 = presence c3 :: r4 in let r2 = presence c2 :: r3 in let r1 = presence c1 :: r2 in
  figure_told a o m r1 m.why (if present all >= 2Z then 2Z else 1Z); one_told a (o + 2Z) (presence c1) r2; one_told a (o + 3Z) (presence c2) r3; one_told a (o + 4Z) (presence c3) r4; one_told a (o + 5Z) (presence c4) rest

(* The factor in lowest terms, and the yards and metres that it is made of. *)
let (acre_is @ total) (v : t) (r : {r : t | is_nearest (390_625_000Z * v) 158_080_329Z r}) : {u : unit | is_nearest (v * 1_000_000_000_000Z) (4_840Z * 9_144Z * 9_144Z) r} =
  is_nearest_def (390_625_000Z * v) 158_080_329Z r; is_nearest_def (v * 1_000_000_000_000Z) (4_840Z * 9_144Z * 9_144Z) r
let (area_told @ total) (l : word list) (p : t) (v : {v : t | v = number_at l p}) (a : t list) (o : t) (rest : {r : t list | let f = plain v in is_tail a o (put (over f.why (acres f.v)) (put (over f.why (square_km f.v)) r))}) :
    {u : unit | area_says l p a o && is_tail a (o + 4Z) rest} =
  blank_is l p v; area_says_def l p a o; let why = blank_at l p in let e = acres v in let k = square_km v in acres_def v; square_km_def v; nearest_is (390_625_000Z * v) 158_080_329Z; nearest_is v 10_000Z; acre_is v e; over_is why e; over_is why k;
  let last = put (over why k) rest in quotient_told a o (over why e) last why (v * 1_000_000_000_000Z) (4_840Z * 9_144Z * 9_144Z); quotient_told a (o + 2Z) (over why k) rest why v 10_000Z
let (work_told @ total) (l : word list) (p : t) (s : {b : bag | bag_stands l p b}) (k : {b : bag | bag_stands l (behind_bag l p) b}) (a : t list) (o : t) (rest : {r : t list | is_tail a o (put (Words_spec.year_of s) (Words_spec.kind_of k :: r))}) :
    {u : unit | work_says l p a o && is_tail a (o + 3Z) rest} =
  Stamp_laws.stamp_is l p s; Stamp_laws.kind_is l (behind_bag l p) k 1Z; Words_spec.kind_of_def k; work_says_def l p a o; let f = Words_spec.year_of s in let n = Words_spec.kind_of k in
  figure_told a o f (n :: rest) (why_year l p) (stamp_day l p).year; one_told a (o + 2Z) n rest

(* {1 One line, and all lines} *)

let[@def transparent] by_lines (k : t) : bool = k = 3Z || k = 7Z || k = 8Z || k = 9Z || k = 13Z || k = 14Z
let (block_told @ total) (l : word list) (q : {q : question | stands l q && by_lines q.kind && arguments_right q}) (p : t) (x : {x : line | line_stands l p (numbers_in q.kind 1Z) (bags_in q.kind 1Z) x}) (a : t list) (o : t) (rest : {r : t list | is_tail a o (block q x r)}) :
    {u : unit | line_says l p a o && is_tail a (o + wide q.kind) rest} =
  stands_is l q; let k = q.kind in block_def q x rest; line_says_def l p a o; wide_def k; numbers_in_def k 1Z; bags_in_def k 1Z; line_stands_def l p (numbers_in k 1Z) (bags_in k 1Z) x;
  if k = 3Z then work_told l p x.one x.two a o rest
  else if k = 7Z then fish_told l p x.nums a o rest
  else if k = 8Z then begin arguments_right_def q; from_to_def 0Z q.a 2Z; from_to_def 0Z q.d 1Z; field_at l p x.nums 0Z; topic_told l p (field x.nums 0Z) x.one a o rest end
  else if k = 9Z then school_told l p x.nums a o rest
  else if k = 13Z then mixed_told l p x.nums a o rest
  else begin field_at l p x.nums 0Z; area_told l p (field x.nums 0Z) a o rest end
let rec (blocks_told @ total) (l : word list) (q : {q : question | stands l q && by_lines q.kind && arguments_right q}) (p : t) (xs : {xs : line list | lines_stand l p (numbers_in q.kind 1Z) (bags_in q.kind 1Z) xs}) (a : t list) (o : {o : t | is_tail a o (blocks q xs)}) :
    {u : unit | lines_say l p (how_many xs) a o} =
  let k = q.kind in let g = numbers_in k 1Z in let h = bags_in k 1Z in stands_is l q; first_line l p g h xs; blocks_def q xs; lines_say_def l p (how_many xs) a o; is_tail_def a o [];
  match xs with [] -> () | x :: r -> block_told l q p x a o (blocks q r); blocks_told l q (behind_line l p g h) r a (o + wide k)
