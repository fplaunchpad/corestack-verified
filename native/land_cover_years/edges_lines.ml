(* Whole lines, proved from the characters that are read to those that are written. The lines and the answers
   were written by hand, and a script wrote the calls. *)
open Years_spec
open Words

type digit = {c : int | 48 <= c && c <= 57}

(* {1 Numbers of one, two and four digits, and with a minus} *)

let (one_last @ total) (a : digit) :
    {u : unit | all_numbers (Digits.numbers Digits.Between ([a])) === Some ([(a - 48)])} =
  let v = (a - 48) in
  Digits.blank_def a; Digits.is_digit_def a; Digits.is_minus_def a;
  Digits.blank_def 45; Digits.is_digit_def 45; Digits.is_minus_def 45; Digits.blank_def 32;
  Digits.numbers_def (Digits.Between) [a]; Digits.Size.longer_def 0Z a;
  let z1 = Digits.Size.longer 0Z a in
  Digits.numbers_def (Digits.Digits (false, z1)) []; Digits.Size.nearest_def false z1;
  all_numbers_def Digits.End; all_numbers_def (Digits.Number (v, Digits.End))

let (one @ total) (a : digit) (rest : Digits.text) (w : {w : int list | all_numbers (Digits.numbers Digits.Between rest) === Some w}) :
    {u : unit | all_numbers (Digits.numbers Digits.Between (a :: 32 :: rest)) === Some (((a - 48)) :: w)} =
  let v = (a - 48) in
  Digits.blank_def a; Digits.is_digit_def a; Digits.is_minus_def a;
  Digits.blank_def 45; Digits.is_digit_def 45; Digits.is_minus_def 45; Digits.blank_def 32;
  Digits.numbers_def (Digits.Between) (a :: 32 :: rest); Digits.Size.longer_def 0Z a;
  let z1 = Digits.Size.longer 0Z a in
  Digits.numbers_def (Digits.Digits (false, z1)) (32 :: rest); Digits.Size.nearest_def false z1;
  all_numbers_def (Digits.Number (v, Digits.numbers Digits.Between rest))

let (two_last @ total) (a : digit) (b : digit) :
    {u : unit | all_numbers (Digits.numbers Digits.Between ([a; b])) === Some ([10 * (a - 48) + (b - 48)])} =
  let v = 10 * (a - 48) + (b - 48) in
  Digits.blank_def a; Digits.is_digit_def a; Digits.is_minus_def a;
  Digits.blank_def b; Digits.is_digit_def b; Digits.is_minus_def b;
  Digits.blank_def 45; Digits.is_digit_def 45; Digits.is_minus_def 45; Digits.blank_def 32;
  Digits.numbers_def (Digits.Between) [a; b]; Digits.Size.longer_def 0Z a;
  let z1 = Digits.Size.longer 0Z a in
  Digits.numbers_def (Digits.Digits (false, z1)) [b]; Digits.Size.longer_def z1 b;
  let z2 = Digits.Size.longer z1 b in
  Digits.numbers_def (Digits.Digits (false, z2)) []; Digits.Size.nearest_def false z2;
  all_numbers_def Digits.End; all_numbers_def (Digits.Number (v, Digits.End))

let (two @ total) (a : digit) (b : digit) (rest : Digits.text) (w : {w : int list | all_numbers (Digits.numbers Digits.Between rest) === Some w}) :
    {u : unit | all_numbers (Digits.numbers Digits.Between (a :: b :: 32 :: rest)) === Some ((10 * (a - 48) + (b - 48)) :: w)} =
  let v = 10 * (a - 48) + (b - 48) in
  Digits.blank_def a; Digits.is_digit_def a; Digits.is_minus_def a;
  Digits.blank_def b; Digits.is_digit_def b; Digits.is_minus_def b;
  Digits.blank_def 45; Digits.is_digit_def 45; Digits.is_minus_def 45; Digits.blank_def 32;
  Digits.numbers_def (Digits.Between) (a :: b :: 32 :: rest); Digits.Size.longer_def 0Z a;
  let z1 = Digits.Size.longer 0Z a in
  Digits.numbers_def (Digits.Digits (false, z1)) (b :: 32 :: rest); Digits.Size.longer_def z1 b;
  let z2 = Digits.Size.longer z1 b in
  Digits.numbers_def (Digits.Digits (false, z2)) (32 :: rest); Digits.Size.nearest_def false z2;
  all_numbers_def (Digits.Number (v, Digits.numbers Digits.Between rest))

let (four_last @ total) (a : digit) (b : digit) (c : digit) (d : digit) :
    {u : unit | all_numbers (Digits.numbers Digits.Between ([a; b; c; d])) === Some ([1000 * (a - 48) + 100 * (b - 48) + 10 * (c - 48) + (d - 48)])} =
  let v = 1000 * (a - 48) + 100 * (b - 48) + 10 * (c - 48) + (d - 48) in
  Digits.blank_def a; Digits.is_digit_def a; Digits.is_minus_def a;
  Digits.blank_def b; Digits.is_digit_def b; Digits.is_minus_def b;
  Digits.blank_def c; Digits.is_digit_def c; Digits.is_minus_def c;
  Digits.blank_def d; Digits.is_digit_def d; Digits.is_minus_def d;
  Digits.blank_def 45; Digits.is_digit_def 45; Digits.is_minus_def 45; Digits.blank_def 32;
  Digits.numbers_def (Digits.Between) [a; b; c; d]; Digits.Size.longer_def 0Z a;
  let z1 = Digits.Size.longer 0Z a in
  Digits.numbers_def (Digits.Digits (false, z1)) [b; c; d]; Digits.Size.longer_def z1 b;
  let z2 = Digits.Size.longer z1 b in
  Digits.numbers_def (Digits.Digits (false, z2)) [c; d]; Digits.Size.longer_def z2 c;
  let z3 = Digits.Size.longer z2 c in
  Digits.numbers_def (Digits.Digits (false, z3)) [d]; Digits.Size.longer_def z3 d;
  let z4 = Digits.Size.longer z3 d in
  Digits.numbers_def (Digits.Digits (false, z4)) []; Digits.Size.nearest_def false z4;
  all_numbers_def Digits.End; all_numbers_def (Digits.Number (v, Digits.End))

let (four @ total) (a : digit) (b : digit) (c : digit) (d : digit) (rest : Digits.text) (w : {w : int list | all_numbers (Digits.numbers Digits.Between rest) === Some w}) :
    {u : unit | all_numbers (Digits.numbers Digits.Between (a :: b :: c :: d :: 32 :: rest)) === Some ((1000 * (a - 48) + 100 * (b - 48) + 10 * (c - 48) + (d - 48)) :: w)} =
  let v = 1000 * (a - 48) + 100 * (b - 48) + 10 * (c - 48) + (d - 48) in
  Digits.blank_def a; Digits.is_digit_def a; Digits.is_minus_def a;
  Digits.blank_def b; Digits.is_digit_def b; Digits.is_minus_def b;
  Digits.blank_def c; Digits.is_digit_def c; Digits.is_minus_def c;
  Digits.blank_def d; Digits.is_digit_def d; Digits.is_minus_def d;
  Digits.blank_def 45; Digits.is_digit_def 45; Digits.is_minus_def 45; Digits.blank_def 32;
  Digits.numbers_def (Digits.Between) (a :: b :: c :: d :: 32 :: rest); Digits.Size.longer_def 0Z a;
  let z1 = Digits.Size.longer 0Z a in
  Digits.numbers_def (Digits.Digits (false, z1)) (b :: c :: d :: 32 :: rest); Digits.Size.longer_def z1 b;
  let z2 = Digits.Size.longer z1 b in
  Digits.numbers_def (Digits.Digits (false, z2)) (c :: d :: 32 :: rest); Digits.Size.longer_def z2 c;
  let z3 = Digits.Size.longer z2 c in
  Digits.numbers_def (Digits.Digits (false, z3)) (d :: 32 :: rest); Digits.Size.longer_def z3 d;
  let z4 = Digits.Size.longer z3 d in
  Digits.numbers_def (Digits.Digits (false, z4)) (32 :: rest); Digits.Size.nearest_def false z4;
  all_numbers_def (Digits.Number (v, Digits.numbers Digits.Between rest))

let (minus_last @ total) (a : digit) :
    {u : unit | all_numbers (Digits.numbers Digits.Between ([45; a])) === Some ([-((a - 48))])} =
  let v = -((a - 48)) in
  Digits.blank_def a; Digits.is_digit_def a; Digits.is_minus_def a;
  Digits.blank_def 45; Digits.is_digit_def 45; Digits.is_minus_def 45; Digits.blank_def 32;
  Digits.numbers_def Digits.Between [45; a];
  Digits.numbers_def (Digits.Minus) [a]; Digits.Size.longer_def 0Z a;
  let z2 = Digits.Size.longer 0Z a in
  Digits.numbers_def (Digits.Digits (true, z2)) []; Digits.Size.nearest_def true z2;
  all_numbers_def Digits.End; all_numbers_def (Digits.Number (v, Digits.End))

let (minus @ total) (a : digit) (rest : Digits.text) (w : {w : int list | all_numbers (Digits.numbers Digits.Between rest) === Some w}) :
    {u : unit | all_numbers (Digits.numbers Digits.Between (45 :: a :: 32 :: rest)) === Some ((-((a - 48))) :: w)} =
  let v = -((a - 48)) in
  Digits.blank_def a; Digits.is_digit_def a; Digits.is_minus_def a;
  Digits.blank_def 45; Digits.is_digit_def 45; Digits.is_minus_def 45; Digits.blank_def 32;
  Digits.numbers_def Digits.Between (45 :: a :: 32 :: rest);
  Digits.numbers_def (Digits.Minus) (a :: 32 :: rest); Digits.Size.longer_def 0Z a;
  let z2 = Digits.Size.longer 0Z a in
  Digits.numbers_def (Digits.Digits (true, z2)) (32 :: rest); Digits.Size.nearest_def true z2;
  all_numbers_def (Digits.Number (v, Digits.numbers Digits.Between rest))

(* {1 Lines} *)

(* A line that is read as case [c] has its answer. *)
let (answered @ total) (text : Digits.text) (w : {w : int list | all_numbers (Digits.numbers Digits.Between text) === Some w}) (c : {c : case | read w === Some c}) :
    {u : unit | Words.line text === as_text (answer_to c)} =
  line_def text; said_def (Some w)

(* A text that is no line of numbers is unread. *)
let (not_clean @ total) (text : {t : Digits.text | not (Line_laws.clean 32 t)}) : {u : unit | Words.line text === [117; 110; 114; 101; 97; 100]} =
  Line_laws.says text (Words.line text) 0

(* 1 0 0 0 5 10 4  gives  10 *)
let (a_merge @ total) () : {u : unit | Words.line [49; 32; 48; 32; 48; 32; 48; 32; 53; 32; 49; 48; 32; 52] === [49; 48]} =
  let t6 : Digits.text = [52] in let w6 = [4] in one_last 52;
  let t5 : Digits.text = 49 :: 48 :: 32 :: t6 in let w5 = (10) :: w6 in two 49 48 t6 w6;
  let t4 : Digits.text = 53 :: 32 :: t5 in let w4 = (5) :: w5 in one 53 t5 w5;
  let t3 : Digits.text = 48 :: 32 :: t4 in let w3 = (0) :: w4 in one 48 t4 w4;
  let t2 : Digits.text = 48 :: 32 :: t3 in let w2 = (0) :: w3 in one 48 t3 w3;
  let t1 : Digits.text = 48 :: 32 :: t2 in let w1 = (0) :: w2 in one 48 t2 w2;
  let t0 : Digits.text = 49 :: 32 :: t1 in let w0 = (1) :: w1 in one 49 t1 w1;
  read_def w0;
  let m = { Merge_spec.built = 0; water = 0; bare = 0; plant = 5; usual = 4 } in Merge_spec.merge_def m 10; Merge_spec.merged_def m 10; Merge_spec.first_above_def m; Merge_spec.maps_good_def m; Merge_spec.crop_good_def 10;
  one_number_def (Some 10);
  let c = Merge (m, 10) in answered t0 w0 c; answer_to_def c;
  as_text_def (Numbers [10]);
  joined_def [10];
  Digits.written_def 10Z []; Digits.digits_def 10Z [];
  Digits.digits_def 1Z (48 :: [])

(* 2 2010 0 0 0 5 4 9 9 9 9 9 10  gives  10 *)
let (b_before @ total) () : {u : unit | Words.line [50; 32; 50; 48; 49; 48; 32; 48; 32; 48; 32; 48; 32; 53; 32; 52; 32; 57; 32; 57; 32; 57; 32; 57; 32; 57; 32; 49; 48] === [49; 48]} =
  let t12 : Digits.text = [49; 48] in let w12 = [10] in two_last 49 48;
  let t11 : Digits.text = 57 :: 32 :: t12 in let w11 = (9) :: w12 in one 57 t12 w12;
  let t10 : Digits.text = 57 :: 32 :: t11 in let w10 = (9) :: w11 in one 57 t11 w11;
  let t9 : Digits.text = 57 :: 32 :: t10 in let w9 = (9) :: w10 in one 57 t10 w10;
  let t8 : Digits.text = 57 :: 32 :: t9 in let w8 = (9) :: w9 in one 57 t9 w9;
  let t7 : Digits.text = 57 :: 32 :: t8 in let w7 = (9) :: w8 in one 57 t8 w8;
  let t6 : Digits.text = 52 :: 32 :: t7 in let w6 = (4) :: w7 in one 52 t7 w7;
  let t5 : Digits.text = 53 :: 32 :: t6 in let w5 = (5) :: w6 in one 53 t6 w6;
  let t4 : Digits.text = 48 :: 32 :: t5 in let w4 = (0) :: w5 in one 48 t5 w5;
  let t3 : Digits.text = 48 :: 32 :: t4 in let w3 = (0) :: w4 in one 48 t4 w4;
  let t2 : Digits.text = 48 :: 32 :: t3 in let w2 = (0) :: w3 in one 48 t3 w3;
  let t1 : Digits.text = 50 :: 48 :: 49 :: 48 :: 32 :: t2 in let w1 = (2010) :: w2 in four 50 48 49 48 t2 w2;
  let t0 : Digits.text = 50 :: 32 :: t1 in let w0 = (2) :: w1 in one 50 t1 w1;
  read_def w0;
  let m = { Merge_spec.built = 0; water = 0; bare = 0; plant = 5; usual = 4 } in Merge_spec.merge_def m 10; Merge_spec.merged_def m 10; Merge_spec.first_above_def m; Merge_spec.maps_good_def m; Merge_spec.crop_good_def 10;
  let own = { Merge_spec.built = 9; water = 9; bare = 9; plant = 9; usual = 9 } in Merge_spec.extended_def 2010 m own 10;
  one_number_def (Some 10);
  let c = Extended (2010, m, own, 10) in answered t0 w0 c; answer_to_def c;
  as_text_def (Numbers [10]);
  joined_def [10];
  Digits.written_def 10Z []; Digits.digits_def 10Z [];
  Digits.digits_def 1Z (48 :: [])

(* 2 2010 0 0 0 5 4 1 0 0 0 4 9  gives  9 *)
let (c_before @ total) () : {u : unit | Words.line [50; 32; 50; 48; 49; 48; 32; 48; 32; 48; 32; 48; 32; 53; 32; 52; 32; 49; 32; 48; 32; 48; 32; 48; 32; 52; 32; 57] === [57]} =
  let t12 : Digits.text = [57] in let w12 = [9] in one_last 57;
  let t11 : Digits.text = 52 :: 32 :: t12 in let w11 = (4) :: w12 in one 52 t12 w12;
  let t10 : Digits.text = 48 :: 32 :: t11 in let w10 = (0) :: w11 in one 48 t11 w11;
  let t9 : Digits.text = 48 :: 32 :: t10 in let w9 = (0) :: w10 in one 48 t10 w10;
  let t8 : Digits.text = 48 :: 32 :: t9 in let w8 = (0) :: w9 in one 48 t9 w9;
  let t7 : Digits.text = 49 :: 32 :: t8 in let w7 = (1) :: w8 in one 49 t8 w8;
  let t6 : Digits.text = 52 :: 32 :: t7 in let w6 = (4) :: w7 in one 52 t7 w7;
  let t5 : Digits.text = 53 :: 32 :: t6 in let w5 = (5) :: w6 in one 53 t6 w6;
  let t4 : Digits.text = 48 :: 32 :: t5 in let w4 = (0) :: w5 in one 48 t5 w5;
  let t3 : Digits.text = 48 :: 32 :: t4 in let w3 = (0) :: w4 in one 48 t4 w4;
  let t2 : Digits.text = 48 :: 32 :: t3 in let w2 = (0) :: w3 in one 48 t3 w3;
  let t1 : Digits.text = 50 :: 48 :: 49 :: 48 :: 32 :: t2 in let w1 = (2010) :: w2 in four 50 48 49 48 t2 w2;
  let t0 : Digits.text = 50 :: 32 :: t1 in let w0 = (2) :: w1 in one 50 t1 w1;
  read_def w0;
  let m = { Merge_spec.built = 0; water = 0; bare = 0; plant = 5; usual = 4 } in Merge_spec.merge_def m 9; Merge_spec.merged_def m 9; Merge_spec.first_above_def m; Merge_spec.maps_good_def m; Merge_spec.crop_good_def 9;
  let own = { Merge_spec.built = 1; water = 0; bare = 0; plant = 0; usual = 4 } in Merge_spec.extended_def 2010 m own 9;
  one_number_def (Some 9);
  let c = Extended (2010, m, own, 9) in answered t0 w0 c; answer_to_def c;
  as_text_def (Numbers [9]);
  joined_def [9];
  Digits.written_def 9Z []; Digits.digits_def 9Z []

(* 2 2017 0 0 0 5 4 1 0 0 0 4 9  gives  1 *)
let (d_from_2017 @ total) () : {u : unit | Words.line [50; 32; 50; 48; 49; 55; 32; 48; 32; 48; 32; 48; 32; 53; 32; 52; 32; 49; 32; 48; 32; 48; 32; 48; 32; 52; 32; 57] === [49]} =
  let t12 : Digits.text = [57] in let w12 = [9] in one_last 57;
  let t11 : Digits.text = 52 :: 32 :: t12 in let w11 = (4) :: w12 in one 52 t12 w12;
  let t10 : Digits.text = 48 :: 32 :: t11 in let w10 = (0) :: w11 in one 48 t11 w11;
  let t9 : Digits.text = 48 :: 32 :: t10 in let w9 = (0) :: w10 in one 48 t10 w10;
  let t8 : Digits.text = 48 :: 32 :: t9 in let w8 = (0) :: w9 in one 48 t9 w9;
  let t7 : Digits.text = 49 :: 32 :: t8 in let w7 = (1) :: w8 in one 49 t8 w8;
  let t6 : Digits.text = 52 :: 32 :: t7 in let w6 = (4) :: w7 in one 52 t7 w7;
  let t5 : Digits.text = 53 :: 32 :: t6 in let w5 = (5) :: w6 in one 53 t6 w6;
  let t4 : Digits.text = 48 :: 32 :: t5 in let w4 = (0) :: w5 in one 48 t5 w5;
  let t3 : Digits.text = 48 :: 32 :: t4 in let w3 = (0) :: w4 in one 48 t4 w4;
  let t2 : Digits.text = 48 :: 32 :: t3 in let w2 = (0) :: w3 in one 48 t3 w3;
  let t1 : Digits.text = 50 :: 48 :: 49 :: 55 :: 32 :: t2 in let w1 = (2017) :: w2 in four 50 48 49 55 t2 w2;
  let t0 : Digits.text = 50 :: 32 :: t1 in let w0 = (2) :: w1 in one 50 t1 w1;
  read_def w0;
  let m = { Merge_spec.built = 1; water = 0; bare = 0; plant = 0; usual = 4 } in Merge_spec.merge_def m 9; Merge_spec.merged_def m 9; Merge_spec.first_above_def m; Merge_spec.maps_good_def m; Merge_spec.crop_good_def 9;
  let before = { Merge_spec.built = 0; water = 0; bare = 0; plant = 5; usual = 4 } in Merge_spec.extended_def 2017 before m 9;
  one_number_def (Some 1);
  let c = Extended (2017, before, m, 9) in answered t0 w0 c; answer_to_def c;
  as_text_def (Numbers [1]);
  joined_def [1];
  Digits.written_def 1Z []; Digits.digits_def 1Z []

(* 3 5 5 8 -1  gives  0 *)
let (e_old @ total) () : {u : unit | Words.line [51; 32; 53; 32; 53; 32; 56; 32; 45; 49] === [48]} =
  let t4 : Digits.text = [45; 49] in let w4 = [-1] in minus_last 49;
  let t3 : Digits.text = 56 :: 32 :: t4 in let w3 = (8) :: w4 in one 56 t4 w4;
  let t2 : Digits.text = 53 :: 32 :: t3 in let w2 = (5) :: w3 in one 53 t3 w3;
  let t1 : Digits.text = 53 :: 32 :: t2 in let w1 = (5) :: w2 in one 53 t2 w2;
  let t0 : Digits.text = 51 :: 32 :: t1 in let w0 = (3) :: w1 in one 51 t1 w1;
  read_def w0;
  let l = [5; 5; 8] in let l1 = [5; 8] in let l2 = [8] in
  Plain.has_length_def l 3; Plain.has_length_def l1 2; Plain.has_length_def l2 1; Plain.has_length_def [] 0; zeros ();
  Words_laws.filled_item zeros_3 0 l 3 0; Words_laws.filled_item zeros_3 0 l 3 1; Words_laws.filled_item zeros_3 0 l 3 2;
  Plain.nth_def l 0; Plain.nth_def l 1; Plain.nth_def l 2; Plain.nth_def l1 0; Plain.nth_def l1 1; Plain.nth_def l2 0;
  let last = filled zeros_3 0 l in Merge.three_say_def 5 5 8 (-1) 0; Edges_three.old_is last (-1) 0;
  one_number_def (Some 0);
  let c = Old (last, -1) in answered t0 w0 c; answer_to_def c;
  as_text_def (Numbers [0]);
  joined_def [0];
  Digits.written_def 0Z []; Digits.digits_def 0Z []

(* 3 5 5 8 11  gives  11 *)
let (f_old @ total) () : {u : unit | Words.line [51; 32; 53; 32; 53; 32; 56; 32; 49; 49] === [49; 49]} =
  let t4 : Digits.text = [49; 49] in let w4 = [11] in two_last 49 49;
  let t3 : Digits.text = 56 :: 32 :: t4 in let w3 = (8) :: w4 in one 56 t4 w4;
  let t2 : Digits.text = 53 :: 32 :: t3 in let w2 = (5) :: w3 in one 53 t3 w3;
  let t1 : Digits.text = 53 :: 32 :: t2 in let w1 = (5) :: w2 in one 53 t2 w2;
  let t0 : Digits.text = 51 :: 32 :: t1 in let w0 = (3) :: w1 in one 51 t1 w1;
  read_def w0;
  let l = [5; 5; 8] in let l1 = [5; 8] in let l2 = [8] in
  Plain.has_length_def l 3; Plain.has_length_def l1 2; Plain.has_length_def l2 1; Plain.has_length_def [] 0; zeros ();
  Words_laws.filled_item zeros_3 0 l 3 0; Words_laws.filled_item zeros_3 0 l 3 1; Words_laws.filled_item zeros_3 0 l 3 2;
  Plain.nth_def l 0; Plain.nth_def l 1; Plain.nth_def l 2; Plain.nth_def l1 0; Plain.nth_def l1 1; Plain.nth_def l2 0;
  let last = filled zeros_3 0 l in Merge.three_say_def 5 5 8 (11) 11; Edges_three.old_is last (11) 11;
  one_number_def (Some 11);
  let c = Old (last, 11) in answered t0 w0 c; answer_to_def c;
  as_text_def (Numbers [11]);
  joined_def [11];
  Digits.written_def 11Z []; Digits.digits_def 11Z [];
  Digits.digits_def 1Z (49 :: [])

(* 4 1 0 0 7 8 8 12 8 8 8 8 7 9 10 11 8 9 10 11  gives  8 8 11 8 8 8 8 *)
let (g_third @ total) () : {u : unit | Words.line [52; 32; 49; 32; 48; 32; 48; 32; 55; 32; 56; 32; 56; 32; 49; 50; 32; 56; 32; 56; 32; 56; 32; 56; 32; 55; 32; 57; 32; 49; 48; 32; 49; 49; 32; 56; 32; 57; 32; 49; 48; 32; 49; 49] === [56; 32; 56; 32; 49; 49; 32; 56; 32; 56; 32; 56; 32; 56]} =
  let t19 : Digits.text = [49; 49] in let w19 = [11] in two_last 49 49;
  let t18 : Digits.text = 49 :: 48 :: 32 :: t19 in let w18 = (10) :: w19 in two 49 48 t19 w19;
  let t17 : Digits.text = 57 :: 32 :: t18 in let w17 = (9) :: w18 in one 57 t18 w18;
  let t16 : Digits.text = 56 :: 32 :: t17 in let w16 = (8) :: w17 in one 56 t17 w17;
  let t15 : Digits.text = 49 :: 49 :: 32 :: t16 in let w15 = (11) :: w16 in two 49 49 t16 w16;
  let t14 : Digits.text = 49 :: 48 :: 32 :: t15 in let w14 = (10) :: w15 in two 49 48 t15 w15;
  let t13 : Digits.text = 57 :: 32 :: t14 in let w13 = (9) :: w14 in one 57 t14 w14;
  let t12 : Digits.text = 55 :: 32 :: t13 in let w12 = (7) :: w13 in one 55 t13 w13;
  let t11 : Digits.text = 56 :: 32 :: t12 in let w11 = (8) :: w12 in one 56 t12 w12;
  let t10 : Digits.text = 56 :: 32 :: t11 in let w10 = (8) :: w11 in one 56 t11 w11;
  let t9 : Digits.text = 56 :: 32 :: t10 in let w9 = (8) :: w10 in one 56 t10 w10;
  let t8 : Digits.text = 56 :: 32 :: t9 in let w8 = (8) :: w9 in one 56 t9 w9;
  let t7 : Digits.text = 49 :: 50 :: 32 :: t8 in let w7 = (12) :: w8 in two 49 50 t8 w8;
  let t6 : Digits.text = 56 :: 32 :: t7 in let w6 = (8) :: w7 in one 56 t7 w7;
  let t5 : Digits.text = 56 :: 32 :: t6 in let w5 = (8) :: w6 in one 56 t6 w6;
  let t4 : Digits.text = 55 :: 32 :: t5 in let w4 = (7) :: w5 in one 55 t5 w5;
  let t3 : Digits.text = 48 :: 32 :: t4 in let w3 = (0) :: w4 in one 48 t4 w4;
  let t2 : Digits.text = 48 :: 32 :: t3 in let w2 = (0) :: w3 in one 48 t3 w3;
  let t1 : Digits.text = 49 :: 32 :: t2 in let w1 = (1) :: w2 in one 49 t2 w2;
  let t0 : Digits.text = 52 :: 32 :: t1 in let w0 = (4) :: w1 in one 52 t1 w1;
  read_def w0;
  history_in_def w4; list_in_def w4;
  take_def w5 7;
  take_def w6 6;
  take_def w7 5;
  take_def w8 4;
  take_def w9 3;
  take_def w10 2;
  take_def w11 1;
  take_def w12 0;
  list_in_def w12;
  take_def w13 7;
  take_def w14 6;
  take_def w15 5;
  take_def w16 4;
  take_def w17 3;
  take_def w18 2;
  take_def w19 1;
  take_def [] 0;
  let h = { y = [8; 8; 12; 8; 8; 8; 8]; crop = [9; 10; 11; 8; 9; 10; 11] } in
  let g = { Three_spec.third = 1; wet = 0; town = 0 } in Edges_three.ex_22_d ();
  let c = Version_3 (g, h) in answered t0 w0 c; answer_to_def c;
  as_text_def (Numbers [8; 8; 11; 8; 8; 8; 8]);
  joined_def [8; 8; 11; 8; 8; 8; 8];
  Digits.written_def 8Z (32 :: joined [8; 11; 8; 8; 8; 8]); Digits.digits_def 8Z (32 :: joined [8; 11; 8; 8; 8; 8]);
  joined_def [8; 11; 8; 8; 8; 8];
  Digits.written_def 8Z (32 :: joined [11; 8; 8; 8; 8]); Digits.digits_def 8Z (32 :: joined [11; 8; 8; 8; 8]);
  joined_def [11; 8; 8; 8; 8];
  Digits.written_def 11Z (32 :: joined [8; 8; 8; 8]); Digits.digits_def 11Z (32 :: joined [8; 8; 8; 8]);
  Digits.digits_def 1Z (49 :: (32 :: joined [8; 8; 8; 8]));
  joined_def [8; 8; 8; 8];
  Digits.written_def 8Z (32 :: joined [8; 8; 8]); Digits.digits_def 8Z (32 :: joined [8; 8; 8]);
  joined_def [8; 8; 8];
  Digits.written_def 8Z (32 :: joined [8; 8]); Digits.digits_def 8Z (32 :: joined [8; 8]);
  joined_def [8; 8];
  Digits.written_def 8Z (32 :: joined [8]); Digits.digits_def 8Z (32 :: joined [8]);
  joined_def [8];
  Digits.written_def 8Z []; Digits.digits_def 8Z []

(* 4 0 0 0 3 8 13 8 3 0 0 0  gives  refused *)
let (h_refused @ total) () : {u : unit | Words.line [52; 32; 48; 32; 48; 32; 48; 32; 51; 32; 56; 32; 49; 51; 32; 56; 32; 51; 32; 48; 32; 48; 32; 48] === [114; 101; 102; 117; 115; 101; 100]} =
  let t11 : Digits.text = [48] in let w11 = [0] in one_last 48;
  let t10 : Digits.text = 48 :: 32 :: t11 in let w10 = (0) :: w11 in one 48 t11 w11;
  let t9 : Digits.text = 48 :: 32 :: t10 in let w9 = (0) :: w10 in one 48 t10 w10;
  let t8 : Digits.text = 51 :: 32 :: t9 in let w8 = (3) :: w9 in one 51 t9 w9;
  let t7 : Digits.text = 56 :: 32 :: t8 in let w7 = (8) :: w8 in one 56 t8 w8;
  let t6 : Digits.text = 49 :: 51 :: 32 :: t7 in let w6 = (13) :: w7 in two 49 51 t7 w7;
  let t5 : Digits.text = 56 :: 32 :: t6 in let w5 = (8) :: w6 in one 56 t6 w6;
  let t4 : Digits.text = 51 :: 32 :: t5 in let w4 = (3) :: w5 in one 51 t5 w5;
  let t3 : Digits.text = 48 :: 32 :: t4 in let w3 = (0) :: w4 in one 48 t4 w4;
  let t2 : Digits.text = 48 :: 32 :: t3 in let w2 = (0) :: w3 in one 48 t3 w3;
  let t1 : Digits.text = 48 :: 32 :: t2 in let w1 = (0) :: w2 in one 48 t2 w2;
  let t0 : Digits.text = 52 :: 32 :: t1 in let w0 = (4) :: w1 in one 52 t1 w1;
  read_def w0;
  history_in_def w4; list_in_def w4;
  take_def w5 3;
  take_def w6 2;
  take_def w7 1;
  take_def w8 0;
  list_in_def w8;
  take_def w9 3;
  take_def w10 2;
  take_def w11 1;
  take_def [] 0;
  let h = { y = [8; 13; 8]; crop = [0; 0; 0] } in
  let g = { Three_spec.third = 0; wet = 0; town = 0 } in Three_spec.answer_3_def g h; Three_spec.history_3_good_def h; Three_spec.classes_3_good_def [8; 13; 8]; Three_spec.classes_3_good_def [13; 8];
  let c = Version_3 (g, h) in answered t0 w0 c; answer_to_def c;
  as_text_def Refused

(* 1 0 0 0 5 10.4  gives  unread *)
let (i_point @ total) () : {u : unit | Words.line [49; 32; 48; 32; 48; 32; 48; 32; 53; 32; 49; 48; 46; 52] === [117; 110; 114; 101; 97; 100]} =
  Line_laws.clean_def 32 [49; 32; 48; 32; 48; 32; 48; 32; 53; 32; 49; 48; 46; 52];
  Line_laws.clean_def 49 [32; 48; 32; 48; 32; 48; 32; 53; 32; 49; 48; 46; 52];
  Line_laws.clean_def 32 [48; 32; 48; 32; 48; 32; 53; 32; 49; 48; 46; 52];
  Line_laws.clean_def 48 [32; 48; 32; 48; 32; 53; 32; 49; 48; 46; 52];
  Line_laws.clean_def 32 [48; 32; 48; 32; 53; 32; 49; 48; 46; 52];
  Line_laws.clean_def 48 [32; 48; 32; 53; 32; 49; 48; 46; 52];
  Line_laws.clean_def 32 [48; 32; 53; 32; 49; 48; 46; 52];
  Line_laws.clean_def 48 [32; 53; 32; 49; 48; 46; 52];
  Line_laws.clean_def 32 [53; 32; 49; 48; 46; 52];
  Line_laws.clean_def 53 [32; 49; 48; 46; 52];
  Line_laws.clean_def 32 [49; 48; 46; 52];
  Line_laws.clean_def 49 [48; 46; 52];
  Line_laws.clean_def 48 [46; 52];
  not_clean [49; 32; 48; 32; 48; 32; 48; 32; 53; 32; 49; 48; 46; 52]

(* 1 1 0 0 0 8 0 # 3 abc  gives  unread *)
let (j_sign @ total) () : {u : unit | Words.line [49; 32; 49; 32; 48; 32; 48; 32; 48; 32; 56; 32; 48; 32; 35; 32; 51; 32; 97; 98; 99] === [117; 110; 114; 101; 97; 100]} =
  Line_laws.clean_def 32 [49; 32; 49; 32; 48; 32; 48; 32; 48; 32; 56; 32; 48; 32; 35; 32; 51; 32; 97; 98; 99];
  Line_laws.clean_def 49 [32; 49; 32; 48; 32; 48; 32; 48; 32; 56; 32; 48; 32; 35; 32; 51; 32; 97; 98; 99];
  Line_laws.clean_def 32 [49; 32; 48; 32; 48; 32; 48; 32; 56; 32; 48; 32; 35; 32; 51; 32; 97; 98; 99];
  Line_laws.clean_def 49 [32; 48; 32; 48; 32; 48; 32; 56; 32; 48; 32; 35; 32; 51; 32; 97; 98; 99];
  Line_laws.clean_def 32 [48; 32; 48; 32; 48; 32; 56; 32; 48; 32; 35; 32; 51; 32; 97; 98; 99];
  Line_laws.clean_def 48 [32; 48; 32; 48; 32; 56; 32; 48; 32; 35; 32; 51; 32; 97; 98; 99];
  Line_laws.clean_def 32 [48; 32; 48; 32; 56; 32; 48; 32; 35; 32; 51; 32; 97; 98; 99];
  Line_laws.clean_def 48 [32; 48; 32; 56; 32; 48; 32; 35; 32; 51; 32; 97; 98; 99];
  Line_laws.clean_def 32 [48; 32; 56; 32; 48; 32; 35; 32; 51; 32; 97; 98; 99];
  Line_laws.clean_def 48 [32; 56; 32; 48; 32; 35; 32; 51; 32; 97; 98; 99];
  Line_laws.clean_def 32 [56; 32; 48; 32; 35; 32; 51; 32; 97; 98; 99];
  Line_laws.clean_def 56 [32; 48; 32; 35; 32; 51; 32; 97; 98; 99];
  Line_laws.clean_def 32 [48; 32; 35; 32; 51; 32; 97; 98; 99];
  Line_laws.clean_def 48 [32; 35; 32; 51; 32; 97; 98; 99];
  Line_laws.clean_def 32 [35; 32; 51; 32; 97; 98; 99];
  not_clean [49; 32; 49; 32; 48; 32; 48; 32; 48; 32; 56; 32; 48; 32; 35; 32; 51; 32; 97; 98; 99]

(* 1 1 0 0 0 - 8 0  gives  unread *)
let (k_minus @ total) () : {u : unit | Words.line [49; 32; 49; 32; 48; 32; 48; 32; 48; 32; 45; 32; 56; 32; 48] === [117; 110; 114; 101; 97; 100]} =
  Line_laws.clean_def 32 [49; 32; 49; 32; 48; 32; 48; 32; 48; 32; 45; 32; 56; 32; 48];
  Line_laws.clean_def 49 [32; 49; 32; 48; 32; 48; 32; 48; 32; 45; 32; 56; 32; 48];
  Line_laws.clean_def 32 [49; 32; 48; 32; 48; 32; 48; 32; 45; 32; 56; 32; 48];
  Line_laws.clean_def 49 [32; 48; 32; 48; 32; 48; 32; 45; 32; 56; 32; 48];
  Line_laws.clean_def 32 [48; 32; 48; 32; 48; 32; 45; 32; 56; 32; 48];
  Line_laws.clean_def 48 [32; 48; 32; 48; 32; 45; 32; 56; 32; 48];
  Line_laws.clean_def 32 [48; 32; 48; 32; 45; 32; 56; 32; 48];
  Line_laws.clean_def 48 [32; 48; 32; 45; 32; 56; 32; 48];
  Line_laws.clean_def 32 [48; 32; 45; 32; 56; 32; 48];
  Line_laws.clean_def 48 [32; 45; 32; 56; 32; 48];
  Line_laws.clean_def 32 [45; 32; 56; 32; 48];
  Line_laws.clean_def 45 [32; 56; 32; 48];
  Line_laws.clean_def 32 [56; 32; 48];
  Line_laws.clean_def 56 [32; 48];
  Line_laws.clean_def 32 [48];
  Line_laws.clean_def 48 [];
  not_clean [49; 32; 49; 32; 48; 32; 48; 32; 48; 32; 45; 32; 56; 32; 48]

(* An empty line. *)
let (l_none @ total) () : {u : unit | Words.line [] === [117; 110; 114; 101; 97; 100]} =
  Digits.numbers_def Digits.Between []; all_numbers_def Digits.End; line_def []; said_def (Some []); read_def []; as_text_def Unread

(* {1 Lines of part C} *)

(* The table in the characters of a line, and its numbers in front of others. *)
let[@def transparent] table_text (rest : Digits.text) : Digits.text = 48 :: 32 :: 48 :: 32 :: 48 :: 32 :: 49 :: 32 :: 49 :: 32 :: 49 :: 32 :: 49 :: 32 :: 48 :: 32 :: 48 :: 32 :: 49 :: 32 :: 48 :: 32 :: 48 :: 32 :: 48 :: 32 :: 48 :: 32 :: 49 :: 32 :: 49 :: 32 :: 48 :: 32 :: 49 :: 32 :: 49 :: 32 :: 49 :: 32 :: 49 :: 32 :: 49 :: 32 :: 48 :: 32 :: 49 :: 32 :: 48 :: 32 :: 49 :: 32 :: 49 :: 32 :: 49 :: 32 :: 49 :: 32 :: 48 :: 32 :: 49 :: 32 :: 49 :: 32 :: 48 :: 32 :: 49 :: 32 :: 49 :: 32 :: 48 :: 32 :: 48 :: 32 :: 49 :: 32 :: 49 :: 32 :: 49 :: 32 :: 48 :: 32 :: 49 :: 32 :: 49 :: 32 :: 48 :: 32 :: 49 :: 32 :: 49 :: 32 :: 49 :: 32 :: 49 :: 32 :: 48 :: 32 :: rest
let[@def transparent] table_then (w : int list) : int list = 0 :: 0 :: 0 :: 1 :: 1 :: 1 :: 1 :: 0 :: 0 :: 1 :: 0 :: 0 :: 0 :: 0 :: 1 :: 1 :: 0 :: 1 :: 1 :: 1 :: 1 :: 1 :: 0 :: 1 :: 0 :: 1 :: 1 :: 1 :: 1 :: 0 :: 1 :: 1 :: 0 :: 1 :: 1 :: 0 :: 0 :: 1 :: 1 :: 1 :: 0 :: 1 :: 1 :: 0 :: 1 :: 1 :: 1 :: 1 :: 0 :: w

let (table_read @ total) (rest : Digits.text) (w : {w : int list | all_numbers (Digits.numbers Digits.Between rest) === Some w}) :
    {u : unit | all_numbers (Digits.numbers Digits.Between (table_text rest)) === Some (table_then w)} =
  let t48 : Digits.text = 48 :: 32 :: rest in let w48 = 0 :: w in one 48 rest w;
  let t47 : Digits.text = 49 :: 32 :: t48 in let w47 = 1 :: w48 in one 49 t48 w48;
  let t46 : Digits.text = 49 :: 32 :: t47 in let w46 = 1 :: w47 in one 49 t47 w47;
  let t45 : Digits.text = 49 :: 32 :: t46 in let w45 = 1 :: w46 in one 49 t46 w46;
  let t44 : Digits.text = 49 :: 32 :: t45 in let w44 = 1 :: w45 in one 49 t45 w45;
  let t43 : Digits.text = 48 :: 32 :: t44 in let w43 = 0 :: w44 in one 48 t44 w44;
  let t42 : Digits.text = 49 :: 32 :: t43 in let w42 = 1 :: w43 in one 49 t43 w43;
  let t41 : Digits.text = 49 :: 32 :: t42 in let w41 = 1 :: w42 in one 49 t42 w42;
  let t40 : Digits.text = 48 :: 32 :: t41 in let w40 = 0 :: w41 in one 48 t41 w41;
  let t39 : Digits.text = 49 :: 32 :: t40 in let w39 = 1 :: w40 in one 49 t40 w40;
  let t38 : Digits.text = 49 :: 32 :: t39 in let w38 = 1 :: w39 in one 49 t39 w39;
  let t37 : Digits.text = 49 :: 32 :: t38 in let w37 = 1 :: w38 in one 49 t38 w38;
  let t36 : Digits.text = 48 :: 32 :: t37 in let w36 = 0 :: w37 in one 48 t37 w37;
  let t35 : Digits.text = 48 :: 32 :: t36 in let w35 = 0 :: w36 in one 48 t36 w36;
  let t34 : Digits.text = 49 :: 32 :: t35 in let w34 = 1 :: w35 in one 49 t35 w35;
  let t33 : Digits.text = 49 :: 32 :: t34 in let w33 = 1 :: w34 in one 49 t34 w34;
  let t32 : Digits.text = 48 :: 32 :: t33 in let w32 = 0 :: w33 in one 48 t33 w33;
  let t31 : Digits.text = 49 :: 32 :: t32 in let w31 = 1 :: w32 in one 49 t32 w32;
  let t30 : Digits.text = 49 :: 32 :: t31 in let w30 = 1 :: w31 in one 49 t31 w31;
  let t29 : Digits.text = 48 :: 32 :: t30 in let w29 = 0 :: w30 in one 48 t30 w30;
  let t28 : Digits.text = 49 :: 32 :: t29 in let w28 = 1 :: w29 in one 49 t29 w29;
  let t27 : Digits.text = 49 :: 32 :: t28 in let w27 = 1 :: w28 in one 49 t28 w28;
  let t26 : Digits.text = 49 :: 32 :: t27 in let w26 = 1 :: w27 in one 49 t27 w27;
  let t25 : Digits.text = 49 :: 32 :: t26 in let w25 = 1 :: w26 in one 49 t26 w26;
  let t24 : Digits.text = 48 :: 32 :: t25 in let w24 = 0 :: w25 in one 48 t25 w25;
  let t23 : Digits.text = 49 :: 32 :: t24 in let w23 = 1 :: w24 in one 49 t24 w24;
  let t22 : Digits.text = 48 :: 32 :: t23 in let w22 = 0 :: w23 in one 48 t23 w23;
  let t21 : Digits.text = 49 :: 32 :: t22 in let w21 = 1 :: w22 in one 49 t22 w22;
  let t20 : Digits.text = 49 :: 32 :: t21 in let w20 = 1 :: w21 in one 49 t21 w21;
  let t19 : Digits.text = 49 :: 32 :: t20 in let w19 = 1 :: w20 in one 49 t20 w20;
  let t18 : Digits.text = 49 :: 32 :: t19 in let w18 = 1 :: w19 in one 49 t19 w19;
  let t17 : Digits.text = 49 :: 32 :: t18 in let w17 = 1 :: w18 in one 49 t18 w18;
  let t16 : Digits.text = 48 :: 32 :: t17 in let w16 = 0 :: w17 in one 48 t17 w17;
  let t15 : Digits.text = 49 :: 32 :: t16 in let w15 = 1 :: w16 in one 49 t16 w16;
  let t14 : Digits.text = 49 :: 32 :: t15 in let w14 = 1 :: w15 in one 49 t15 w15;
  let t13 : Digits.text = 48 :: 32 :: t14 in let w13 = 0 :: w14 in one 48 t14 w14;
  let t12 : Digits.text = 48 :: 32 :: t13 in let w12 = 0 :: w13 in one 48 t13 w13;
  let t11 : Digits.text = 48 :: 32 :: t12 in let w11 = 0 :: w12 in one 48 t12 w12;
  let t10 : Digits.text = 48 :: 32 :: t11 in let w10 = 0 :: w11 in one 48 t11 w11;
  let t9 : Digits.text = 49 :: 32 :: t10 in let w9 = 1 :: w10 in one 49 t10 w10;
  let t8 : Digits.text = 48 :: 32 :: t9 in let w8 = 0 :: w9 in one 48 t9 w9;
  let t7 : Digits.text = 48 :: 32 :: t8 in let w7 = 0 :: w8 in one 48 t8 w8;
  let t6 : Digits.text = 49 :: 32 :: t7 in let w6 = 1 :: w7 in one 49 t7 w7;
  let t5 : Digits.text = 49 :: 32 :: t6 in let w5 = 1 :: w6 in one 49 t6 w6;
  let t4 : Digits.text = 49 :: 32 :: t5 in let w4 = 1 :: w5 in one 49 t5 w5;
  let t3 : Digits.text = 49 :: 32 :: t4 in let w3 = 1 :: w4 in one 49 t4 w4;
  let t2 : Digits.text = 48 :: 32 :: t3 in let w2 = 0 :: w3 in one 48 t3 w3;
  let t1 : Digits.text = 48 :: 32 :: t2 in let w1 = 0 :: w2 in one 48 t2 w2;
  one 48 t1 w1

let (table_first @ total) (w : int list) : {u : unit | append [0; 0; 0; 1; 1; 1; 1; 0; 0; 1; 0; 0; 0; 0; 1; 1; 0; 1; 1; 1; 1; 1; 0; 1; 0; 1; 1; 1; 1; 0; 1; 1; 0; 1; 1; 0; 0; 1; 1; 1; 0; 1; 1; 0; 1; 1; 1; 1; 0] w === table_then w} =
  append_def [0; 0; 0; 1; 1; 1; 1; 0; 0; 1; 0; 0; 0; 0; 1; 1; 0; 1; 1; 1; 1; 1; 0; 1; 0; 1; 1; 1; 1; 0; 1; 1; 0; 1; 1; 0; 0; 1; 1; 1; 0; 1; 1; 0; 1; 1; 1; 1; 0] w; append_def [0; 0; 1; 1; 1; 1; 0; 0; 1; 0; 0; 0; 0; 1; 1; 0; 1; 1; 1; 1; 1; 0; 1; 0; 1; 1; 1; 1; 0; 1; 1; 0; 1; 1; 0; 0; 1; 1; 1; 0; 1; 1; 0; 1; 1; 1; 1; 0] w; append_def [0; 1; 1; 1; 1; 0; 0; 1; 0; 0; 0; 0; 1; 1; 0; 1; 1; 1; 1; 1; 0; 1; 0; 1; 1; 1; 1; 0; 1; 1; 0; 1; 1; 0; 0; 1; 1; 1; 0; 1; 1; 0; 1; 1; 1; 1; 0] w; append_def [1; 1; 1; 1; 0; 0; 1; 0; 0; 0; 0; 1; 1; 0; 1; 1; 1; 1; 1; 0; 1; 0; 1; 1; 1; 1; 0; 1; 1; 0; 1; 1; 0; 0; 1; 1; 1; 0; 1; 1; 0; 1; 1; 1; 1; 0] w; append_def [1; 1; 1; 0; 0; 1; 0; 0; 0; 0; 1; 1; 0; 1; 1; 1; 1; 1; 0; 1; 0; 1; 1; 1; 1; 0; 1; 1; 0; 1; 1; 0; 0; 1; 1; 1; 0; 1; 1; 0; 1; 1; 1; 1; 0] w; append_def [1; 1; 0; 0; 1; 0; 0; 0; 0; 1; 1; 0; 1; 1; 1; 1; 1; 0; 1; 0; 1; 1; 1; 1; 0; 1; 1; 0; 1; 1; 0; 0; 1; 1; 1; 0; 1; 1; 0; 1; 1; 1; 1; 0] w; append_def [1; 0; 0; 1; 0; 0; 0; 0; 1; 1; 0; 1; 1; 1; 1; 1; 0; 1; 0; 1; 1; 1; 1; 0; 1; 1; 0; 1; 1; 0; 0; 1; 1; 1; 0; 1; 1; 0; 1; 1; 1; 1; 0] w; append_def [0; 0; 1; 0; 0; 0; 0; 1; 1; 0; 1; 1; 1; 1; 1; 0; 1; 0; 1; 1; 1; 1; 0; 1; 1; 0; 1; 1; 0; 0; 1; 1; 1; 0; 1; 1; 0; 1; 1; 1; 1; 0] w; append_def [0; 1; 0; 0; 0; 0; 1; 1; 0; 1; 1; 1; 1; 1; 0; 1; 0; 1; 1; 1; 1; 0; 1; 1; 0; 1; 1; 0; 0; 1; 1; 1; 0; 1; 1; 0; 1; 1; 1; 1; 0] w; append_def [1; 0; 0; 0; 0; 1; 1; 0; 1; 1; 1; 1; 1; 0; 1; 0; 1; 1; 1; 1; 0; 1; 1; 0; 1; 1; 0; 0; 1; 1; 1; 0; 1; 1; 0; 1; 1; 1; 1; 0] w; append_def [0; 0; 0; 0; 1; 1; 0; 1; 1; 1; 1; 1; 0; 1; 0; 1; 1; 1; 1; 0; 1; 1; 0; 1; 1; 0; 0; 1; 1; 1; 0; 1; 1; 0; 1; 1; 1; 1; 0] w; append_def [0; 0; 0; 1; 1; 0; 1; 1; 1; 1; 1; 0; 1; 0; 1; 1; 1; 1; 0; 1; 1; 0; 1; 1; 0; 0; 1; 1; 1; 0; 1; 1; 0; 1; 1; 1; 1; 0] w; append_def [0; 0; 1; 1; 0; 1; 1; 1; 1; 1; 0; 1; 0; 1; 1; 1; 1; 0; 1; 1; 0; 1; 1; 0; 0; 1; 1; 1; 0; 1; 1; 0; 1; 1; 1; 1; 0] w; append_def [0; 1; 1; 0; 1; 1; 1; 1; 1; 0; 1; 0; 1; 1; 1; 1; 0; 1; 1; 0; 1; 1; 0; 0; 1; 1; 1; 0; 1; 1; 0; 1; 1; 1; 1; 0] w; append_def [1; 1; 0; 1; 1; 1; 1; 1; 0; 1; 0; 1; 1; 1; 1; 0; 1; 1; 0; 1; 1; 0; 0; 1; 1; 1; 0; 1; 1; 0; 1; 1; 1; 1; 0] w; append_def [1; 0; 1; 1; 1; 1; 1; 0; 1; 0; 1; 1; 1; 1; 0; 1; 1; 0; 1; 1; 0; 0; 1; 1; 1; 0; 1; 1; 0; 1; 1; 1; 1; 0] w; append_def [0; 1; 1; 1; 1; 1; 0; 1; 0; 1; 1; 1; 1; 0; 1; 1; 0; 1; 1; 0; 0; 1; 1; 1; 0; 1; 1; 0; 1; 1; 1; 1; 0] w; append_def [1; 1; 1; 1; 1; 0; 1; 0; 1; 1; 1; 1; 0; 1; 1; 0; 1; 1; 0; 0; 1; 1; 1; 0; 1; 1; 0; 1; 1; 1; 1; 0] w; append_def [1; 1; 1; 1; 0; 1; 0; 1; 1; 1; 1; 0; 1; 1; 0; 1; 1; 0; 0; 1; 1; 1; 0; 1; 1; 0; 1; 1; 1; 1; 0] w; append_def [1; 1; 1; 0; 1; 0; 1; 1; 1; 1; 0; 1; 1; 0; 1; 1; 0; 0; 1; 1; 1; 0; 1; 1; 0; 1; 1; 1; 1; 0] w; append_def [1; 1; 0; 1; 0; 1; 1; 1; 1; 0; 1; 1; 0; 1; 1; 0; 0; 1; 1; 1; 0; 1; 1; 0; 1; 1; 1; 1; 0] w; append_def [1; 0; 1; 0; 1; 1; 1; 1; 0; 1; 1; 0; 1; 1; 0; 0; 1; 1; 1; 0; 1; 1; 0; 1; 1; 1; 1; 0] w; append_def [0; 1; 0; 1; 1; 1; 1; 0; 1; 1; 0; 1; 1; 0; 0; 1; 1; 1; 0; 1; 1; 0; 1; 1; 1; 1; 0] w; append_def [1; 0; 1; 1; 1; 1; 0; 1; 1; 0; 1; 1; 0; 0; 1; 1; 1; 0; 1; 1; 0; 1; 1; 1; 1; 0] w; append_def [0; 1; 1; 1; 1; 0; 1; 1; 0; 1; 1; 0; 0; 1; 1; 1; 0; 1; 1; 0; 1; 1; 1; 1; 0] w; append_def [1; 1; 1; 1; 0; 1; 1; 0; 1; 1; 0; 0; 1; 1; 1; 0; 1; 1; 0; 1; 1; 1; 1; 0] w; append_def [1; 1; 1; 0; 1; 1; 0; 1; 1; 0; 0; 1; 1; 1; 0; 1; 1; 0; 1; 1; 1; 1; 0] w; append_def [1; 1; 0; 1; 1; 0; 1; 1; 0; 0; 1; 1; 1; 0; 1; 1; 0; 1; 1; 1; 1; 0] w; append_def [1; 0; 1; 1; 0; 1; 1; 0; 0; 1; 1; 1; 0; 1; 1; 0; 1; 1; 1; 1; 0] w; append_def [0; 1; 1; 0; 1; 1; 0; 0; 1; 1; 1; 0; 1; 1; 0; 1; 1; 1; 1; 0] w; append_def [1; 1; 0; 1; 1; 0; 0; 1; 1; 1; 0; 1; 1; 0; 1; 1; 1; 1; 0] w; append_def [1; 0; 1; 1; 0; 0; 1; 1; 1; 0; 1; 1; 0; 1; 1; 1; 1; 0] w; append_def [0; 1; 1; 0; 0; 1; 1; 1; 0; 1; 1; 0; 1; 1; 1; 1; 0] w; append_def [1; 1; 0; 0; 1; 1; 1; 0; 1; 1; 0; 1; 1; 1; 1; 0] w; append_def [1; 0; 0; 1; 1; 1; 0; 1; 1; 0; 1; 1; 1; 1; 0] w; append_def [0; 0; 1; 1; 1; 0; 1; 1; 0; 1; 1; 1; 1; 0] w; append_def [0; 1; 1; 1; 0; 1; 1; 0; 1; 1; 1; 1; 0] w; append_def [1; 1; 1; 0; 1; 1; 0; 1; 1; 1; 1; 0] w; append_def [1; 1; 0; 1; 1; 0; 1; 1; 1; 1; 0] w; append_def [1; 0; 1; 1; 0; 1; 1; 1; 1; 0] w; append_def [0; 1; 1; 0; 1; 1; 1; 1; 0] w; append_def [1; 1; 0; 1; 1; 1; 1; 0] w; append_def [1; 0; 1; 1; 1; 1; 0] w; append_def [0; 1; 1; 1; 1; 0] w; append_def [1; 1; 1; 1; 0] w; append_def [1; 1; 1; 0] w; append_def [1; 1; 0] w; append_def [1; 0] w; append_def [0] w; append_def [] w

let (m_later_read @ total) () : {u : unit | let h = { y = [6; 7; 6; 7; 12; 12]; crop = [9; 9; 9; 9; 9; 9] } in
    Words.line [53; 32; 49; 32; 48; 32; 48; 32; 48; 32; 48; 32; 48; 32; 49; 32; 49; 32; 49; 32; 49; 32; 48; 32; 48; 32; 49; 32; 48; 32; 48; 32; 48; 32; 48; 32; 49; 32; 49; 32; 48; 32; 49; 32; 49; 32; 49; 32; 49; 32; 49; 32; 48; 32; 49; 32; 48; 32; 49; 32; 49; 32; 49; 32; 49; 32; 48; 32; 49; 32; 49; 32; 48; 32; 49; 32; 49; 32; 48; 32; 48; 32; 49; 32; 49; 32; 49; 32; 48; 32; 49; 32; 49; 32; 48; 32; 49; 32; 49; 32; 49; 32; 49; 32; 48; 32; 54; 32; 54; 32; 55; 32; 54; 32; 55; 32; 49; 50; 32; 49; 50; 32; 54; 32; 57; 32; 57; 32; 57; 32; 57; 32; 57; 32; 57] === as_text (answer_to (Version_4 (Edges.ask 1 0 0, h)))} =
  let t18 : Digits.text = [57] in let w18 = [9] in one_last 57;
  let t17 : Digits.text = 57 :: 32 :: t18 in let w17 = 9 :: w18 in one 57 t18 w18;
  let t16 : Digits.text = 57 :: 32 :: t17 in let w16 = 9 :: w17 in one 57 t17 w17;
  let t15 : Digits.text = 57 :: 32 :: t16 in let w15 = 9 :: w16 in one 57 t16 w16;
  let t14 : Digits.text = 57 :: 32 :: t15 in let w14 = 9 :: w15 in one 57 t15 w15;
  let t13 : Digits.text = 57 :: 32 :: t14 in let w13 = 9 :: w14 in one 57 t14 w14;
  let t12 : Digits.text = 54 :: 32 :: t13 in let w12 = 6 :: w13 in one 54 t13 w13;
  let t11 : Digits.text = 49 :: 50 :: 32 :: t12 in let w11 = 12 :: w12 in two 49 50 t12 w12;
  let t10 : Digits.text = 49 :: 50 :: 32 :: t11 in let w10 = 12 :: w11 in two 49 50 t11 w11;
  let t9 : Digits.text = 55 :: 32 :: t10 in let w9 = 7 :: w10 in one 55 t10 w10;
  let t8 : Digits.text = 54 :: 32 :: t9 in let w8 = 6 :: w9 in one 54 t9 w9;
  let t7 : Digits.text = 55 :: 32 :: t8 in let w7 = 7 :: w8 in one 55 t8 w8;
  let t6 : Digits.text = 54 :: 32 :: t7 in let w6 = 6 :: w7 in one 54 t7 w7;
  let t5 : Digits.text = 54 :: 32 :: t6 in let w5 = 6 :: w6 in one 54 t6 w6;
  let t4 = table_text t5 in let w4 = table_then w5 in table_read t5 w5;
  let t3 : Digits.text = 48 :: 32 :: t4 in let w3 = 0 :: w4 in one 48 t4 w4;
  let t2 : Digits.text = 48 :: 32 :: t3 in let w2 = 0 :: w3 in one 48 t3 w3;
  let t1 : Digits.text = 49 :: 32 :: t2 in let w1 = 1 :: w2 in one 49 t2 w2;
  let t0 : Digits.text = 53 :: 32 :: t1 in let w0 = 5 :: w1 in one 53 t1 w1;
  let h = { y = [6; 7; 6; 7; 12; 12]; crop = [9; 9; 9; 9; 9; 9] } in let c = Version_4 (Edges.ask 1 0 0, h) in
  Table.words (); Table.good (); Words_laws.words_of_def c; Words_laws.in_format_def c;
  Words_laws.number_def [6; 7; 6; 7; 12; 12]; Plain.has_length_def [6; 7; 6; 7; 12; 12] 6;
  Words_laws.number_def [7; 6; 7; 12; 12]; Plain.has_length_def [7; 6; 7; 12; 12] 5;
  Words_laws.number_def [6; 7; 12; 12]; Plain.has_length_def [6; 7; 12; 12] 4;
  Words_laws.number_def [7; 12; 12]; Plain.has_length_def [7; 12; 12] 3;
  Words_laws.number_def [12; 12]; Plain.has_length_def [12; 12] 2;
  Words_laws.number_def [12]; Plain.has_length_def [12] 1;
  Words_laws.number_def []; Plain.has_length_def [] 0;
  Words_laws.number_def [9; 9; 9; 9; 9; 9]; Plain.has_length_def [9; 9; 9; 9; 9; 9] 6;
  Words_laws.number_def [9; 9; 9; 9; 9]; Plain.has_length_def [9; 9; 9; 9; 9] 5;
  Words_laws.number_def [9; 9; 9; 9]; Plain.has_length_def [9; 9; 9; 9] 4;
  Words_laws.number_def [9; 9; 9]; Plain.has_length_def [9; 9; 9] 3;
  Words_laws.number_def [9; 9]; Plain.has_length_def [9; 9] 2;
  Words_laws.number_def [9]; Plain.has_length_def [9] 1;
  Words_laws.number_def []; Plain.has_length_def [] 0;
  Words_laws.counted_def [6; 7; 6; 7; 12; 12] (Words_laws.counted [9; 9; 9; 9; 9; 9] []); Words_laws.counted_def [9; 9; 9; 9; 9; 9] [];
  append_def [9; 9; 9; 9; 9; 9] [];
  append_def [9; 9; 9; 9; 9] [];
  append_def [9; 9; 9; 9] [];
  append_def [9; 9; 9] [];
  append_def [9; 9] [];
  append_def [9] [];
  append_def [] [];
  append_def [6; 7; 6; 7; 12; 12] w12;
  append_def [7; 6; 7; 12; 12] w12;
  append_def [6; 7; 12; 12] w12;
  append_def [7; 12; 12] w12;
  append_def [12; 12] w12;
  append_def [12] w12;
  append_def [] w12;
  table_first w5;
  Words_laws.read_back c;
  answered t0 w0 c

(* 5 1 0 0 0 0 0 1 1 1 1 0 0 1 0 0 0 0 1 1 0 1 1 1 1 1 0 1 0 1 1 1 1 0 1 1 0 1 1 0 0 1 1 1 0 1 1 0 1 1 1 1 0 6 6 7 6 7 12 12 6 9 9 9 9 9 9  gives  7 7 7 7 12 12 1 1 1 1 1 0 *)
let (m_later @ total) () : {u : unit | Words.line [53; 32; 49; 32; 48; 32; 48; 32; 48; 32; 48; 32; 48; 32; 49; 32; 49; 32; 49; 32; 49; 32; 48; 32; 48; 32; 49; 32; 48; 32; 48; 32; 48; 32; 48; 32; 49; 32; 49; 32; 48; 32; 49; 32; 49; 32; 49; 32; 49; 32; 49; 32; 48; 32; 49; 32; 48; 32; 49; 32; 49; 32; 49; 32; 49; 32; 48; 32; 49; 32; 49; 32; 48; 32; 49; 32; 49; 32; 48; 32; 48; 32; 49; 32; 49; 32; 49; 32; 48; 32; 49; 32; 49; 32; 48; 32; 49; 32; 49; 32; 49; 32; 49; 32; 48; 32; 54; 32; 54; 32; 55; 32; 54; 32; 55; 32; 49; 50; 32; 49; 50; 32; 54; 32; 57; 32; 57; 32; 57; 32; 57; 32; 57; 32; 57] === [55; 32; 55; 32; 55; 32; 55; 32; 49; 50; 32; 49; 50; 32; 49; 32; 49; 32; 49; 32; 49; 32; 49; 32; 48]} =
  let h = { y = [6; 7; 6; 7; 12; 12]; crop = [9; 9; 9; 9; 9; 9] } in let c = Version_4 (Edges.ask 1 0 0, h) in
  m_later_read (); answer_to_def c; Edges.ex_5_c ();
  append_def [7; 7; 7; 7; 12; 12] [1; 1; 1; 1; 1; 0];
  append_def [7; 7; 7; 12; 12] [1; 1; 1; 1; 1; 0];
  append_def [7; 7; 12; 12] [1; 1; 1; 1; 1; 0];
  append_def [7; 12; 12] [1; 1; 1; 1; 1; 0];
  append_def [12; 12] [1; 1; 1; 1; 1; 0];
  append_def [12] [1; 1; 1; 1; 1; 0];
  append_def [] [1; 1; 1; 1; 1; 0];
  as_text_def (Numbers [7; 7; 7; 7; 12; 12; 1; 1; 1; 1; 1; 0]);
  joined_def [7; 7; 7; 7; 12; 12; 1; 1; 1; 1; 1; 0];
  Digits.written_def 7Z (32 :: joined [7; 7; 7; 12; 12; 1; 1; 1; 1; 1; 0]); Digits.digits_def 7Z (32 :: joined [7; 7; 7; 12; 12; 1; 1; 1; 1; 1; 0]);
  joined_def [7; 7; 7; 12; 12; 1; 1; 1; 1; 1; 0];
  Digits.written_def 7Z (32 :: joined [7; 7; 12; 12; 1; 1; 1; 1; 1; 0]); Digits.digits_def 7Z (32 :: joined [7; 7; 12; 12; 1; 1; 1; 1; 1; 0]);
  joined_def [7; 7; 12; 12; 1; 1; 1; 1; 1; 0];
  Digits.written_def 7Z (32 :: joined [7; 12; 12; 1; 1; 1; 1; 1; 0]); Digits.digits_def 7Z (32 :: joined [7; 12; 12; 1; 1; 1; 1; 1; 0]);
  joined_def [7; 12; 12; 1; 1; 1; 1; 1; 0];
  Digits.written_def 7Z (32 :: joined [12; 12; 1; 1; 1; 1; 1; 0]); Digits.digits_def 7Z (32 :: joined [12; 12; 1; 1; 1; 1; 1; 0]);
  joined_def [12; 12; 1; 1; 1; 1; 1; 0];
  Digits.written_def 12Z (32 :: joined [12; 1; 1; 1; 1; 1; 0]); Digits.digits_def 12Z (32 :: joined [12; 1; 1; 1; 1; 1; 0]);
  Digits.digits_def 1Z (50 :: (32 :: joined [12; 1; 1; 1; 1; 1; 0]));
  joined_def [12; 1; 1; 1; 1; 1; 0];
  Digits.written_def 12Z (32 :: joined [1; 1; 1; 1; 1; 0]); Digits.digits_def 12Z (32 :: joined [1; 1; 1; 1; 1; 0]);
  Digits.digits_def 1Z (50 :: (32 :: joined [1; 1; 1; 1; 1; 0]));
  joined_def [1; 1; 1; 1; 1; 0];
  Digits.written_def 1Z (32 :: joined [1; 1; 1; 1; 0]); Digits.digits_def 1Z (32 :: joined [1; 1; 1; 1; 0]);
  joined_def [1; 1; 1; 1; 0];
  Digits.written_def 1Z (32 :: joined [1; 1; 1; 0]); Digits.digits_def 1Z (32 :: joined [1; 1; 1; 0]);
  joined_def [1; 1; 1; 0];
  Digits.written_def 1Z (32 :: joined [1; 1; 0]); Digits.digits_def 1Z (32 :: joined [1; 1; 0]);
  joined_def [1; 1; 0];
  Digits.written_def 1Z (32 :: joined [1; 0]); Digits.digits_def 1Z (32 :: joined [1; 0]);
  joined_def [1; 0];
  Digits.written_def 1Z (32 :: joined [0]); Digits.digits_def 1Z (32 :: joined [0]);
  joined_def [0];
  Digits.written_def 0Z []; Digits.digits_def 0Z []

let (n_same_read @ total) () : {u : unit | let h = { y = [6; 7; 7; 6; 6; 7]; crop = [9; 9; 9; 9; 9; 9] } in
    Words.line [53; 32; 48; 32; 49; 32; 48; 32; 48; 32; 48; 32; 48; 32; 49; 32; 49; 32; 49; 32; 49; 32; 48; 32; 48; 32; 49; 32; 48; 32; 48; 32; 48; 32; 48; 32; 49; 32; 49; 32; 48; 32; 49; 32; 49; 32; 49; 32; 49; 32; 49; 32; 48; 32; 49; 32; 48; 32; 49; 32; 49; 32; 49; 32; 49; 32; 48; 32; 49; 32; 49; 32; 48; 32; 49; 32; 49; 32; 48; 32; 48; 32; 49; 32; 49; 32; 49; 32; 48; 32; 49; 32; 49; 32; 48; 32; 49; 32; 49; 32; 49; 32; 49; 32; 48; 32; 54; 32; 54; 32; 55; 32; 55; 32; 54; 32; 54; 32; 55; 32; 54; 32; 57; 32; 57; 32; 57; 32; 57; 32; 57; 32; 57] === as_text (answer_to (Version_4 (Edges.ask 0 1 0, h)))} =
  let t18 : Digits.text = [57] in let w18 = [9] in one_last 57;
  let t17 : Digits.text = 57 :: 32 :: t18 in let w17 = 9 :: w18 in one 57 t18 w18;
  let t16 : Digits.text = 57 :: 32 :: t17 in let w16 = 9 :: w17 in one 57 t17 w17;
  let t15 : Digits.text = 57 :: 32 :: t16 in let w15 = 9 :: w16 in one 57 t16 w16;
  let t14 : Digits.text = 57 :: 32 :: t15 in let w14 = 9 :: w15 in one 57 t15 w15;
  let t13 : Digits.text = 57 :: 32 :: t14 in let w13 = 9 :: w14 in one 57 t14 w14;
  let t12 : Digits.text = 54 :: 32 :: t13 in let w12 = 6 :: w13 in one 54 t13 w13;
  let t11 : Digits.text = 55 :: 32 :: t12 in let w11 = 7 :: w12 in one 55 t12 w12;
  let t10 : Digits.text = 54 :: 32 :: t11 in let w10 = 6 :: w11 in one 54 t11 w11;
  let t9 : Digits.text = 54 :: 32 :: t10 in let w9 = 6 :: w10 in one 54 t10 w10;
  let t8 : Digits.text = 55 :: 32 :: t9 in let w8 = 7 :: w9 in one 55 t9 w9;
  let t7 : Digits.text = 55 :: 32 :: t8 in let w7 = 7 :: w8 in one 55 t8 w8;
  let t6 : Digits.text = 54 :: 32 :: t7 in let w6 = 6 :: w7 in one 54 t7 w7;
  let t5 : Digits.text = 54 :: 32 :: t6 in let w5 = 6 :: w6 in one 54 t6 w6;
  let t4 = table_text t5 in let w4 = table_then w5 in table_read t5 w5;
  let t3 : Digits.text = 48 :: 32 :: t4 in let w3 = 0 :: w4 in one 48 t4 w4;
  let t2 : Digits.text = 49 :: 32 :: t3 in let w2 = 1 :: w3 in one 49 t3 w3;
  let t1 : Digits.text = 48 :: 32 :: t2 in let w1 = 0 :: w2 in one 48 t2 w2;
  let t0 : Digits.text = 53 :: 32 :: t1 in let w0 = 5 :: w1 in one 53 t1 w1;
  let h = { y = [6; 7; 7; 6; 6; 7]; crop = [9; 9; 9; 9; 9; 9] } in let c = Version_4 (Edges.ask 0 1 0, h) in
  Table.words (); Table.good (); Words_laws.words_of_def c; Words_laws.in_format_def c;
  Words_laws.number_def [6; 7; 7; 6; 6; 7]; Plain.has_length_def [6; 7; 7; 6; 6; 7] 6;
  Words_laws.number_def [7; 7; 6; 6; 7]; Plain.has_length_def [7; 7; 6; 6; 7] 5;
  Words_laws.number_def [7; 6; 6; 7]; Plain.has_length_def [7; 6; 6; 7] 4;
  Words_laws.number_def [6; 6; 7]; Plain.has_length_def [6; 6; 7] 3;
  Words_laws.number_def [6; 7]; Plain.has_length_def [6; 7] 2;
  Words_laws.number_def [7]; Plain.has_length_def [7] 1;
  Words_laws.number_def []; Plain.has_length_def [] 0;
  Words_laws.number_def [9; 9; 9; 9; 9; 9]; Plain.has_length_def [9; 9; 9; 9; 9; 9] 6;
  Words_laws.number_def [9; 9; 9; 9; 9]; Plain.has_length_def [9; 9; 9; 9; 9] 5;
  Words_laws.number_def [9; 9; 9; 9]; Plain.has_length_def [9; 9; 9; 9] 4;
  Words_laws.number_def [9; 9; 9]; Plain.has_length_def [9; 9; 9] 3;
  Words_laws.number_def [9; 9]; Plain.has_length_def [9; 9] 2;
  Words_laws.number_def [9]; Plain.has_length_def [9] 1;
  Words_laws.number_def []; Plain.has_length_def [] 0;
  Words_laws.counted_def [6; 7; 7; 6; 6; 7] (Words_laws.counted [9; 9; 9; 9; 9; 9] []); Words_laws.counted_def [9; 9; 9; 9; 9; 9] [];
  append_def [9; 9; 9; 9; 9; 9] [];
  append_def [9; 9; 9; 9; 9] [];
  append_def [9; 9; 9; 9] [];
  append_def [9; 9; 9] [];
  append_def [9; 9] [];
  append_def [9] [];
  append_def [] [];
  append_def [6; 7; 7; 6; 6; 7] w12;
  append_def [7; 7; 6; 6; 7] w12;
  append_def [7; 6; 6; 7] w12;
  append_def [6; 6; 7] w12;
  append_def [6; 7] w12;
  append_def [7] w12;
  append_def [] w12;
  table_first w5;
  Words_laws.read_back c;
  answered t0 w0 c

(* 5 0 1 0 0 0 0 1 1 1 1 0 0 1 0 0 0 0 1 1 0 1 1 1 1 1 0 1 0 1 1 1 1 0 1 1 0 1 1 0 0 1 1 1 0 1 1 0 1 1 1 1 0 6 6 7 7 6 6 7 6 9 9 9 9 9 9  gives  6 6 6 6 6 7 1 1 1 1 1 0 *)
let (n_same @ total) () : {u : unit | Words.line [53; 32; 48; 32; 49; 32; 48; 32; 48; 32; 48; 32; 48; 32; 49; 32; 49; 32; 49; 32; 49; 32; 48; 32; 48; 32; 49; 32; 48; 32; 48; 32; 48; 32; 48; 32; 49; 32; 49; 32; 48; 32; 49; 32; 49; 32; 49; 32; 49; 32; 49; 32; 48; 32; 49; 32; 48; 32; 49; 32; 49; 32; 49; 32; 49; 32; 48; 32; 49; 32; 49; 32; 48; 32; 49; 32; 49; 32; 48; 32; 48; 32; 49; 32; 49; 32; 49; 32; 48; 32; 49; 32; 49; 32; 48; 32; 49; 32; 49; 32; 49; 32; 49; 32; 48; 32; 54; 32; 54; 32; 55; 32; 55; 32; 54; 32; 54; 32; 55; 32; 54; 32; 57; 32; 57; 32; 57; 32; 57; 32; 57; 32; 57] === [54; 32; 54; 32; 54; 32; 54; 32; 54; 32; 55; 32; 49; 32; 49; 32; 49; 32; 49; 32; 49; 32; 48]} =
  let h = { y = [6; 7; 7; 6; 6; 7]; crop = [9; 9; 9; 9; 9; 9] } in let c = Version_4 (Edges.ask 0 1 0, h) in
  n_same_read (); answer_to_def c; Edges.ex_8_d ();
  append_def [6; 6; 6; 6; 6; 7] [1; 1; 1; 1; 1; 0];
  append_def [6; 6; 6; 6; 7] [1; 1; 1; 1; 1; 0];
  append_def [6; 6; 6; 7] [1; 1; 1; 1; 1; 0];
  append_def [6; 6; 7] [1; 1; 1; 1; 1; 0];
  append_def [6; 7] [1; 1; 1; 1; 1; 0];
  append_def [7] [1; 1; 1; 1; 1; 0];
  append_def [] [1; 1; 1; 1; 1; 0];
  as_text_def (Numbers [6; 6; 6; 6; 6; 7; 1; 1; 1; 1; 1; 0]);
  joined_def [6; 6; 6; 6; 6; 7; 1; 1; 1; 1; 1; 0];
  Digits.written_def 6Z (32 :: joined [6; 6; 6; 6; 7; 1; 1; 1; 1; 1; 0]); Digits.digits_def 6Z (32 :: joined [6; 6; 6; 6; 7; 1; 1; 1; 1; 1; 0]);
  joined_def [6; 6; 6; 6; 7; 1; 1; 1; 1; 1; 0];
  Digits.written_def 6Z (32 :: joined [6; 6; 6; 7; 1; 1; 1; 1; 1; 0]); Digits.digits_def 6Z (32 :: joined [6; 6; 6; 7; 1; 1; 1; 1; 1; 0]);
  joined_def [6; 6; 6; 7; 1; 1; 1; 1; 1; 0];
  Digits.written_def 6Z (32 :: joined [6; 6; 7; 1; 1; 1; 1; 1; 0]); Digits.digits_def 6Z (32 :: joined [6; 6; 7; 1; 1; 1; 1; 1; 0]);
  joined_def [6; 6; 7; 1; 1; 1; 1; 1; 0];
  Digits.written_def 6Z (32 :: joined [6; 7; 1; 1; 1; 1; 1; 0]); Digits.digits_def 6Z (32 :: joined [6; 7; 1; 1; 1; 1; 1; 0]);
  joined_def [6; 7; 1; 1; 1; 1; 1; 0];
  Digits.written_def 6Z (32 :: joined [7; 1; 1; 1; 1; 1; 0]); Digits.digits_def 6Z (32 :: joined [7; 1; 1; 1; 1; 1; 0]);
  joined_def [7; 1; 1; 1; 1; 1; 0];
  Digits.written_def 7Z (32 :: joined [1; 1; 1; 1; 1; 0]); Digits.digits_def 7Z (32 :: joined [1; 1; 1; 1; 1; 0]);
  joined_def [1; 1; 1; 1; 1; 0];
  Digits.written_def 1Z (32 :: joined [1; 1; 1; 1; 0]); Digits.digits_def 1Z (32 :: joined [1; 1; 1; 1; 0]);
  joined_def [1; 1; 1; 1; 0];
  Digits.written_def 1Z (32 :: joined [1; 1; 1; 0]); Digits.digits_def 1Z (32 :: joined [1; 1; 1; 0]);
  joined_def [1; 1; 1; 0];
  Digits.written_def 1Z (32 :: joined [1; 1; 0]); Digits.digits_def 1Z (32 :: joined [1; 1; 0]);
  joined_def [1; 1; 0];
  Digits.written_def 1Z (32 :: joined [1; 0]); Digits.digits_def 1Z (32 :: joined [1; 0]);
  joined_def [1; 0];
  Digits.written_def 1Z (32 :: joined [0]); Digits.digits_def 1Z (32 :: joined [0]);
  joined_def [0];
  Digits.written_def 0Z []; Digits.digits_def 0Z []

let (o_again_read @ total) () : {u : unit | let h = { y = [6; 7; 6; 7; 8; 6]; crop = [9; 9; 9; 9; 9; 9] } in
    Words.line [53; 32; 48; 32; 48; 32; 49; 32; 48; 32; 48; 32; 48; 32; 49; 32; 49; 32; 49; 32; 49; 32; 48; 32; 48; 32; 49; 32; 48; 32; 48; 32; 48; 32; 48; 32; 49; 32; 49; 32; 48; 32; 49; 32; 49; 32; 49; 32; 49; 32; 49; 32; 48; 32; 49; 32; 48; 32; 49; 32; 49; 32; 49; 32; 49; 32; 48; 32; 49; 32; 49; 32; 48; 32; 49; 32; 49; 32; 48; 32; 48; 32; 49; 32; 49; 32; 49; 32; 48; 32; 49; 32; 49; 32; 48; 32; 49; 32; 49; 32; 49; 32; 49; 32; 48; 32; 54; 32; 54; 32; 55; 32; 54; 32; 55; 32; 56; 32; 54; 32; 54; 32; 57; 32; 57; 32; 57; 32; 57; 32; 57; 32; 57] === as_text (answer_to (Version_4 (Edges.ask 0 0 1, h)))} =
  let t18 : Digits.text = [57] in let w18 = [9] in one_last 57;
  let t17 : Digits.text = 57 :: 32 :: t18 in let w17 = 9 :: w18 in one 57 t18 w18;
  let t16 : Digits.text = 57 :: 32 :: t17 in let w16 = 9 :: w17 in one 57 t17 w17;
  let t15 : Digits.text = 57 :: 32 :: t16 in let w15 = 9 :: w16 in one 57 t16 w16;
  let t14 : Digits.text = 57 :: 32 :: t15 in let w14 = 9 :: w15 in one 57 t15 w15;
  let t13 : Digits.text = 57 :: 32 :: t14 in let w13 = 9 :: w14 in one 57 t14 w14;
  let t12 : Digits.text = 54 :: 32 :: t13 in let w12 = 6 :: w13 in one 54 t13 w13;
  let t11 : Digits.text = 54 :: 32 :: t12 in let w11 = 6 :: w12 in one 54 t12 w12;
  let t10 : Digits.text = 56 :: 32 :: t11 in let w10 = 8 :: w11 in one 56 t11 w11;
  let t9 : Digits.text = 55 :: 32 :: t10 in let w9 = 7 :: w10 in one 55 t10 w10;
  let t8 : Digits.text = 54 :: 32 :: t9 in let w8 = 6 :: w9 in one 54 t9 w9;
  let t7 : Digits.text = 55 :: 32 :: t8 in let w7 = 7 :: w8 in one 55 t8 w8;
  let t6 : Digits.text = 54 :: 32 :: t7 in let w6 = 6 :: w7 in one 54 t7 w7;
  let t5 : Digits.text = 54 :: 32 :: t6 in let w5 = 6 :: w6 in one 54 t6 w6;
  let t4 = table_text t5 in let w4 = table_then w5 in table_read t5 w5;
  let t3 : Digits.text = 49 :: 32 :: t4 in let w3 = 1 :: w4 in one 49 t4 w4;
  let t2 : Digits.text = 48 :: 32 :: t3 in let w2 = 0 :: w3 in one 48 t3 w3;
  let t1 : Digits.text = 48 :: 32 :: t2 in let w1 = 0 :: w2 in one 48 t2 w2;
  let t0 : Digits.text = 53 :: 32 :: t1 in let w0 = 5 :: w1 in one 53 t1 w1;
  let h = { y = [6; 7; 6; 7; 8; 6]; crop = [9; 9; 9; 9; 9; 9] } in let c = Version_4 (Edges.ask 0 0 1, h) in
  Table.words (); Table.good (); Words_laws.words_of_def c; Words_laws.in_format_def c;
  Words_laws.number_def [6; 7; 6; 7; 8; 6]; Plain.has_length_def [6; 7; 6; 7; 8; 6] 6;
  Words_laws.number_def [7; 6; 7; 8; 6]; Plain.has_length_def [7; 6; 7; 8; 6] 5;
  Words_laws.number_def [6; 7; 8; 6]; Plain.has_length_def [6; 7; 8; 6] 4;
  Words_laws.number_def [7; 8; 6]; Plain.has_length_def [7; 8; 6] 3;
  Words_laws.number_def [8; 6]; Plain.has_length_def [8; 6] 2;
  Words_laws.number_def [6]; Plain.has_length_def [6] 1;
  Words_laws.number_def []; Plain.has_length_def [] 0;
  Words_laws.number_def [9; 9; 9; 9; 9; 9]; Plain.has_length_def [9; 9; 9; 9; 9; 9] 6;
  Words_laws.number_def [9; 9; 9; 9; 9]; Plain.has_length_def [9; 9; 9; 9; 9] 5;
  Words_laws.number_def [9; 9; 9; 9]; Plain.has_length_def [9; 9; 9; 9] 4;
  Words_laws.number_def [9; 9; 9]; Plain.has_length_def [9; 9; 9] 3;
  Words_laws.number_def [9; 9]; Plain.has_length_def [9; 9] 2;
  Words_laws.number_def [9]; Plain.has_length_def [9] 1;
  Words_laws.number_def []; Plain.has_length_def [] 0;
  Words_laws.counted_def [6; 7; 6; 7; 8; 6] (Words_laws.counted [9; 9; 9; 9; 9; 9] []); Words_laws.counted_def [9; 9; 9; 9; 9; 9] [];
  append_def [9; 9; 9; 9; 9; 9] [];
  append_def [9; 9; 9; 9; 9] [];
  append_def [9; 9; 9; 9] [];
  append_def [9; 9; 9] [];
  append_def [9; 9] [];
  append_def [9] [];
  append_def [] [];
  append_def [6; 7; 6; 7; 8; 6] w12;
  append_def [7; 6; 7; 8; 6] w12;
  append_def [6; 7; 8; 6] w12;
  append_def [7; 8; 6] w12;
  append_def [8; 6] w12;
  append_def [6] w12;
  append_def [] w12;
  table_first w5;
  Words_laws.read_back c;
  answered t0 w0 c

(* 5 0 0 1 0 0 0 1 1 1 1 0 0 1 0 0 0 0 1 1 0 1 1 1 1 1 0 1 0 1 1 1 1 0 1 1 0 1 1 0 0 1 1 1 0 1 1 0 1 1 1 1 0 6 6 7 6 7 8 6 6 9 9 9 9 9 9  gives  6 6 6 6 6 6 1 1 1 1 1 0 *)
let (o_again @ total) () : {u : unit | Words.line [53; 32; 48; 32; 48; 32; 49; 32; 48; 32; 48; 32; 48; 32; 49; 32; 49; 32; 49; 32; 49; 32; 48; 32; 48; 32; 49; 32; 48; 32; 48; 32; 48; 32; 48; 32; 49; 32; 49; 32; 48; 32; 49; 32; 49; 32; 49; 32; 49; 32; 49; 32; 48; 32; 49; 32; 48; 32; 49; 32; 49; 32; 49; 32; 49; 32; 48; 32; 49; 32; 49; 32; 48; 32; 49; 32; 49; 32; 48; 32; 48; 32; 49; 32; 49; 32; 49; 32; 48; 32; 49; 32; 49; 32; 48; 32; 49; 32; 49; 32; 49; 32; 49; 32; 48; 32; 54; 32; 54; 32; 55; 32; 54; 32; 55; 32; 56; 32; 54; 32; 54; 32; 57; 32; 57; 32; 57; 32; 57; 32; 57; 32; 57] === [54; 32; 54; 32; 54; 32; 54; 32; 54; 32; 54; 32; 49; 32; 49; 32; 49; 32; 49; 32; 49; 32; 48]} =
  let h = { y = [6; 7; 6; 7; 8; 6]; crop = [9; 9; 9; 9; 9; 9] } in let c = Version_4 (Edges.ask 0 0 1, h) in
  o_again_read (); answer_to_def c; Edges.ex_9_b ();
  append_def [6; 6; 6; 6; 6; 6] [1; 1; 1; 1; 1; 0];
  append_def [6; 6; 6; 6; 6] [1; 1; 1; 1; 1; 0];
  append_def [6; 6; 6; 6] [1; 1; 1; 1; 1; 0];
  append_def [6; 6; 6] [1; 1; 1; 1; 1; 0];
  append_def [6; 6] [1; 1; 1; 1; 1; 0];
  append_def [6] [1; 1; 1; 1; 1; 0];
  append_def [] [1; 1; 1; 1; 1; 0];
  as_text_def (Numbers [6; 6; 6; 6; 6; 6; 1; 1; 1; 1; 1; 0]);
  joined_def [6; 6; 6; 6; 6; 6; 1; 1; 1; 1; 1; 0];
  Digits.written_def 6Z (32 :: joined [6; 6; 6; 6; 6; 1; 1; 1; 1; 1; 0]); Digits.digits_def 6Z (32 :: joined [6; 6; 6; 6; 6; 1; 1; 1; 1; 1; 0]);
  joined_def [6; 6; 6; 6; 6; 1; 1; 1; 1; 1; 0];
  Digits.written_def 6Z (32 :: joined [6; 6; 6; 6; 1; 1; 1; 1; 1; 0]); Digits.digits_def 6Z (32 :: joined [6; 6; 6; 6; 1; 1; 1; 1; 1; 0]);
  joined_def [6; 6; 6; 6; 1; 1; 1; 1; 1; 0];
  Digits.written_def 6Z (32 :: joined [6; 6; 6; 1; 1; 1; 1; 1; 0]); Digits.digits_def 6Z (32 :: joined [6; 6; 6; 1; 1; 1; 1; 1; 0]);
  joined_def [6; 6; 6; 1; 1; 1; 1; 1; 0];
  Digits.written_def 6Z (32 :: joined [6; 6; 1; 1; 1; 1; 1; 0]); Digits.digits_def 6Z (32 :: joined [6; 6; 1; 1; 1; 1; 1; 0]);
  joined_def [6; 6; 1; 1; 1; 1; 1; 0];
  Digits.written_def 6Z (32 :: joined [6; 1; 1; 1; 1; 1; 0]); Digits.digits_def 6Z (32 :: joined [6; 1; 1; 1; 1; 1; 0]);
  joined_def [6; 1; 1; 1; 1; 1; 0];
  Digits.written_def 6Z (32 :: joined [1; 1; 1; 1; 1; 0]); Digits.digits_def 6Z (32 :: joined [1; 1; 1; 1; 1; 0]);
  joined_def [1; 1; 1; 1; 1; 0];
  Digits.written_def 1Z (32 :: joined [1; 1; 1; 1; 0]); Digits.digits_def 1Z (32 :: joined [1; 1; 1; 1; 0]);
  joined_def [1; 1; 1; 1; 0];
  Digits.written_def 1Z (32 :: joined [1; 1; 1; 0]); Digits.digits_def 1Z (32 :: joined [1; 1; 1; 0]);
  joined_def [1; 1; 1; 0];
  Digits.written_def 1Z (32 :: joined [1; 1; 0]); Digits.digits_def 1Z (32 :: joined [1; 1; 0]);
  joined_def [1; 1; 0];
  Digits.written_def 1Z (32 :: joined [1; 0]); Digits.digits_def 1Z (32 :: joined [1; 0]);
  joined_def [1; 0];
  Digits.written_def 1Z (32 :: joined [0]); Digits.digits_def 1Z (32 :: joined [0]);
  joined_def [0];
  Digits.written_def 0Z []; Digits.digits_def 0Z []

let (p_zero_read @ total) () : {u : unit | let h = { y = [0; 8; 0; 8; 8; 8]; crop = [9; 9; 9; 9; 9; 9] } in
    Words.line [53; 32; 48; 32; 48; 32; 48; 32; 48; 32; 48; 32; 48; 32; 49; 32; 49; 32; 49; 32; 49; 32; 48; 32; 48; 32; 49; 32; 48; 32; 48; 32; 48; 32; 48; 32; 49; 32; 49; 32; 48; 32; 49; 32; 49; 32; 49; 32; 49; 32; 49; 32; 48; 32; 49; 32; 48; 32; 49; 32; 49; 32; 49; 32; 49; 32; 48; 32; 49; 32; 49; 32; 48; 32; 49; 32; 49; 32; 48; 32; 48; 32; 49; 32; 49; 32; 49; 32; 48; 32; 49; 32; 49; 32; 48; 32; 49; 32; 49; 32; 49; 32; 49; 32; 48; 32; 54; 32; 48; 32; 56; 32; 48; 32; 56; 32; 56; 32; 56; 32; 54; 32; 57; 32; 57; 32; 57; 32; 57; 32; 57; 32; 57] === as_text (answer_to (Version_4 (Edges.ask 0 0 0, h)))} =
  let t18 : Digits.text = [57] in let w18 = [9] in one_last 57;
  let t17 : Digits.text = 57 :: 32 :: t18 in let w17 = 9 :: w18 in one 57 t18 w18;
  let t16 : Digits.text = 57 :: 32 :: t17 in let w16 = 9 :: w17 in one 57 t17 w17;
  let t15 : Digits.text = 57 :: 32 :: t16 in let w15 = 9 :: w16 in one 57 t16 w16;
  let t14 : Digits.text = 57 :: 32 :: t15 in let w14 = 9 :: w15 in one 57 t15 w15;
  let t13 : Digits.text = 57 :: 32 :: t14 in let w13 = 9 :: w14 in one 57 t14 w14;
  let t12 : Digits.text = 54 :: 32 :: t13 in let w12 = 6 :: w13 in one 54 t13 w13;
  let t11 : Digits.text = 56 :: 32 :: t12 in let w11 = 8 :: w12 in one 56 t12 w12;
  let t10 : Digits.text = 56 :: 32 :: t11 in let w10 = 8 :: w11 in one 56 t11 w11;
  let t9 : Digits.text = 56 :: 32 :: t10 in let w9 = 8 :: w10 in one 56 t10 w10;
  let t8 : Digits.text = 48 :: 32 :: t9 in let w8 = 0 :: w9 in one 48 t9 w9;
  let t7 : Digits.text = 56 :: 32 :: t8 in let w7 = 8 :: w8 in one 56 t8 w8;
  let t6 : Digits.text = 48 :: 32 :: t7 in let w6 = 0 :: w7 in one 48 t7 w7;
  let t5 : Digits.text = 54 :: 32 :: t6 in let w5 = 6 :: w6 in one 54 t6 w6;
  let t4 = table_text t5 in let w4 = table_then w5 in table_read t5 w5;
  let t3 : Digits.text = 48 :: 32 :: t4 in let w3 = 0 :: w4 in one 48 t4 w4;
  let t2 : Digits.text = 48 :: 32 :: t3 in let w2 = 0 :: w3 in one 48 t3 w3;
  let t1 : Digits.text = 48 :: 32 :: t2 in let w1 = 0 :: w2 in one 48 t2 w2;
  let t0 : Digits.text = 53 :: 32 :: t1 in let w0 = 5 :: w1 in one 53 t1 w1;
  let h = { y = [0; 8; 0; 8; 8; 8]; crop = [9; 9; 9; 9; 9; 9] } in let c = Version_4 (Edges.ask 0 0 0, h) in
  Table.words (); Table.good (); Words_laws.words_of_def c; Words_laws.in_format_def c;
  Words_laws.number_def [0; 8; 0; 8; 8; 8]; Plain.has_length_def [0; 8; 0; 8; 8; 8] 6;
  Words_laws.number_def [8; 0; 8; 8; 8]; Plain.has_length_def [8; 0; 8; 8; 8] 5;
  Words_laws.number_def [0; 8; 8; 8]; Plain.has_length_def [0; 8; 8; 8] 4;
  Words_laws.number_def [8; 8; 8]; Plain.has_length_def [8; 8; 8] 3;
  Words_laws.number_def [8; 8]; Plain.has_length_def [8; 8] 2;
  Words_laws.number_def [8]; Plain.has_length_def [8] 1;
  Words_laws.number_def []; Plain.has_length_def [] 0;
  Words_laws.number_def [9; 9; 9; 9; 9; 9]; Plain.has_length_def [9; 9; 9; 9; 9; 9] 6;
  Words_laws.number_def [9; 9; 9; 9; 9]; Plain.has_length_def [9; 9; 9; 9; 9] 5;
  Words_laws.number_def [9; 9; 9; 9]; Plain.has_length_def [9; 9; 9; 9] 4;
  Words_laws.number_def [9; 9; 9]; Plain.has_length_def [9; 9; 9] 3;
  Words_laws.number_def [9; 9]; Plain.has_length_def [9; 9] 2;
  Words_laws.number_def [9]; Plain.has_length_def [9] 1;
  Words_laws.number_def []; Plain.has_length_def [] 0;
  Words_laws.counted_def [0; 8; 0; 8; 8; 8] (Words_laws.counted [9; 9; 9; 9; 9; 9] []); Words_laws.counted_def [9; 9; 9; 9; 9; 9] [];
  append_def [9; 9; 9; 9; 9; 9] [];
  append_def [9; 9; 9; 9; 9] [];
  append_def [9; 9; 9; 9] [];
  append_def [9; 9; 9] [];
  append_def [9; 9] [];
  append_def [9] [];
  append_def [] [];
  append_def [0; 8; 0; 8; 8; 8] w12;
  append_def [8; 0; 8; 8; 8] w12;
  append_def [0; 8; 8; 8] w12;
  append_def [8; 8; 8] w12;
  append_def [8; 8] w12;
  append_def [8] w12;
  append_def [] w12;
  table_first w5;
  Words_laws.read_back c;
  answered t0 w0 c

(* 5 0 0 0 0 0 0 1 1 1 1 0 0 1 0 0 0 0 1 1 0 1 1 1 1 1 0 1 0 1 1 1 1 0 1 1 0 1 1 0 0 1 1 1 0 1 1 0 1 1 1 1 0 6 0 8 0 8 8 8 6 9 9 9 9 9 9  gives  0 8 0 8 8 8 1 1 1 1 1 0 *)
let (p_zero @ total) () : {u : unit | Words.line [53; 32; 48; 32; 48; 32; 48; 32; 48; 32; 48; 32; 48; 32; 49; 32; 49; 32; 49; 32; 49; 32; 48; 32; 48; 32; 49; 32; 48; 32; 48; 32; 48; 32; 48; 32; 49; 32; 49; 32; 48; 32; 49; 32; 49; 32; 49; 32; 49; 32; 49; 32; 48; 32; 49; 32; 48; 32; 49; 32; 49; 32; 49; 32; 49; 32; 48; 32; 49; 32; 49; 32; 48; 32; 49; 32; 49; 32; 48; 32; 48; 32; 49; 32; 49; 32; 49; 32; 48; 32; 49; 32; 49; 32; 48; 32; 49; 32; 49; 32; 49; 32; 49; 32; 48; 32; 54; 32; 48; 32; 56; 32; 48; 32; 56; 32; 56; 32; 56; 32; 54; 32; 57; 32; 57; 32; 57; 32; 57; 32; 57; 32; 57] === [48; 32; 56; 32; 48; 32; 56; 32; 56; 32; 56; 32; 49; 32; 49; 32; 49; 32; 49; 32; 49; 32; 48]} =
  let h = { y = [0; 8; 0; 8; 8; 8]; crop = [9; 9; 9; 9; 9; 9] } in let c = Version_4 (Edges.ask 0 0 0, h) in
  p_zero_read (); answer_to_def c; Edges.ex_11_a ();
  append_def [0; 8; 0; 8; 8; 8] [1; 1; 1; 1; 1; 0];
  append_def [8; 0; 8; 8; 8] [1; 1; 1; 1; 1; 0];
  append_def [0; 8; 8; 8] [1; 1; 1; 1; 1; 0];
  append_def [8; 8; 8] [1; 1; 1; 1; 1; 0];
  append_def [8; 8] [1; 1; 1; 1; 1; 0];
  append_def [8] [1; 1; 1; 1; 1; 0];
  append_def [] [1; 1; 1; 1; 1; 0];
  as_text_def (Numbers [0; 8; 0; 8; 8; 8; 1; 1; 1; 1; 1; 0]);
  joined_def [0; 8; 0; 8; 8; 8; 1; 1; 1; 1; 1; 0];
  Digits.written_def 0Z (32 :: joined [8; 0; 8; 8; 8; 1; 1; 1; 1; 1; 0]); Digits.digits_def 0Z (32 :: joined [8; 0; 8; 8; 8; 1; 1; 1; 1; 1; 0]);
  joined_def [8; 0; 8; 8; 8; 1; 1; 1; 1; 1; 0];
  Digits.written_def 8Z (32 :: joined [0; 8; 8; 8; 1; 1; 1; 1; 1; 0]); Digits.digits_def 8Z (32 :: joined [0; 8; 8; 8; 1; 1; 1; 1; 1; 0]);
  joined_def [0; 8; 8; 8; 1; 1; 1; 1; 1; 0];
  Digits.written_def 0Z (32 :: joined [8; 8; 8; 1; 1; 1; 1; 1; 0]); Digits.digits_def 0Z (32 :: joined [8; 8; 8; 1; 1; 1; 1; 1; 0]);
  joined_def [8; 8; 8; 1; 1; 1; 1; 1; 0];
  Digits.written_def 8Z (32 :: joined [8; 8; 1; 1; 1; 1; 1; 0]); Digits.digits_def 8Z (32 :: joined [8; 8; 1; 1; 1; 1; 1; 0]);
  joined_def [8; 8; 1; 1; 1; 1; 1; 0];
  Digits.written_def 8Z (32 :: joined [8; 1; 1; 1; 1; 1; 0]); Digits.digits_def 8Z (32 :: joined [8; 1; 1; 1; 1; 1; 0]);
  joined_def [8; 1; 1; 1; 1; 1; 0];
  Digits.written_def 8Z (32 :: joined [1; 1; 1; 1; 1; 0]); Digits.digits_def 8Z (32 :: joined [1; 1; 1; 1; 1; 0]);
  joined_def [1; 1; 1; 1; 1; 0];
  Digits.written_def 1Z (32 :: joined [1; 1; 1; 1; 0]); Digits.digits_def 1Z (32 :: joined [1; 1; 1; 1; 0]);
  joined_def [1; 1; 1; 1; 0];
  Digits.written_def 1Z (32 :: joined [1; 1; 1; 0]); Digits.digits_def 1Z (32 :: joined [1; 1; 1; 0]);
  joined_def [1; 1; 1; 0];
  Digits.written_def 1Z (32 :: joined [1; 1; 0]); Digits.digits_def 1Z (32 :: joined [1; 1; 0]);
  joined_def [1; 1; 0];
  Digits.written_def 1Z (32 :: joined [1; 0]); Digits.digits_def 1Z (32 :: joined [1; 0]);
  joined_def [1; 0];
  Digits.written_def 1Z (32 :: joined [0]); Digits.digits_def 1Z (32 :: joined [0]);
  joined_def [0];
  Digits.written_def 0Z []; Digits.digits_def 0Z []
