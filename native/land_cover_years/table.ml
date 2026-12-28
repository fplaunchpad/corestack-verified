(* The table of section 3 of the rule, which is the one of the code. Line: the kind that stays. Column: the
   kind that changes. Both in the order 1, 2, 6, 7, 8, 12, 13. *)
let default : int iarray = [:
  0; 0; 0; 1; 1; 1; 1;
  0; 0; 1; 0; 0; 0; 0;
  1; 1; 0; 1; 1; 1; 1;
  1; 0; 1; 0; 1; 1; 1;
  1; 0; 1; 1; 0; 1; 1;
  0; 0; 1; 1; 1; 0; 1;
  1; 0; 1; 1; 1; 1; 0 :]

(* The same as the rule writes it: B may be corrected to A. *)
let[@def transparent] allowed (b : int) (a : int) =
  (a = 1 && (b = 7 || b = 8 || b = 12 || b = 13))
  || (a = 2 && b = 6)
  || (a = 6 && (b = 1 || b = 2 || b = 7 || b = 8 || b = 12 || b = 13))
  || (a = 7 && (b = 1 || b = 6 || b = 8 || b = 12 || b = 13))
  || (a = 8 && (b = 1 || b = 6 || b = 7 || b = 12 || b = 13))
  || (a = 12 && (b = 6 || b = 7 || b = 8 || b = 13))
  || (a = 13 && (b = 1 || b = 6 || b = 7 || b = 8 || b = 12))

(* For every pair of numbers, kinds or not. *)
let (turns @ total) (b : int) (a : int) : {u : unit | Plain.turns default b a = allowed b a} =
  Plain.turns_def default b a; Plain.line_def a; Plain.column_def b; Values.item_def default (Plain.line a + Plain.column b)

let rec (good_from @ total) (i : {i : int | 0 <= i && i <= 49}) : {u : unit | Corrected.table_good default i} =
  Corrected.table_good_def default i; Corrected.on_diagonal_def i; Values.item_def default i;
  if i < 49 then good_from (i + 1) else ()
[@@decreases let i : int = i in 49 - i]

let (good @ total) () : {u : unit | Corrected.table_good default 0 && Iarray.length default = 49} = good_from 0

(* The table as the numbers of a line, from line 7 of the table back to line 1. *)
let (line_of @ total) (i : {i : int | 0 <= i && i <= 42}) (rest : {l : int list | Words_laws.items default (i + 7) === l}) :
    {u : unit | let v (k : int) = Values.item default (i + k) in Words_laws.items default i === v 0 :: v 1 :: v 2 :: v 3 :: v 4 :: v 5 :: v 6 :: rest} =
  good (); Words_laws.items_def default i; Words_laws.items_def default (i + 1); Words_laws.items_def default (i + 2); Words_laws.items_def default (i + 3); Words_laws.items_def default (i + 4); Words_laws.items_def default (i + 5); Words_laws.items_def default (i + 6)

let (words @ total) () : {u : unit | Words_laws.items default 0 ===
    [0; 0; 0; 1; 1; 1; 1;
     0; 0; 1; 0; 0; 0; 0;
     1; 1; 0; 1; 1; 1; 1;
     1; 0; 1; 0; 1; 1; 1;
     1; 0; 1; 1; 0; 1; 1;
     0; 0; 1; 1; 1; 0; 1;
     1; 0; 1; 1; 1; 1; 0]} =
  good (); Words_laws.items_def default 49;
  let l6 : int list = 1 :: 0 :: 1 :: 1 :: 1 :: 1 :: 0 :: [] in line_of 42 []; Values.item_def default 42; Values.item_def default 43; Values.item_def default 44; Values.item_def default 45; Values.item_def default 46; Values.item_def default 47; Values.item_def default 48;
  let l5 : int list = 0 :: 0 :: 1 :: 1 :: 1 :: 0 :: 1 :: l6 in line_of 35 l6; Values.item_def default 35; Values.item_def default 36; Values.item_def default 37; Values.item_def default 38; Values.item_def default 39; Values.item_def default 40; Values.item_def default 41;
  let l4 : int list = 1 :: 0 :: 1 :: 1 :: 0 :: 1 :: 1 :: l5 in line_of 28 l5; Values.item_def default 28; Values.item_def default 29; Values.item_def default 30; Values.item_def default 31; Values.item_def default 32; Values.item_def default 33; Values.item_def default 34;
  let l3 : int list = 1 :: 0 :: 1 :: 0 :: 1 :: 1 :: 1 :: l4 in line_of 21 l4; Values.item_def default 21; Values.item_def default 22; Values.item_def default 23; Values.item_def default 24; Values.item_def default 25; Values.item_def default 26; Values.item_def default 27;
  let l2 : int list = 1 :: 1 :: 0 :: 1 :: 1 :: 1 :: 1 :: l3 in line_of 14 l3; Values.item_def default 14; Values.item_def default 15; Values.item_def default 16; Values.item_def default 17; Values.item_def default 18; Values.item_def default 19; Values.item_def default 20;
  let l1 : int list = 0 :: 0 :: 1 :: 0 :: 0 :: 0 :: 0 :: l2 in line_of 7 l2; Values.item_def default 7; Values.item_def default 8; Values.item_def default 9; Values.item_def default 10; Values.item_def default 11; Values.item_def default 12; Values.item_def default 13;
  line_of 0 l1; Values.item_def default 0; Values.item_def default 1; Values.item_def default 2; Values.item_def default 3; Values.item_def default 4; Values.item_def default 5; Values.item_def default 6
