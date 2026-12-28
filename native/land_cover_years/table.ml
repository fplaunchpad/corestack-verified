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
