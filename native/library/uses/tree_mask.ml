(* Entry 206, modal-tree-mask: 1 where most of three years have trees, classes 6 and 13, and -1
   elsewhere. -1 is also a year without data. Of two years with data that differ, the one
   without trees decides. *)
open Values

let trees = { Codes.first = -1; answers = [: -1; 0; 0; 0; 0; 0; 0; 1; 0; 0; 0; 0; 0; 0; 1 :]; other = 0 }
let order : int iarray = [: 0; 1 :]
let mask = { Codes.first = 1; answers = [: 1 :]; other = -1 }

let[@def] is_mask (a : int) (b : int) (c : int) (y : int iarray) (m : int) =
  Iarray.length y = 3 && item y 0 = Codes.answer trees a && item y 1 = Codes.answer trees b
  && item y 2 = Codes.answer trees c && m = Codes.answer mask (Mode.mode y order (-1))

type result = { m : int; y : int iarray }

let (mask_of @ total) (a : int) (b : int) (c : int) : {r : result | is_mask a b c r.y r.m} =
  let y = [: Codes.look_up trees a; Codes.look_up trees b; Codes.look_up trees c :] in
  let m = Codes.look_up mask (Mode.mode_of y order (-1)) in
  ghost_ (is_mask_def a b c y m; item_def y 0; item_def y 1; item_def y 2);
  { m; y }
