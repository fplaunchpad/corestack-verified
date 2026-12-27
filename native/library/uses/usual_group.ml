(* The usual group of land in three years, for the uses that compare two periods. *)
open Values

(* A tie goes to the smallest group, and 0, no data, is skipped. *)
let order : int iarray = [: 1; 2; 3; 4; 5; 6; 7; 8 :]

(* [y] holds the groups of the three classes, and [g] is the most frequent one. *)
let[@def] is_usual (groups : Codes.table) (a : int) (b : int) (c : int) (y : int iarray) (g : int) =
  Iarray.length y = 3 && item y 0 = Codes.answer groups a && item y 1 = Codes.answer groups b
  && item y 2 = Codes.answer groups c && g = Mode.mode y order 0

type usual = { g : int; y : int iarray }

let (usual @ total) (groups : Codes.table) (a : int) (b : int) (c : int) : {r : usual | is_usual groups a b c r.y r.g} =
  let y = [: Codes.look_up groups a; Codes.look_up groups b; Codes.look_up groups c :] in
  let g = Mode.mode_of y order 0 in
  ghost_ (is_usual_def groups a b c y g; item_def y 0; item_def y 1; item_def y 2);
  { g; y }
