(* Entry 111, afforestation-change: what was where forest is now. *)

(* Classes of land to groups: 1 built-up, 2 water, 3 forest, 4 crops, 5 bare, 6 shrub. *)
let groups = { Codes.first = 0; answers = [: 0; 1; 2; 2; 2; 0; 3; 5; 4; 4; 4; 4; 6; 3 :]; other = 0 }

(* Lines for the earlier groups 1 to 6, and one column, forest. *)
let codes = { Pairs.first_a = 1; first_b = 3; lines = [: [: 2 :]; [: 0 :]; [: 1 :]; [: 3 :]; [: 4 :]; [: 5 :] :]; other = 0 }

let (usual @ total) (a : int) (b : int) (c : int) :
    {r : Usual_group.usual | Usual_group.is_usual groups a b c r.y r.g} = Usual_group.usual groups a b c

let (change @ total) (before : int) (after : int) : {c : int | c = Pairs.answer codes before after} =
  Pairs.look_up codes before after
