(* Entry 112, crop-intensity-change: from one, two or three crops a year to one, two or three. *)

(* Classes of land to groups: 5 one crop, 6 two crops, 7 three crops. The others do not count. *)
let groups = { Codes.first = 0; answers = [: 0; 1; 2; 2; 2; 0; 3; 4; 5; 5; 6; 7; 8; 3 :]; other = 0 }

let codes = { Pairs.first_a = 5; first_b = 5; lines = [: [: 7; 4; 5 :]; [: 1; 8; 6 :]; [: 2; 3; 9 :] :]; other = 0 }

let (usual @ total) (a : int) (b : int) (c : int) :
    {r : Usual_group.usual | Usual_group.is_usual groups a b c r.y r.g} = Usual_group.usual groups a b c

let (change @ total) (before : int) (after : int) : {c : int | c = Pairs.answer codes before after} =
  Pairs.look_up codes before after
