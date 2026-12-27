(* Entry 185, deforestation-and-change-maps: 1 for forest that is lost and -1 for new forest,
   from two maps with 1 for forest and 0 for none. Any other value is no change. *)

let codes = { Pairs.first_a = 0; first_b = 0; lines = [: [: 0; -1 :]; [: 1; 0 :] :]; other = 0 }

let (change @ total) (before : int) (after : int) : {c : int | c = Pairs.answer codes before after} =
  Pairs.look_up codes before after
