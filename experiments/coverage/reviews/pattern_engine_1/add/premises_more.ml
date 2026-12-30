(* There is a question of the right shape without a watershed and without anything asked. *)
let (met_shape @ total) (u : unit) : {q : Engine_spec.engine | Asked_plain.is_shaped 0Z q} =
  let q = { Engine_spec.columns_ = []; names_ = []; lists_ = Layers_spec.No_lists; values_ = []; wanted_ = []; table = [] } in
  let none : Names_spec.name list list = [] in ghost_ (Asked_plain.is_shaped_def 0Z q; Asked_plain.columns_for_def 0Z []; Asked_plain.long_def none); q
