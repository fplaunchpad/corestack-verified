open Spec
let _ : {u : unit | wetness 3500 === Dry && wetness 5250 === Average && wetness 5251 === Wet} =
  wetness_def 3500; wetness_def 5250; wetness_def 5251; ()
