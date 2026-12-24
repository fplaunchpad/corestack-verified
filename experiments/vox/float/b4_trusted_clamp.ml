external fadd : float -> float -> float @@ total = "%addfloat"
external fsub : float -> float -> float @@ total = "%subfloat"
external fge : float -> float -> bool @@ total = "%greaterequal"
let clamp (a : float) (zero : {z : float | fge z z}) : {t : float | fge t zero} =
  let ok = fge a zero in if ok then a else zero
