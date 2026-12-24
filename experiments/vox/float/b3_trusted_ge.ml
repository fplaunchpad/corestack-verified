external fadd : float -> float -> float @@ total = "%addfloat"
external fsub : float -> float -> float @@ total = "%subfloat"
external fge : float -> float -> bool @@ total = "%greaterequal"
let nonneg (total : float) (next : float) (oldest : float) (zero : float) :
  {t : float | fge t zero} = fsub (fadd total next) oldest
