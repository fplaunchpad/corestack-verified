external fadd : float -> float -> float @@ total = "%addfloat"
external fsub : float -> float -> float @@ total = "%subfloat"
external fge : float -> float -> bool @@ total = "%greaterequal"
let same (a : float) (b : float) : {t : float | t === fadd a b} = fadd a b
