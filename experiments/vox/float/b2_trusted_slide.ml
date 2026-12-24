external fadd : float -> float -> float @@ total = "%addfloat"
external fsub : float -> float -> float @@ total = "%subfloat"
external fge : float -> float -> bool @@ total = "%greaterequal"
let slide (a : float) (b : float) (c : float) (total : {t : float | t === fadd a b}) :
  {t : float | t === fadd b c} = fsub (fadd total c) a
