external fadd : float -> float -> float @@ total = "%addfloat"
external fsub : float -> float -> float @@ total = "%subfloat"
external fge : float -> float -> bool @@ total = "%greaterequal"
let[@def] ge0 (a : float) = fge a 0.
let checked (a : float) : {t : float | ge0 t} =
  let t : {t : float | ge0 t} = assume_ a in t
