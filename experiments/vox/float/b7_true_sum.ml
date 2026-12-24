external fadd : float -> float -> float @@ total = "%addfloat"
external fge : float -> float -> bool @@ total = "%greaterequal"
(* True of IEEE addition. *)
let sum (zero : float) (a : {x : float | fge x zero}) (b : {x : float | fge x zero})
    (_ : {u : unit | fadd zero zero === zero}) : {t : float | fge t zero} = fadd a b
