(* The default profile as section 3a and section 6 of the rule give it, label by label.

   [default.ml] holds tables: limits in order, with a mark for each. Here a value goes
   straight to its label, from the best or the worst end, in the units of the rule. The laws
   at the end of [default.ml] show that both say the same for every value and every code. *)

(* Ten-thousandths in one unit, and in a tenth and a hundredth of it. *)
let[@def transparent] whole (n : int) = 10_000 * n
let[@def transparent] tenths (n : int) = 1_000 * n
let[@def transparent] hundredths (n : int) = 100 * n

(* {1 Measured values}  -1 for unlisted. *)

let[@def] rain (v : int) =   (* mm a year *)
  if whole 2000 < v then 1 else if whole 1500 < v then 2 else if whole 1300 < v then 3 else if whole 1000 < v then 4 else 5

let[@def] temperature (v : int) =   (* degrees Celsius *)
  if whole 20 < v then 1 else if whole 15 < v then 2 else if whole 10 < v then 3 else if whole 5 < v then 4 else 5

let[@def] aridity (v : int) =   (* the index x 10,000 *)
  if whole 35_000 < v then 1 else if whole 15_000 < v then 2 else if whole 10_000 < v then 3 else if whole 5_000 < v then 4 else 5

let[@def] evapotranspiration (v : int) =   (* mm a year *)
  if whole 1450 < v then 1 else if whole 1250 < v then 2 else if whole 1100 < v then 3 else if whole 1000 < v then 4 else 5

let[@def] ph (v : int) =
  if tenths 55 < v && v < tenths 72 then 1
  else if tenths 46 < v && v <= tenths 55 then 2
  else if tenths 72 <= v && v < tenths 74 then 2
  else if tenths 74 <= v && v < tenths 76 then 3
  else 5

let[@def] topsoil_carbon (v : int) =   (* percent *)
  if hundredths 371 <= v then 5 else if whole 2 < v then 1 else if whole 1 < v then 2 else if tenths 6 < v then 3 else 4

let[@def] subsoil_carbon (v : int) =
  if hundredths 103 <= v then 5 else if tenths 6 < v then 1 else if tenths 4 < v then 2 else if tenths 2 < v then 3 else 4

let[@def] topsoil_cec (v : int) =   (* cmol/kg *)
  if whole 26 <= v then 5 else if whole 13 < v then 1 else if whole 10 < v then 2 else if whole 5 < v then 3 else 4

let[@def] subsoil_cec (v : int) =
  if whole 10 < v then 1 else if whole 5 < v then 2 else if whole 1 < v then 3 else 4

let[@def] topsoil_density (v : int) =   (* kg/dm3 *)
  if hundredths 148 <= v then 4 else if hundredths 144 <= v then 3 else if hundredths 140 <= v then 2 else 1

let[@def] subsoil_density (v : int) =
  if hundredths 166 <= v then 5 else if hundredths 158 <= v then 4 else if hundredths 140 <= v then 3
  else if hundredths 120 <= v then 2 else 1

let[@def] elevation (v : int) =   (* m *)
  if whole 4500 <= v then 5 else if whole 3500 <= v then 4 else if whole 2200 <= v then 3 else if whole 1500 <= v then 2 else 1

let[@def] slope (v : int) =   (* degrees *)
  if whole 20 <= v then 5 else if whole 15 <= v then 4 else if whole 10 <= v then 3 else if whole 5 <= v then 2
  else if 0 <= v then 1 else -1

(* From 67.5 to 292.5 degrees is best, the rest of the circle is 3. *)
let[@def] aspect (v : int) =
  if v < 0 || whole 360 < v then -1 else if tenths 675 <= v && v < tenths 2925 then 1 else 3

let[@def] ndvi (v : int) =
  if tenths 9 < v then -1 else if tenths 6 < v then 1 else if tenths 4 < v then 2 else if tenths 2 < v then 3
  else if tenths 1 < v then 4 else 5

(* Map [k], in the order of the inputs. *)
let[@def] value (k : int) (v : int) =
  if k = 0 then rain v else if k = 1 then temperature v else if k = 2 then aridity v else if k = 3 then evapotranspiration v
  else if k = 4 then ph v else if k = 5 then topsoil_carbon v else if k = 6 then topsoil_cec v else if k = 7 then topsoil_density v
  else if k = 8 then ph v else if k = 9 then subsoil_carbon v else if k = 10 then subsoil_cec v else if k = 11 then subsoil_density v
  else if k = 12 then elevation v else if k = 13 then slope v else if k = 14 then aspect v else ndvi v

(* {1 Distances}  [n] squared pixels of [a] cm2. *)

module Metres = struct
  open Bigint
  let[@def] at_least (n : int) (a : int) (m : int) = of_int m * of_int m * of_int 10_000 <= of_int n * of_int a
end

let[@def] distance (n : int) (a : int) =
  if Metres.at_least n a 240 then 5 else if Metres.at_least n a 180 then 4 else if Metres.at_least n a 120 then 3
  else if Metres.at_least n a 60 then 2 else 1

(* {1 The worst label of a table} *)

let[@def] worst (k : int) = if k = 14 then 3 else if k = 7 || k = 10 then 4 else 5
let[@def] worst_code (k : int) = if k = 2 then 4 else 5

(* {1 Codes}  Which codes have each label. *)

let[@def] code (k : int) (c : int) =
  if k = 0 then      (* texture of the topsoil *)
    (if c = 3 then 1 else if c = 2 then 2 else if c = 1 then 3 else if c = 0 then 5 else -1)
  else if k = 1 then (* texture of the subsoil *)
    (if c = 5 || c = 7 || c = 9 then 1 else if c = 4 || c = 12 then 2 else if c = 1 || c = 3 || c = 10 then 3
     else if c = 0 || c = 2 || c = 6 || c = 8 || c = 11 || c = 13 then 5 else -1)
  else if k = 2 then (* drainage *)
    (if c = 4 then 1 else if c = 3 || c = 5 || c = 6 then 2 else if c = 2 then 3 else if c = 0 || c = 1 then 4 else -1)
  else if k = 3 then (* available water *)
    (if c = 1 || c = 2 then 1 else if c = 3 || c = 4 then 2 else if c = 5 then 3 else if c = 6 then 4
     else if c = 0 || c = 7 then 5 else -1)
  else               (* land cover *)
    (if c = 7 || c = 12 then 1 else if 0 <= c && c <= 12 then 5 else -1)
