(* The names a second time: letters by their place in the alphabet, and a name by the codes that it stands for. Nothing of names_spec.ml is used. *)

let[@def transparent] small (n : int) : int = 96 + n
let[@def transparent] capital (n : int) : int = 64 + n
let[@def transparent] figure (n : int) : int = 48 + n
let[@def transparent] blank (u : unit) : int = 32
let[@def transparent] opening (u : unit) : int = 40
let[@def transparent] closing (u : unit) : int = 41

(* {1 The name of a code}  Tables: 1 topsoil, 2 subsoil, 3 available water, 4 to 6 drainage with 0, 1 or 2 as the choice, 7 directions, 8 land cover. *)

(* Coarse to fine. *)
let[@def] coarse_to_fine (c : Bigint.t) : int list =
  if Bigint.equal c 1Z then capital 3 :: small 15 :: small 1 :: small 18 :: small 19 :: small 5 :: []
  else if Bigint.equal c 2Z then capital 13 :: small 5 :: small 4 :: small 9 :: small 21 :: small 13 :: []
  else if Bigint.equal c 3Z then capital 6 :: small 9 :: small 14 :: small 5 :: []
  else []
(* Heavy clay to sand. *)
let[@def] clay_to_sand (c : Bigint.t) : int list =
  if Bigint.equal c 1Z then capital 3 :: small 12 :: small 1 :: small 25 :: blank () :: opening () :: small 8 :: small 5 :: small 1 :: small 22 :: small 25 :: closing () :: []
  else if Bigint.equal c 2Z then capital 19 :: small 9 :: small 12 :: small 20 :: small 25 :: blank () :: small 3 :: small 12 :: small 1 :: small 25 :: []
  else if Bigint.equal c 3Z then capital 3 :: small 12 :: small 1 :: small 25 :: []
  else if Bigint.equal c 4Z then capital 19 :: small 9 :: small 12 :: small 20 :: small 25 :: blank () :: small 3 :: small 12 :: small 1 :: small 25 :: blank () :: small 12 :: small 15 :: small 1 :: small 13 :: []
  else if Bigint.equal c 5Z then capital 3 :: small 12 :: small 1 :: small 25 :: blank () :: small 12 :: small 15 :: small 1 :: small 13 :: []
  else if Bigint.equal c 6Z then capital 19 :: small 9 :: small 12 :: small 20 :: []
  else if Bigint.equal c 7Z then capital 19 :: small 9 :: small 12 :: small 20 :: blank () :: small 12 :: small 15 :: small 1 :: small 13 :: []
  else if Bigint.equal c 8Z then capital 19 :: small 1 :: small 14 :: small 4 :: small 25 :: blank () :: small 3 :: small 12 :: small 1 :: small 25 :: []
  else if Bigint.equal c 9Z then capital 12 :: small 15 :: small 1 :: small 13 :: []
  else if Bigint.equal c 10Z then capital 19 :: small 1 :: small 14 :: small 4 :: small 25 :: blank () :: small 3 :: small 12 :: small 1 :: small 25 :: blank () :: small 12 :: small 15 :: small 1 :: small 13 :: []
  else if Bigint.equal c 11Z then capital 19 :: small 1 :: small 14 :: small 4 :: small 25 :: blank () :: small 12 :: small 15 :: small 1 :: small 13 :: []
  else if Bigint.equal c 12Z then capital 12 :: small 15 :: small 1 :: small 13 :: small 25 :: blank () :: small 19 :: small 1 :: small 14 :: small 4 :: []
  else if Bigint.equal c 13Z then capital 19 :: small 1 :: small 14 :: small 4 :: []
  else []
(* Mm per m. *)
let[@def] moisture (c : Bigint.t) : int list =
  if Bigint.equal c 1Z then figure 1 :: figure 5 :: figure 0 :: []
  else if Bigint.equal c 2Z then figure 1 :: figure 2 :: figure 5 :: []
  else if Bigint.equal c 3Z then figure 1 :: figure 0 :: figure 0 :: []
  else if Bigint.equal c 4Z then figure 7 :: figure 5 :: []
  else if Bigint.equal c 5Z then figure 5 :: figure 0 :: []
  else if Bigint.equal c 6Z then figure 1 :: figure 5 :: []
  else if Bigint.equal c 7Z then figure 0 :: []
  else []
(* From the driest, which has rank 1, to the wettest. *)
let[@def] dry_to_wet (rank : Bigint.t) : int list =
  if Bigint.equal rank 1Z then capital 5 :: small 24 :: small 3 :: small 5 :: small 19 :: small 19 :: small 9 :: small 22 :: small 5 :: small 12 :: small 25 :: blank () :: small 4 :: small 18 :: small 1 :: small 9 :: small 14 :: small 5 :: small 4 :: []
  else if Bigint.equal rank 2Z then capital 19 :: small 15 :: small 13 :: small 5 :: small 23 :: small 8 :: small 1 :: small 20 :: blank () :: small 5 :: small 24 :: small 3 :: small 5 :: small 19 :: small 19 :: small 9 :: small 22 :: small 5 :: small 12 :: small 25 :: blank () :: small 4 :: small 18 :: small 1 :: small 9 :: small 14 :: small 5 :: small 4 :: []
  else if Bigint.equal rank 3Z then capital 23 :: small 5 :: small 12 :: small 12 :: blank () :: small 4 :: small 18 :: small 1 :: small 9 :: small 14 :: small 5 :: small 4 :: []
  else if Bigint.equal rank 4Z then capital 13 :: small 15 :: small 4 :: small 5 :: small 18 :: small 1 :: small 20 :: small 5 :: small 12 :: small 25 :: blank () :: small 23 :: small 5 :: small 12 :: small 12 :: blank () :: small 4 :: small 18 :: small 1 :: small 9 :: small 14 :: small 5 :: small 4 :: []
  else if Bigint.equal rank 5Z then capital 9 :: small 13 :: small 16 :: small 5 :: small 18 :: small 6 :: small 5 :: small 3 :: small 20 :: small 12 :: small 25 :: blank () :: small 4 :: small 18 :: small 1 :: small 9 :: small 14 :: small 5 :: small 4 :: []
  else if Bigint.equal rank 6Z then capital 16 :: small 15 :: small 15 :: small 18 :: small 12 :: small 25 :: blank () :: small 4 :: small 18 :: small 1 :: small 9 :: small 14 :: small 5 :: small 4 :: []
  else if Bigint.equal rank 7Z then capital 22 :: small 5 :: small 18 :: small 25 :: blank () :: small 16 :: small 15 :: small 15 :: small 18 :: small 12 :: small 25 :: blank () :: small 4 :: small 18 :: small 1 :: small 9 :: small 14 :: small 5 :: small 4 :: []
  else []
(* Clockwise from north. *)
let[@def] compass (c : Bigint.t) : int list =
  if Bigint.equal c 0Z then capital 14 :: small 15 :: small 18 :: small 20 :: small 8 :: []
  else if Bigint.equal c 1Z then capital 14 :: small 15 :: small 18 :: small 20 :: small 8 :: small 5 :: small 1 :: small 19 :: small 20 :: []
  else if Bigint.equal c 2Z then capital 5 :: small 1 :: small 19 :: small 20 :: []
  else if Bigint.equal c 3Z then capital 19 :: small 15 :: small 21 :: small 20 :: small 8 :: small 5 :: small 1 :: small 19 :: small 20 :: []
  else if Bigint.equal c 4Z then capital 19 :: small 15 :: small 21 :: small 20 :: small 8 :: []
  else if Bigint.equal c 5Z then capital 19 :: small 15 :: small 21 :: small 20 :: small 8 :: small 23 :: small 5 :: small 19 :: small 20 :: []
  else if Bigint.equal c 6Z then capital 23 :: small 5 :: small 19 :: small 20 :: []
  else if Bigint.equal c 7Z then capital 14 :: small 15 :: small 18 :: small 20 :: small 8 :: small 23 :: small 5 :: small 19 :: small 20 :: []
  else []

(* The rank of the drainage goes up with the code in the first two tables, and down in the third. *)
let[@def] code_name (table : int) (c : Bigint.t) : int list =
  if table = 1 then coarse_to_fine c else if table = 2 then clay_to_sand c else if table = 3 then moisture c
  else if table = 4 then dry_to_wet (Bigint.add c 1Z) else if table = 5 then dry_to_wet c else if table = 6 then dry_to_wet (Bigint.sub 8Z c)
  else if table = 7 then compass c else []
let[@def] has_code (table : int) (c : Bigint.t) : bool =
  let from_to (a : Bigint.t) (z : Bigint.t) = Bigint.( <= ) a c && Bigint.( <= ) c z in
  if table = 1 then from_to 1Z 3Z else if table = 2 then from_to 1Z 13Z else if table = 4 then from_to 0Z 6Z else if table = 7 then from_to 0Z 7Z else if table = 8 then from_to 5Z 12Z else from_to 1Z 7Z
(* What the name of the available water says. *)
let[@def] water_of (c : Bigint.t) : Bigint.t =
  if Bigint.equal c 7Z then 0Z else if Bigint.equal c 6Z then 15Z else if Bigint.equal c 5Z then 50Z else if Bigint.equal c 4Z then 75Z else if Bigint.equal c 3Z then 100Z else if Bigint.equal c 2Z then 125Z else 150Z

(* {1 Land cover}  Name [j], from 1 on, and the codes that it stands for. *)

(* The names in the order of the rule. *)
let[@def] land_name (j : Bigint.t) : int list =
  if Bigint.equal j 1Z then capital 6 :: small 15 :: small 18 :: small 5 :: small 19 :: small 20 :: []
  else if Bigint.equal j 2Z then capital 7 :: small 18 :: small 1 :: small 19 :: small 19 :: small 12 :: small 1 :: small 14 :: small 4 :: []
  else if Bigint.equal j 3Z then capital 6 :: small 12 :: small 15 :: small 15 :: small 4 :: small 5 :: small 4 :: blank () :: small 22 :: small 5 :: small 7 :: small 5 :: small 20 :: small 1 :: small 20 :: small 9 :: small 15 :: small 14 :: []
  else if Bigint.equal j 4Z then capital 3 :: small 18 :: small 15 :: small 16 :: small 12 :: small 1 :: small 14 :: small 4 :: []
  else if Bigint.equal j 5Z then capital 19 :: small 8 :: small 18 :: small 21 :: small 2 :: blank () :: small 1 :: small 14 :: small 4 :: blank () :: small 19 :: small 3 :: small 18 :: small 21 :: small 2 :: []
  else if Bigint.equal j 6Z then capital 2 :: small 1 :: small 18 :: small 5 :: blank () :: small 7 :: small 18 :: small 15 :: small 21 :: small 14 :: small 4 :: []
  else if Bigint.equal j 7Z then capital 19 :: small 14 :: small 15 :: small 23 :: blank () :: small 1 :: small 14 :: small 4 :: blank () :: small 9 :: small 3 :: small 5 :: []
  else []
let[@def] land_code (j : Bigint.t) (c : Bigint.t) : bool =
  if Bigint.equal c 6Z then Bigint.equal j 1Z || Bigint.equal j 3Z else if Bigint.equal c 12Z then Bigint.equal j 2Z || Bigint.equal j 5Z else if Bigint.equal c 7Z then Bigint.equal j 6Z
  else Bigint.equal j 4Z && (Bigint.equal c 5Z || Bigint.equal c 8Z || Bigint.equal c 9Z || Bigint.equal c 10Z || Bigint.equal c 11Z)

(* {1 Single words} *)

(* The same characters in the same order. *)
let[@def] rec same_text (v : int list) (w : int list) : bool = match v with [] -> (match w with [] -> true | _ -> false) | x :: v -> (match w with y :: w -> same_text v w && x = y | [] -> false)


let[@def] topsoil_word (u : unit) : int list = small 20 :: small 15 :: small 16 :: small 19 :: small 15 :: small 9 :: small 12 :: []
let[@def] subsoil_word (u : unit) : int list = small 19 :: small 21 :: small 2 :: small 19 :: small 15 :: small 9 :: small 12 :: []
let[@def] water_word (u : unit) : int list = small 23 :: small 1 :: small 20 :: small 5 :: small 18 :: []
let[@def] drainage_word (u : unit) : int list = small 4 :: small 18 :: small 1 :: small 9 :: small 14 :: small 1 :: small 7 :: small 5 :: []
let[@def] aspect_word (u : unit) : int list = small 1 :: small 19 :: small 16 :: small 5 :: small 3 :: small 20 :: []
let[@def] land_word (u : unit) : int list = small 12 :: small 1 :: small 14 :: small 4 :: []
let[@def] flat_word (u : unit) : int list = small 6 :: small 12 :: small 1 :: small 20 :: []
