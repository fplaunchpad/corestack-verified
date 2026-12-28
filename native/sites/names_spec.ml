(* The names of the classes and the codes that they stand for: sections 4, 6 and 7 of the rule. Definition. A name is a list of characters, each as its
   number in Unicode. *)

(* {1 The names}  Of each table in the order of the rule, the first is number 0. Behind the last there is the empty text. *)

(* Texture of the topsoil. *)
let[@def] topsoil (j : int) : int list =
  if j = 0 then [ 67; 111; 97; 114; 115; 101 ] (* Coarse *)
  else if j = 1 then [ 77; 101; 100; 105; 117; 109 ] (* Medium *)
  else if j = 2 then [ 70; 105; 110; 101 ] (* Fine *)
  else []
(* Texture of the subsoil. *)
let[@def] subsoil (j : int) : int list =
  if j = 0 then [ 67; 108; 97; 121; 32; 40; 104; 101; 97; 118; 121; 41 ] (* Clay (heavy) *)
  else if j = 1 then [ 83; 105; 108; 116; 121; 32; 99; 108; 97; 121 ] (* Silty clay *)
  else if j = 2 then [ 67; 108; 97; 121 ] (* Clay *)
  else if j = 3 then [ 83; 105; 108; 116; 121; 32; 99; 108; 97; 121; 32; 108; 111; 97; 109 ] (* Silty clay loam *)
  else if j = 4 then [ 67; 108; 97; 121; 32; 108; 111; 97; 109 ] (* Clay loam *)
  else if j = 5 then [ 83; 105; 108; 116 ] (* Silt *)
  else if j = 6 then [ 83; 105; 108; 116; 32; 108; 111; 97; 109 ] (* Silt loam *)
  else if j = 7 then [ 83; 97; 110; 100; 121; 32; 99; 108; 97; 121 ] (* Sandy clay *)
  else if j = 8 then [ 76; 111; 97; 109 ] (* Loam *)
  else if j = 9 then [ 83; 97; 110; 100; 121; 32; 99; 108; 97; 121; 32; 108; 111; 97; 109 ] (* Sandy clay loam *)
  else if j = 10 then [ 83; 97; 110; 100; 121; 32; 108; 111; 97; 109 ] (* Sandy loam *)
  else if j = 11 then [ 76; 111; 97; 109; 121; 32; 115; 97; 110; 100 ] (* Loamy sand *)
  else if j = 12 then [ 83; 97; 110; 100 ] (* Sand *)
  else []
(* Available water, in mm per m. *)
let[@def] water (j : int) : int list =
  if j = 0 then [ 49; 53; 48 ] (* 150 *)
  else if j = 1 then [ 49; 50; 53 ] (* 125 *)
  else if j = 2 then [ 49; 48; 48 ] (* 100 *)
  else if j = 3 then [ 55; 53 ] (* 75 *)
  else if j = 4 then [ 53; 48 ] (* 50 *)
  else if j = 5 then [ 49; 53 ] (* 15 *)
  else if j = 6 then [ 48 ] (* 0 *)
  else []
(* Drainage. *)
let[@def] drainage (j : int) : int list =
  if j = 0 then [ 69; 120; 99; 101; 115; 115; 105; 118; 101; 108; 121; 32; 100; 114; 97; 105; 110; 101; 100 ] (* Excessively drained *)
  else if j = 1 then [ 83; 111; 109; 101; 119; 104; 97; 116; 32; 101; 120; 99; 101; 115; 115; 105; 118; 101; 108; 121; 32; 100; 114; 97; 105; 110; 101; 100 ] (* Somewhat excessively drained *)
  else if j = 2 then [ 87; 101; 108; 108; 32; 100; 114; 97; 105; 110; 101; 100 ] (* Well drained *)
  else if j = 3 then [ 77; 111; 100; 101; 114; 97; 116; 101; 108; 121; 32; 119; 101; 108; 108; 32; 100; 114; 97; 105; 110; 101; 100 ] (* Moderately well drained *)
  else if j = 4 then [ 73; 109; 112; 101; 114; 102; 101; 99; 116; 108; 121; 32; 100; 114; 97; 105; 110; 101; 100 ] (* Imperfectly drained *)
  else if j = 5 then [ 80; 111; 111; 114; 108; 121; 32; 100; 114; 97; 105; 110; 101; 100 ] (* Poorly drained *)
  else if j = 6 then [ 86; 101; 114; 121; 32; 112; 111; 111; 114; 108; 121; 32; 100; 114; 97; 105; 110; 101; 100 ] (* Very poorly drained *)
  else []
(* The directions. *)
let[@def] ways (j : int) : int list =
  if j = 0 then [ 78; 111; 114; 116; 104 ] (* North *)
  else if j = 1 then [ 78; 111; 114; 116; 104; 101; 97; 115; 116 ] (* Northeast *)
  else if j = 2 then [ 69; 97; 115; 116 ] (* East *)
  else if j = 3 then [ 83; 111; 117; 116; 104; 101; 97; 115; 116 ] (* Southeast *)
  else if j = 4 then [ 83; 111; 117; 116; 104 ] (* South *)
  else if j = 5 then [ 83; 111; 117; 116; 104; 119; 101; 115; 116 ] (* Southwest *)
  else if j = 6 then [ 87; 101; 115; 116 ] (* West *)
  else if j = 7 then [ 78; 111; 114; 116; 104; 119; 101; 115; 116 ] (* Northwest *)
  else []
(* Land cover. *)
let[@def] cover (j : int) : int list =
  if j = 0 then [ 70; 111; 114; 101; 115; 116 ] (* Forest *)
  else if j = 1 then [ 71; 114; 97; 115; 115; 108; 97; 110; 100 ] (* Grassland *)
  else if j = 2 then [ 70; 108; 111; 111; 100; 101; 100; 32; 118; 101; 103; 101; 116; 97; 116; 105; 111; 110 ] (* Flooded vegetation *)
  else if j = 3 then [ 67; 114; 111; 112; 108; 97; 110; 100 ] (* Cropland *)
  else if j = 4 then [ 83; 104; 114; 117; 98; 32; 97; 110; 100; 32; 115; 99; 114; 117; 98 ] (* Shrub and scrub *)
  else if j = 5 then [ 66; 97; 114; 101; 32; 103; 114; 111; 117; 110; 100 ] (* Bare ground *)
  else if j = 6 then [ 83; 110; 111; 119; 32; 97; 110; 100; 32; 105; 99; 101 ] (* Snow and ice *)
  else []

(* {1 The tables}  1 topsoil, 2 subsoil, 3 water; 4, 5 and 6 are the drainage with [from0], [from1] and [turned]; 7 the directions, 8 the land cover. *)

let[@def] label (t : int) (j : int) : int list =
  if t = 1 then topsoil j else if t = 2 then subsoil j else if t = 3 then water j else if 4 <= t && t <= 6 then drainage j else if t = 7 then ways j else if t = 8 then cover j else []
let[@def] labels (t : int) : int = if t = 1 then 3 else if t = 2 then 13 else if t = 7 then 8 else if 3 <= t && t <= 8 then 7 else 0
(* The codes of a table are the whole numbers from the first to the last. *)
let[@def] first_code (t : int) : int = if t = 4 || t = 7 then 0 else if t = 8 then 5 else 1
let[@def] last_code (t : int) : int = if t = 1 then 3 else if t = 2 then 13 else if t = 4 then 6 else if t = 8 then 12 else 7
(* Name [j] stands for code [c]. *)
let[@def] stands (t : int) (j : int) (c : int) : bool =
  if t = 6 then c = 7 - j
  else if t = 4 || t = 7 then c = j
  else if t = 8 then
    (if j = 0 || j = 2 then c = 6 else if j = 1 || j = 4 then c = 12 else if j = 3 then c = 5 || (8 <= c && c <= 11) else j = 5 && c = 7)
  else c = j + 1

(* {1 The name of a class} *)

let[@def] in_table (t : int) (c : int) : bool = first_code t <= c && c <= last_code t
(* The name of a code of the tables 1 to 6. *)
let[@def] class_name (t : int) (c : int) : int list = label t (if t = 6 then 7 - c else if t = 4 then c else c - 1)
(* Available water of a class, in mm per m. *)
let[@def] millimetres (c : int) : Bigint.t =
  if c = 1 then 150Z else if c = 2 then 125Z else if c = 3 then 100Z else if c = 4 then 75Z else if c = 5 then 50Z else if c = 6 then 15Z else 0Z
