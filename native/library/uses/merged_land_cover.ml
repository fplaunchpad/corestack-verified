(* Entry 94, lulc-hierarchical-merge: one class of land from maps that are read in turn. 0 has no
   label yet, and -1 is a masked pixel. *)
open Values

let final = { Codes.first = -1; answers = [: -1; 0; 1; 2; 3; 4; 0; 6; 7; 8; 9; 10; 11; 12 :]; other = 0 }

(* Every label is as good as another, so the first one wins. *)
let[@def] labelled : int iarray @ immutable total -> (int -> int) @ total = fun maps i -> if 1 <= item maps i then 1 else 0
let[@def] no_key (i : int) = 0
let rule : Best.rule = { Best.largest = true; tie = Best.First; range = { low = 1; high = 1 } }

(* [maps] are the labels of built-up land, water, bare land, and crops and trees. A pixel that is
   masked in the first map stays masked. *)
let[@def] label (maps : int iarray @ total) =
  let i : int = Best.best rule (labelled maps) no_key 4 in
  if item maps 0 < 0 then -1 else if i < 0 then 0 else item maps i

(* Cropland, 5, takes the class of its number of crops. One crop, 8, on land that is mostly
   shrub in the other map, 5, is shrub, 12. *)
let[@def] merged (maps : int iarray @ total) (crops : int) (usual : int) =
  let l : int = label maps in
  let l : int = if l = 5 && 0 <= crops then crops else l in
  Codes.answer final (if l = 8 && usual = 5 then 12 else l)

let (merged_of @ total) (maps : int iarray) (crops : int) (usual : int) : {c : int | c = merged maps crops usual} =
  ghost_ (merged_def maps crops usual; label_def maps);
  let score = labelled maps in
  let i = Best.best_of rule score no_key 4 in
  let l = if get maps 0 < 0 then -1 else if i < 0 then 0 else get maps i in
  let l = if l = 5 && 0 <= crops then crops else l in
  Codes.look_up final (if l = 8 && usual = 5 then 12 else l)
