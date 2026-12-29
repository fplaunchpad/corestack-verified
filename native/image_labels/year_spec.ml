(* Labels from the images themselves: entries 88 to 92 and 171 of rule_4.md, and 87 for a given slope. Definition.

   The questions are [7 y zone cloud n m s i start] with [n] figures, [m] steps, [s] images of Sentinel-2 and [i] of Dynamic World; [8 gap dry y zone cloud r s i] with [r] images of
   Sentinel-1, [s] and [i], where [cloud] is the share of clouds from which on an image of Sentinel-2 does not count; and [9 y glc0 glc1 sat last from_world from_sat a b c bands gap zone i] with [i] images. What comes from the images stands in the answer
   in front of what follows from it. *)
open Bigint
open Word_spec
open Cell_spec
open Window_spec
open Row_spec
open Vote_spec
open Step_spec
open Image_spec

(* {1 A label by steps}  The figures are 1 the most frequent class, 2 the wet index, 3 green, and the given ones from 4 on. Refusals: those of section 4, and then those of the images. *)

let[@def] label_reply (l : word list) : t option list =
  match l with
  | _ :: Word (Some y) :: Word (Some zone) :: Word (Some cloud) :: Word (Some n) :: Word (Some m) :: Word (Some s) :: Word (Some i) :: Word start :: rest ->
    let later = past n rest in
    if not (0Z <= n && 0Z <= m && are_figures n rest && are_steps m later) then refuse 2Z
    else
      (match images_read 0Z s i (past_steps m later) with
       | None -> refuse 2Z
       | Some x ->
         let given = figures_of n rest in let steps = steps_of m later in
         if not (n + 3Z <= 100Z && m <= 100Z) then refuse 13Z
         else if not (is_class start) then refuse 27Z
         else if not (all_between (-1_000_000_000_000Z) 1_000_000_000_000Z given) then refuse 28Z
         else if not (all_steps (n + 3Z) steps) then refuse 29Z
         else
           let why = images_refusal y zone cloud 0Z s i x in
           if why <> 0Z then refuse why
           else
             let w = label_year y in let usual = (usual_in zone w x.world).class_is in let wet = top_index true cloud zone w x.scenes in let green = top_index false cloud zone w x.scenes in
             Some 0Z :: usual :: wet :: green :: steps_answer start (usual :: wet :: green :: given) steps)
  | _ -> refuse 2Z

(* {1 Water}  The 12 votes from July on and the wet index, and then the answer of section 7. *)

let[@def] four_put (l : t option list) (rest : t option list) : t option list = match l with [ a; b; c; d ] -> a :: b :: c :: d :: rest | _ -> rest
let[@def] water_images_reply (l : word list) : t option list =
  match l with
  | _ :: Word (Some gap) :: Word (Some dry) :: Word (Some y) :: Word (Some zone) :: Word (Some cloud) :: Word (Some r) :: Word (Some s) :: Word (Some i) :: rest ->
    if not (from_to 0Z gap 3Z && from_to 0Z dry 1Z) then refuse 2Z
    else
      (match images_read r s i rest with
       | None -> refuse 2Z
       | Some x ->
         let why = images_refusal y zone cloud r s i x in
         if why <> 0Z then refuse why
         else
           let k = count_of y 7Z in let first = four_months true zone k x.radar in let second = four_months false zone (k + 4Z) x.world in let third = four_months false zone (k + 8Z) x.world in
           let index = top_index true cloud zone (label_year y) x.scenes in
           Some 0Z :: four_put first (four_put second (four_put third (index :: Water_spec.water_answer gap dry index first second third))))
  | _ -> refuse 2Z

(* {1 Trees}  The most frequent class of Dynamic World, and then the answer of section 8. *)

let[@def] trees_images_reply (l : word list) : t option list =
  match l with
  | _ :: rest ->
    (match Tree_spec.trees_of rest, past 12Z rest with
     | Some q, Word (Some zone) :: Word (Some i) :: more ->
       (match images_read 0Z 0Z i more with
        | None -> refuse 2Z
        | Some x ->
          let why = Tree_spec.trees_refusal q None in
          if why <> 0Z then refuse why
          else
            let why = images_refusal q.y zone 0Z 0Z 0Z i x in
            if why <> 0Z then refuse why else let world = (usual_in zone (year_window q.y) x.world).class_is in Some 0Z :: world :: Tree_spec.trees_answer q world)
     | _ -> refuse 2Z)
  | [] -> refuse 2Z
