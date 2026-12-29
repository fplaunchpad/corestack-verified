(* Section 17 of the rule: which entry of the catalogue a line asks. Definition. *)
open Bigint
open Word_spec

let[@def] entry_reply (l : word list) : t option list =
  match l with
  | _ :: Word (Some e) :: _ ->
    if e = 297Z then Rain_spec.rain_reply l
    else if e = 298Z then Apart_spec.apart_reply l
    else if e = 300Z then Advice_spec.advice_reply l
    else if e = 304Z then Crops_spec.crops_reply l
    else if e = 305Z then Bodies_spec.bodies_reply l
    else if e = 306Z then Surface_spec.surface_reply l
    else if e = 307Z then Ground_spec.ground_reply l
    else if e = 308Z then Seasons_spec.seasons_reply l
    else if e = 311Z then Stress_spec.stress_reply l
    else if e = 312Z then Weighted_spec.weighted_reply l
    else if e = 313Z then Landform_spec.landform_reply l
    else if e = 316Z then Risk_spec.risk_reply l
    else Cell_spec.refuse 2Z
  | _ -> Cell_spec.refuse 2Z
