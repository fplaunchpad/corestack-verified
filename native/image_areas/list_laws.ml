(* Lists of pixels with weights of 1 or more: how their numbers and sums compare. *)
open Group_spec

let[@def] rec fair (l : pixel list) : bool = match l with [] -> true | p :: later -> Bigint.( <= ) 1Z p.weight && fair later
let rec (sums_above @ total) (l : {l : pixel list | fair l}) : {u : unit | Bigint.( <= ) 0Z (size l) && Bigint.( <= ) (size l) (weights l) && Bigint.equal (size l) 0Z === (l === [])} =
  fair_def l; size_def l; weights_def l; match l with [] -> () | _ :: later -> sums_above later
let rec (members_less @ total) (g : group) (l : {l : pixel list | fair l}) : {u : unit | fair (members g l) && Bigint.( <= ) (size (members g l)) (size l) && Bigint.( <= ) (weights (members g l)) (weights l)} =
  fair_def l; members_def g l; size_def l; weights_def l;
  match l with [] -> () | p :: later -> members_less g later; if is_member g p then begin let r = p :: members g later in fair_def r; size_def r; weights_def r end else ()
let rec (knowns_less @ total) (l : {l : pixel list | fair l}) : {u : unit | fair (knowns l) && Bigint.( <= ) (size (knowns l)) (size l) && Bigint.( <= ) (weights (knowns l)) (weights l)} =
  fair_def l; knowns_def l; size_def l; weights_def l;
  match l with [] -> () | p :: later -> knowns_less later; (match p.value with None -> () | Some _ -> let r = p :: knowns later in fair_def r; size_def r; weights_def r)
let (tally_range @ total) (g : group) (l : {l : pixel list | fair l}) :
    {u : unit | let t = tally_of g l in Bigint.( <= ) 0Z t.k && Bigint.( <= ) t.k t.m && Bigint.( <= ) t.k t.ks && Bigint.( <= ) t.ks t.s && Bigint.( <= ) t.m t.s && Bigint.( <= ) t.m (size l) && Bigint.( <= ) t.s (weights l)} =
  tally_of_def g l; members_less g l; let own = members g l in knowns_less own; sums_above own; sums_above (knowns own)
let (reason_range @ total) (least : Bigint.t) (n : Bigint.t) (t : tally) : {u : unit | let r = reason least n t in 0 <= r && r <= 4} = reason_def least n t
