(* A feature against a limit: both statements say the same for each of the 26. *)
open Bigint
open Word_spec
open Asked_spec
open Forest_spec
open Plain_range
open Plain_forest
open Weather_laws

let (root_is @ total) (red : t) (near : t) (limit : t) : {u : unit | Root_spec.root_at_most red near limit === not (root_above red near limit)} =
  Root_spec.root_at_most_def red near limit; root_above_def red near limit;
  let s = ghost_ ((2Z * near + 1Z) * 1_000_000_000Z - 2Z * limit) in
  let _ : {u : unit | s * s - ((2Z * near - 1Z) * (2Z * near - 1Z) + 8Z * red) * 1_000_000_000_000_000_000Z = 4Z * (limit * limit - 1_000_000_000Z * (2Z * near + 1Z) * limit + 2_000_000_000_000_000_000Z * (near - red))} = () in ()
let (apart_is @ total) (u : {u : t | 0Z <= u}) (v : {v : t | 0Z <= v}) (limit : t) : {ok : unit | at_most_limit (apart u v) limit === not (apart_above u v limit)} = apart_def u v; at_most_limit_def (apart u v) limit; apart_above_def u v limit
let (root_told @ total) (red : t) (near : t) (limit : t) : {u : unit | at_most_limit (Root { red; near }) limit === not (root_above red near limit)} = at_most_limit_def (Root { red; near }) limit; root_is red near limit
let (adjusted_is @ total) (red : t) (near : t) (limit : t) : {u : unit | at_most_limit (adjusted red near) limit === not (limit * (2Z * near + 2Z * red + 1Z) < 3_000_000_000Z * near - 3_000_000_000Z * red)} =
  adjusted_def red near; at_most_limit_def (adjusted red near) limit
let (brightness_is @ total) (v : bands) (limit : t) :
    {u : unit | at_most_limit (brightness v) limit === not (1_016Z * limit < 1_000Z * (356_000_000Z * v.v1 + 130_000_000Z * v.v2 + 373_000_000Z * v.v3 + 85_000_000Z * v.v4 + 72_000_000Z * v.v5 - 18_000_000Z))} =
  brightness_def v; at_most_limit_def (brightness v) limit
let (warmth_is @ total) (heat : t) (limit : t) : {u : unit | at_most_limit (warmth heat) limit === not (limit < 3_418_020Z * heat + 149_000_000_000Z)} = warmth_def heat; at_most_limit_def (warmth heat) limit

(* The nine features of the pixel stand in front of the 17 quantities. *)
let (nine_are @ total) (v : bands) (l : feature_value list) (n : {n : t | 0Z <= n}) :
    {u : unit | feature_at n (nine v l) === (if n = 0Z then Root { red = v.v4; near = v.v5 } else if n = 1Z then apart v.v5 v.v6 else if n = 2Z then apart v.v5 v.v4 else if n = 3Z then apart v.v3 v.v5 else if n = 4Z then adjusted v.v4 v.v5
      else if n = 5Z then apart v.v6 v.v5 else if n = 6Z then apart v.v5 v.v7 else if n = 7Z then brightness v else if n = 8Z then warmth v.v8 else feature_at (n - 9Z) l)} =
  nine_def v l; let l8 = warmth v.v8 :: l in let l7 = brightness v :: l8 in let l6 = apart v.v5 v.v7 :: l7 in let l5 = apart v.v6 v.v5 :: l6 in let l4 = adjusted v.v4 v.v5 :: l5 in let l3 = apart v.v3 v.v5 :: l4 in let l2 = apart v.v5 v.v4 :: l3 in
  let l1 = apart v.v5 v.v6 :: l2 in feature_at_def n (nine v l); feature_at_def (n - 1Z) l1; feature_at_def (n - 2Z) l2; feature_at_def (n - 3Z) l3; feature_at_def (n - 4Z) l4; feature_at_def (n - 5Z) l5; feature_at_def (n - 6Z) l6; feature_at_def (n - 7Z) l7;
  feature_at_def (n - 8Z) l8

(* The bands are there, and none is below 0. *)
let[@def] is_stored (p : pixel) : bool = Range_spec.stored_in p.b3 && Range_spec.stored_in p.b4 && Range_spec.stored_in p.b5 && Range_spec.stored_in p.b6 && Range_spec.stored_in p.b7
let (bands_are @ total) (p : {p : pixel | is_stored p}) :
    {u : unit | match bands_of p with None -> some_unknown p | Some v -> not (some_unknown p) && v.v1 = band p.b1 && v.v2 = band p.b2 && v.v3 = band p.b3 && v.v4 = band p.b4 && v.v5 = band p.b5 && v.v6 = band p.b6 && v.v7 = band p.b7 && v.v8 = band p.heat
      && 0Z <= v.v3 && 0Z <= v.v4 && 0Z <= v.v5 && 0Z <= v.v6 && 0Z <= v.v7} =
  is_stored_def p; bands_of_def p; some_unknown_def p; is_unknown_def p.b1; is_unknown_def p.b2; is_unknown_def p.b3; is_unknown_def p.b4; is_unknown_def p.b5; is_unknown_def p.b6; is_unknown_def p.b7; is_unknown_def p.heat;
  band_def p.b1; band_def p.b2; band_def p.b3; band_def p.b4; band_def p.b5; band_def p.b6; band_def p.b7; band_def p.heat;
  Range_spec.stored_in_def p.b3; Range_spec.stored_in_def p.b4; Range_spec.stored_in_def p.b5; Range_spec.stored_in_def p.b6; Range_spec.stored_in_def p.b7;
  Range_spec.in_or_missing_def 0Z p.b3 65_535Z; Range_spec.in_or_missing_def 0Z p.b4 65_535Z; Range_spec.in_or_missing_def 0Z p.b5 65_535Z; Range_spec.in_or_missing_def 0Z p.b6 65_535Z; Range_spec.in_or_missing_def 0Z p.b7 65_535Z;
  Range_spec.in__def 0Z (band p.b3) 65_535Z; Range_spec.in__def 0Z (band p.b4) 65_535Z; Range_spec.in__def 0Z (band p.b5) 65_535Z; Range_spec.in__def 0Z (band p.b6) 65_535Z; Range_spec.in__def 0Z (band p.b7) 65_535Z

(* [f] are the features of the pixel: each answers a question as the second statement does. *)
let[@def] features_of (q : question) (p : pixel) : feature_value list option =
  match bands_of p with None -> None | Some v -> (match quantities_at q.leave (weights_of q.place p.x p.y) (day_of q) with None -> None | Some l -> Some (nine v l))
let (features_are @ total) (q : {q : question | is_even q}) (p : {p : pixel | is_stored p && is_inside q p}) (n : {n : t | 0Z <= n && n <= 25Z}) (limit : t) :
    {u : unit | match features_of q p with None -> some_unknown p || one_missing q p 17Z | Some f -> not (some_unknown p) && not (one_missing q p 17Z) && at_most_limit (feature_at n f) limit === not (is_above q p n limit)} =
  features_of_def q p; bands_are p; all_quantities q p (if n < 9Z then 0Z else n - 9Z) limit; is_above_def q p n limit;
  match bands_of p with
  | None -> ()
  | Some v ->
    (match quantities_at q.leave (weights_of q.place p.x p.y) (day_of q) with
      | None -> ()
      | Some l ->
        nine_are v l n;
        if n = 0Z then root_told v.v4 v.v5 limit else if n = 1Z then apart_is v.v5 v.v6 limit else if n = 2Z then apart_is v.v5 v.v4 limit else if n = 3Z then apart_is v.v3 v.v5 limit
        else if n = 4Z then adjusted_is v.v4 v.v5 limit else if n = 5Z then apart_is v.v6 v.v5 limit else if n = 6Z then apart_is v.v5 v.v7 limit else if n = 7Z then brightness_is v limit else if n = 8Z then warmth_is v.v8 limit else ())
