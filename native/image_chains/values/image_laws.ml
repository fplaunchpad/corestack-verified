(* The values of an image are the same fractions in both statements, and their lower numbers are above 0. *)
open Bigint
open Word_spec
open Asked_spec
open Chain_spec
open Image_spec
open Plain_image

let rec (powers @ total) (e : t) : {u : unit | two_to e = power_of_2 e && 0Z < two_to e} = two_to_def e; power_of_2_def e; if e <= 0Z then () else powers (e - 1Z)
[@@decreases if e <= 0Z then 0Z else e]

(* {1 The quality} *)

let (dim_is @ total) (v : t option) (mask : t) : {u : unit | let k = { quality = v; mask; allowed = [ 0Z ] } in
    (match Pixel_spec.part_of k with None -> v === None | Some r -> not (v === None) && Pixel_spec.is_among r [ 0Z ] === (match v with None -> false | Some v -> Plain_values.bits_of_both v mask 0Z 16Z))} =
  let k = { quality = v; mask; allowed = [ 0Z ] } in Pixel_spec.part_of_def k;
  match v with
  | None -> ()
  | Some v -> let r = Pixel_spec.both v mask 16Z in Pixel_spec.is_among_def r [ 0Z ]; Pixel_spec.is_among_def r []; Bit_laws.both_is v mask 16Z; Bit_laws.power_16 (); if Plain_values.bits_of_both v mask 0Z 16Z then Bit_laws.one_both v mask 16Z 0Z else ()
let rec (clear_is @ total) (m : t list) (l : t option list) : {u : unit | let k = tests_of m l in (not (Pixel_spec.some_missing k) && Pixel_spec.all_allowed k) === not (is_dim l m)} =
  let k = tests_of m l in tests_of_def m l; is_dim_def l m; Pixel_spec.some_missing_def k; Pixel_spec.all_allowed_def k; match m, l with mask :: m, v :: r -> dim_is v mask; clear_is m r | _ -> ()

(* {1 A band} *)

let (product @ total) (a : {a : t | 0Z < a}) (b : {b : t | 0Z < b}) : {u : unit | 0Z < a * b} = ()
let (product_step @ total) (a : t) (b : {b : t | a < b}) (q : {q : t | 0Z < q}) : {u : unit | a * q + q <= b * q} = let _ : {u : unit | b * q = a * q + (b - a) * q} = () in ()
let (turned @ total) (a : t) (b : t) (c : t) : {u : unit | a * b = b * a && a * (b * c) = b * (a * c)} = ()
let (band_is @ total) (s : stored) (l : {l : line list | not (Plain_values.bad_line l)}) (r : limits option) :
    {u : unit | value_in true (band_of s l r) === known s l r && (match known s l r with Some v -> Order_laws.is_up v | None -> true)} =
  let v = band_of s l r in value_in_def true v; band_of_def s l r; known_def s l r; Pixel_spec.value_of_def v; powers s.e; Band_laws.base_up l; let d = power_of_2 s.e in
  match s.n with
  | None -> ()
  | Some n ->
    let y = { Pixel_spec.top = n; low = 1Z } in let k = { back = false; m = 1Z; c = 0Z; d = two_to s.e } in Pixel_spec.through_all_def y v.lines; Pixel_spec.through_def y k; let z = { Pixel_spec.top = n; low = d } in
    Band_laws.through_is z l; over_def n s.e l; beneath_def s.e l; let top = over n s.e l in let low = beneath s.e l in product (Plain_values.base l) d; Order_laws.is_up_def { Frac_spec.top; low };
    Pixel_spec.is_within_def { Pixel_spec.top; low } r; is_beyond_def top low r

(* {1 The index} *)

let (index_is @ total) (p : {p : Frac_spec.frac | Order_laws.is_up p}) (q : {q : Frac_spec.frac | Order_laws.is_up q}) :
    {u : unit | is_nought p q === add_up_to_0 p q && has_negative p q === below_0 p q && index_value p q === quotient p q && (is_nought p q || Order_laws.is_up (index_value p q))} =
  is_nought_def p q; add_up_to_0_def p q; has_negative_def p q; below_0_def p q; Image_spec.index_value_def p q; quotient_def p q; fraction_def p; fraction_def q; Pixel_spec.apart_def (fraction p) (fraction q); Pixel_spec.together_def (fraction p) (fraction q);
  Order_laws.is_up_def (Image_spec.index_value p q)
let[@def] good_lines (s : sensor) : bool = not (Plain_values.bad_line s.for_p) && not (Plain_values.bad_line s.for_q)
let[@def] known_up (v : Frac_spec.frac option) : bool = match v with None -> true | Some v -> Order_laws.is_up v
let rec (sensor_good @ total) (l : {l : sensor list | not (odd_sensor l)}) (k : t) : {u : unit | match sensor_of l k with None -> true | Some s -> good_lines s} =
  odd_sensor_def l; sensor_of_def l k; match l with [] -> () | s :: r -> good_lines_def s; if k < 1Z then () else sensor_good r (k - 1Z)
(* The two values and the index of an image. *)
let (seen_is @ total) (c : {c : chain | not (odd_sensor c.sensors)}) (s : shot) :
    {u : unit | let g = seen_in c s in g.at = s.time && g.p_is === band_value c false s && g.q_is === band_value c true s && g.index_is === own_index c s && known_up g.p_is && known_up g.q_is && known_up g.index_is} =
  let g = seen_in c s in seen_in_def c s; band_value_def c false s; band_value_def c true s; own_index_def c s; Range_laws.sensor_same c.sensors s.made_by; sensor_good c.sensors s.made_by; known_up_def g.p_is; known_up_def g.q_is; known_up_def g.index_is;
  match sensor_of c.sensors s.made_by with
  | None -> ()
  | Some k ->
    let t = tests_of k.masks s.qualities in clear_is k.masks s.qualities; Pixel_spec.clear_reason_def t; good_lines_def k; let v = band_of s.stored_p k.for_p k.range in let w = band_of s.stored_q k.for_q k.range in
    value_in_def false v; value_in_def false w; band_is s.stored_p k.for_p k.range; band_is s.stored_q k.for_q k.range; index_in_def c.strict c.zeroed g.p_is g.q_is; Frac_spec.whole_def 0Z; Order_laws.is_up_def (Frac_spec.whole 0Z);
    (match g.p_is, g.q_is with Some p, Some q -> index_is p q | _ -> ())
