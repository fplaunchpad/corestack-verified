(* What words of the second statement do, told without the words themselves: rounding, the order of the reasons, the cuts of a profile, the fraction in lowest
   terms and the gradient. The contract in build.sh repeats these. *)
open Bigint
open Plain

(* {1 Rounding} *)

let (rounded_told @ total) (a : t) (b : {b : t | 0Z < b}) : {u : unit | let r = rounded a b in 2Z * b * r <= 2Z * a + b && 2Z * a + b < 2Z * b * (r + 1Z)} =
  rounded_def a b; let q = ghost_ (a / b) in let _ : {u : unit | a = b * q + a mod b && 0Z <= a mod b && a mod b < b} = () in
  let _ : {u : unit | 2Z * b * q = 2Z * (b * q) && 2Z * b * (q + 1Z) = 2Z * (b * q) + 2Z * b && 2Z * b * (q + 2Z) = 2Z * (b * q) + 4Z * b && q * b = b * q} = () in ()

(* {1 The first reason} *)

let[@def] rec none_holds (l : reason list) : bool = match l with [] -> true | r :: rest -> not r.holds_ && none_holds rest
let[@def] rec reasons_and (a : reason list) (b : reason list) : reason list = match a with [] -> b | r :: rest -> r :: reasons_and rest b
let rec (no_reason @ total) (l : {l : reason list | none_holds l}) : {u : unit | first_reason l === []} = none_holds_def l; first_reason_def l; match l with [] -> () | _ :: rest -> no_reason rest
let rec (this_reason @ total) (a : {l : reason list | none_holds l}) (r : {r : reason | r.holds_}) (b : reason list) : {u : unit | first_reason (reasons_and a (r :: b)) === r.given_out} =
  none_holds_def a; reasons_and_def a (r :: b); first_reason_def (reasons_and a (r :: b)); match a with [] -> () | _ :: rest -> this_reason rest r b

(* {1 The cuts of a profile} *)

let (cuts_said_are @ total) (l : Profile_spec.form list) : {u : unit | Plain_profile.cuts_said l === Cuts_laws.profile_cuts l} =
  let c = Cuts_laws.profile_cuts l in Plain_profile.cuts_said_def l; Cuts_laws.suffix_def c None c; Cuts_laws.labels_right l 0Z; Cuts_laws.cuts_are l None c (2Z * amount l)
(* The cuts grow, and with the first label they give each value its label: it changes at each cut. *)
let (cuts_told @ total) (l : Profile_spec.form list) (x : t) :
    {u : unit | let c = Plain_profile.cuts_said l in Cuts_laws.growing c && Cuts_laws.label_at (Profile_spec.wanted_below l) c x === Plain_profile.some_holds l x} =
  cuts_said_are l; Cuts_laws.labels_right l x; Cuts_laws.some_holds_is l x
let (cuts_alone @ total) (l : Profile_spec.form list) (now : bool) (cuts : {c : t list | Cuts_laws.growing c}) (right : (x : t) -> {u : unit | Cuts_laws.label_at now cuts x === Plain_profile.some_holds l x}) :
    {u : unit | cuts === Plain_profile.cuts_said l && now === Profile_spec.wanted_below l} =
  let same (x : t) : {u : unit | Cuts_laws.label_at now cuts x === Profile_spec.is_wanted l x} = right x; Cuts_laws.some_holds_is l x in Cuts_laws.cuts_only l now cuts same; cuts_said_are l

(* {1 The gradient of a slope} *)

let (put_is @ total) (x : {x : Small_spec.tangent | 0Z < x.under && 0Z <= x.over_ && x.over_ <= 242_000_000Z * x.under}) : {u : unit | Small_laws.is_gradient x (Plain_small.put_together x 8_589_934_592Z 0Z)} =
  Small_laws.gradient_is x; Small_laws.power_33 (); Small_laws.top_not_reached x 17_179_869_184Z; Small_laws.put_told x 8_589_934_592Z 0Z;
  let e = Plain_small.put_together x 8_589_934_592Z 0Z in Small_laws.is_gradient_def x e; Small_spec.is_reached_def x e; Small_spec.is_reached_def x (e + 1Z)
let (common_is @ total) (a : {a : t | 0Z <= a}) (b : {b : t | 0Z < b}) (k : {k : t | 0Z < k && a mod k = 0Z && b mod k = 0Z}) :
    {u : unit | let g = Plain_small.largest_common a b b in 0Z < g && a mod g = 0Z && b mod g = 0Z && k <= g} =
  let g = Small_spec.divisor a b in Small_laws.divisor_told a b; Small_laws.divisor_most a b k; Small_laws.quotient_not_above g k; Small_laws.quotient_not_above b g; Small_laws.largest_is a b b
