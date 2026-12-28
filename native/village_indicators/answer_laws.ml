(* The answer to an accepted question is right by plain.ml. *)
open Bigint
open Question_spec
open Plain
open Place_laws
open Row_laws

(* A list stands in what begins with it from its first place on. *)
let rec (outs_behind @ total) (v : t) (a : t list) (o : {o : t | 0Z <= o}) (f : {f : t list | outs a o f}) : {u : unit | outs (v :: a) (o + 1Z) f} =
  outs_def a o f; outs_def (v :: a) (o + 1Z) f; out_def (v :: a) (o + 1Z); match f with [] -> () | _ :: r -> outs_behind v a (o + 1Z) r
let rec (outs_all @ total) (a : t list) : {u : unit | outs a 0Z a} = outs_def a 0Z a; out_def a 0Z; match a with [] -> () | v :: r -> outs_all r; outs_behind v r 0Z r

let (answer_told @ total) (l : word list) (q : {q : question | stands l q && refusal q = 0Z}) : {u : unit | answer_says l (0Z :: answer q)} =
  let f = answer q in let a = 0Z :: f in stands_def l q; answer_def q; answer_says_def l a; out_def a 0Z; size_def a; outs_all f; outs_behind 0Z f 0Z f;
  match q with
  | Villages s -> lists_from_def l; Village_laws.watersheds_told l s 6Z s.asked a 1Z
  | Features s -> Feature_laws.features_told l s a 1Z
  | Heights s -> Height_laws.fits_def l s; Height_laws.tehsil_told l s a
  | Panchayats s -> Panchayat_laws.panchayats_told l s
