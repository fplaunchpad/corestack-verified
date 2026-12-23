(* Annual values are positive or zero. Worksheet compatibility is nearest even. *)
let round2 v =
  let x=v*.100. in
  let base=floor x in
  let d=x-.base in
  (if d>0.5 || (d=0.5 && mod_float base 2.<>0.) then base+.1. else base)/.100.
let median xs =
  let a=Array.of_list xs in
  Array.sort Float.compare a;
  let n=Array.length a in if n=0 then invalid_arg "empty median";
  if n mod 2=1 then a.(n/2) else (a.(n/2-1)+.a.(n/2))/.2.
let trend a =
  let n=Array.length a in if n<2 then invalid_arg "trend needs two years";
  let slopes=ref [] and score=ref 0 and counts=Hashtbl.create n in
  Array.iteri (fun j v ->
    if not(Float.is_finite v) then invalid_arg "nonfinite observation";
    Hashtbl.replace counts v (1+Option.value ~default:0 (Hashtbl.find_opt counts v));
    for i=0 to j-1 do
      slopes:=(v-.a.(i))/.float(j-i)::!slopes;
      score:= !score+compare v a.(i)
    done) a;
  let term n=let t=float n in t*.(t-.1.)*.(2.*.t+.5.) in
  let var=(term n-.Hashtbl.fold(fun _ c acc->term c+.acc) counts 0.)/.18. in
  let z=if !score=0 || var=0. then 0. else float(!score - compare !score 0)/.sqrt var in
  median !slopes, (if abs_float z<=1.959963984540054 then "no trend" else if z>0. then "increasing" else "decreasing")
