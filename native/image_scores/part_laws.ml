(* Fractions with a lower number above 0: their order, and the two ways to write one. *)
open Bigint
open Asked_spec
open Green_spec
open Plain_range
open Plain_green

(* The fraction of the definition in the words of the second statement. *)
let[@def] part_of (p : fraction) : part = { over_ = p.top; under_ = p.low }
let[@def] maybe (p : fraction option) : part option = match p with Some p -> Some (part_of p) | None -> None
let[@def] is_up (p : part) : bool = 0Z < p.under_
let[@def] rec all_up (l : part list) : bool = match l with [] -> true | v :: r -> is_up v && all_up r
let[@def] maybe_up (p : part option) : bool = match p with Some p -> is_up p | None -> true

let (less_is @ total) (p : fraction) (q : fraction) : {u : unit | smaller p q === is_less (part_of p) (part_of q)} = smaller_def p q; part_of_def p; part_of_def q; is_less_def (part_of p) (part_of q)
let (times_order @ total) (p : t) (q : t) (y : {y : t | 0Z < y}) : {u : unit | (p < q) === (p * y < q * y)} = if p < q then (let _ : {u : unit | 0Z < (q - p) * y} = () in ()) else (let _ : {u : unit | 0Z <= (p - q) * y} = () in ())
let (commuted @ total) (a : t) (b : t) (c : t) : {u : unit | a * b * c = a * c * b && a * b * c = c * b * a && a * b * c = b * c * a} = ()
(* p <= q and q <= r give p <= r. *)
let (not_less @ total) (p : {p : part | is_up p}) (q : {q : part | is_up q && not (is_less q p)}) (r : {r : part | is_up r && not (is_less r q)}) : {u : unit | not (is_less r p)} =
  is_up_def p; is_up_def q; is_up_def r; is_less_def q p; is_less_def r q; is_less_def r p;
  times_order (q.over_ * p.under_) (p.over_ * q.under_) r.under_; times_order (r.over_ * q.under_) (q.over_ * r.under_) p.under_; times_order (r.over_ * p.under_) (p.over_ * r.under_) q.under_;
  commuted p.over_ q.under_ r.under_; commuted q.over_ p.under_ r.under_; commuted r.over_ q.under_ p.under_
(* p <= q < r and p < q <= r give p < r. *)
let (less_on @ total) (p : {p : part | is_up p}) (q : {q : part | is_up q}) (r : {r : part | is_up r && ((not (is_less q p) && is_less q r) || (is_less p q && (is_less q r || not (is_less r q))))}) : {u : unit | is_less p r} =
  is_up_def p; is_up_def q; is_up_def r; is_less_def q p; is_less_def q r; is_less_def p q; is_less_def r q; is_less_def p r;
  times_order (q.over_ * p.under_) (p.over_ * q.under_) r.under_; times_order (p.over_ * q.under_) (q.over_ * p.under_) r.under_; times_order (r.over_ * q.under_) (q.over_ * r.under_) p.under_; times_order (q.over_ * r.under_) (r.over_ * q.under_) p.under_;
  times_order (p.over_ * r.under_) (r.over_ * p.under_) q.under_; commuted p.over_ q.under_ r.under_; commuted q.over_ p.under_ r.under_; commuted r.over_ q.under_ p.under_
let (up_product @ total) (p : {p : t | 0Z < p}) (q : {q : t | 0Z < q}) : {u : unit | 0Z < p * q} = ()

(* {1 The largest and the smallest of a list} *)

let rec (largest_up @ total) (l : {l : part list | all_up l}) : {u : unit | maybe_up (largest_in l) && (largest_in l === None) === (l === [])} =
  all_up_def l; largest_in_def l; maybe_up_def (largest_in l); match l with [] -> () | v :: r -> largest_up r; maybe_up_def (largest_in r)
let rec (smallest_up @ total) (l : {l : part list | all_up l}) : {u : unit | maybe_up (smallest_in l) && (smallest_in l === None) === (l === [])} =
  all_up_def l; smallest_in_def l; maybe_up_def (smallest_in l); match l with [] -> () | v :: r -> smallest_up r; maybe_up_def (smallest_in r)
(* The larger of two, the first when they are equal, and the smaller. *)
let[@def] larger_one (p : part) (q : part option) : part = match q with Some q -> if is_less p q then q else p | None -> p
let[@def] smaller_one (p : part) (q : part option) : part = match q with Some q -> if is_less q p then q else p | None -> p
let (largest_on @ total) (p : {p : part | is_up p}) (v : {v : part | is_up v}) (r : {r : part list | all_up r}) : {u : unit | larger_one (larger_one p (Some v)) (largest_in r) === larger_one p (largest_in (v :: r))} =
  largest_in_def (v :: r); largest_up r; maybe_up_def (largest_in r); larger_one_def p (Some v); let m = larger_one p (Some v) in larger_one_def m (largest_in r); larger_one_def p (largest_in (v :: r));
  match largest_in r with None -> () | Some u -> if is_less p v then (if is_less v u then less_on p v u else ()) else if is_less v u then () else not_less u v p
let (smallest_on @ total) (p : {p : part | is_up p}) (v : {v : part | is_up v}) (r : {r : part list | all_up r}) : {u : unit | smaller_one (smaller_one p (Some v)) (smallest_in r) === smaller_one p (smallest_in (v :: r))} =
  smallest_in_def (v :: r); smallest_up r; maybe_up_def (smallest_in r); smaller_one_def p (Some v); let m = smaller_one p (Some v) in smaller_one_def m (smallest_in r); smaller_one_def p (smallest_in (v :: r));
  match smallest_in r with None -> () | Some u -> if is_less v p then (if is_less u v then less_on u v p else ()) else if is_less u v then () else not_less p v u
