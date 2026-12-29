(* The accounts of the second statement, over the first pixels, and the sums of the definition, over those behind them, are together those of all. *)
open Number_spec
open Group_spec
open Asked_spec
open Plain
open Plain_groups
open Layout_laws
open Place_laws
open Figure_laws

let (accepted_shaped @ total) (b : {b : bytes | accepted b}) : {u : unit | shaped b && 0 <= pixels b && counted b} = accepted_told b; accepted_def b; shaped_def b; measured_def b; counted_def b; shaped_told b

(* {1 One pixel} *)

let rec (entry_told @ total) (b : {b : bytes | accepted b}) (j : {j : int | 0 <= j && j < groups b && list_length b j <> -1}) (c : {c : int | 0 <= c && c <= 255}) (e : {e : int | 0 <= e && e <= list_length b j}) :
    {u : unit | among c (run b (list_start b j) (list_length b j)) = (has_entry b j (Bigint.of_int c) e || among c (run b (list_start b j + e) (list_length b j - e)))} =
  has_entry_def b j (Bigint.of_int c) e;
  if 0 < e then begin
    accepted_shaped b; accepted_told b; counts_told b; length_told b (groups b) j; let k = list_start b j + (e - 1) in entry_place b j (e - 1); let r = run b k (list_length b j - (e - 1)) in
    run_def b k (list_length b j - (e - 1)); among_def c r; Number_laws.number_is b k; entry_told b j c (e - 1) end else ()
[@@decreases let e : int = e in if 0 < e then e else 0]
let (belongs_told @ total) (b : {b : bytes | accepted b}) (j : {j : int | 0 <= j && j < groups b}) (t : int) (i : {i : int | 0 <= i && i < pixels b}) : {u : unit | belongs b j i = is_member (group_of b j) (pixel_at b t i)} =
  accepted_shaped b; accepted_told b; counts_told b; let g = group_of b j in let p = pixel_at b t i in belongs_def b j i; is_member_def g p; group_of_def b j; pixel_at_def b t i; list_told b j;
  class_place b i; let k = classes_start b + i in let c = number b k in fit_at b (classes_start b) (pixels b) 0 255 true i; fits_def c 0 255 true; there_def c; near_def 0; near_def 255; outside_told b k 0 255; Tally_code.missing_is ();
  if list_length b j = -1 || c = Pixel_spec.missing then ()
  else begin
    let n = list_length b j in length_told b (groups b) j; entry_told b j c n; run_def b (list_start b j + n) 0; among_def c []; as_int_def (entries b j) end
let (weight_told @ total) (b : {b : bytes | accepted b}) (t : int) (i : {i : int | 0 <= i && i < pixels b}) : {u : unit | let w = (pixel_at b t i).weight in Bigint.equal (weight_at b i) w && Bigint.( <= ) 1Z w} =
  accepted_shaped b; accepted_told b; weight_place b i; pixel_at_def b t i; let k = weights_start b + i in fit_at b (weights_start b) (pixels b) 1 1_000_000_000_000 false i; fits_def (number b k) 1 1_000_000_000_000 false; big_def (number b k); Number_laws.number_is b k
(* The limits, and a value of the file. *)
let (limits_told @ total) (b : {b : bytes | accepted b}) : {u : unit | let lo = number b 4 in let hi = number b 5 in Bigint.equal (whole b 4) (Bigint.of_int lo) && Bigint.equal (whole b 5) (Bigint.of_int hi) && -10_000_000_000_000 <= lo && lo <= hi && hi <= 10_000_000_000_000} =
  accepted_told b; accepted_def b; limits_right_def b; fits_def (number b 4) (-10_000_000_000_000) 10_000_000_000_000 false; fits_def (number b 5) (-10_000_000_000_000) 10_000_000_000_000 false; Number_laws.number_is b 4; Number_laws.number_is b 5
let (value_told @ total) (b : {b : bytes | accepted b}) (t : {t : int | 0 <= t && t < images b}) (i : {i : int | 0 <= i && i < pixels b}) :
    {u : unit | match (pixel_at b t i).value with None -> not (is_heard b t i) | Some v -> is_heard b t i && Bigint.equal (value_at b t i) v} =
  accepted_shaped b; accepted_told b; shaped_told b; limits_told b; value_place b t i; pixel_at_def b t i; is_heard_def b t i; let k = image_start b t + i in let v = number b k in kept_def (number b 4) v (number b 5);
  fit_at b (image_start b 0) (times (images b) (pixels b)) (-10_000_000_000_000) 10_000_000_000_000 true (k - image_start b 0); fits_def v (-10_000_000_000_000) 10_000_000_000_000 true;
  near_def (number b 4); near_def (number b 5); outside_told b k (number b 4) (number b 5); outside_def (whole b 4) (value_at b t i) (whole b 5); Tally_code.missing_is ()
let rec (fair_told @ total) (b : {b : bytes | accepted b}) (t : int) (i : int) : {u : unit | List_laws.fair (pixels_from b t i)} =
  pixels_from_def b t i; List_laws.fair_def (pixels_from b t i); if 0 <= i && i < pixels b then begin weight_told b t i; fair_told b t (i + 1) end else ()
[@@decreases let i : int = i in let n : int = pixels b in if 0 <= i && i < n then n - i else 0]

(* {1 Accounts}  [t] is the image of the second statement and [t'] that of the definition. The first two accounts need none. *)

let[@def] part (w : account) (u : tally) : Bigint.t = match w with Heads -> u.m | Load -> u.s | Heard -> u.k | Heard_load -> u.ks | Worth -> u.q
let[@def] fitting (b : bytes) (w : account) (t : int) (t' : int) : bool = match w with Heads -> true | Load -> true | _ -> t = t' && 0 <= t && t < images b
let (adds_told @ total) (b : {b : bytes | accepted b}) (j : {j : int | 0 <= j && j < groups b}) (w : account) (t : int) (t' : {t' : int | fitting b w t t'}) (i : {i : int | 0 <= i && i < pixels b}) (l : pixel list) :
    {u : unit | let g = group_of b j in Bigint.equal (part w (tally_of g (pixel_at b t' i :: l))) (Bigint.add (adds b j t w i) (part w (tally_of g l)))} =
  let g = group_of b j in let p = pixel_at b t' i in let u = tally_of g l in fitting_def b w t t'; belongs_told b j t' i; weight_told b t' i; adds_def b j t w i; Tally_laws.tally_more g p l; Tally_laws.added_def p u;
  part_def w u; part_def w (tally_of g (p :: l)); match w with Heads -> () | Load -> () | _ -> value_told b t i
let rec (account_told @ total) (b : {b : bytes | accepted b}) (j : {j : int | 0 <= j && j < groups b}) (w : account) (t : int) (t' : {t' : int | fitting b w t t'}) (i : {i : int | 0 <= i && i <= pixels b}) :
    {u : unit | let g = group_of b j in Bigint.equal (Bigint.add (account b j t w i) (part w (tally_of g (pixels_from b t' i)))) (part w (tally_of g (pixels_from b t' 0)))} =
  account_def b j t w i; if 0 < i then begin account_told b j w t t' (i - 1); pixels_from_def b t' (i - 1); adds_told b j w t t' (i - 1) (pixels_from b t' i) end else ()
[@@decreases let i : int = i in if 0 < i then i else 0]
let (closed_told @ total) (b : {b : bytes | accepted b}) (j : {j : int | 0 <= j && j < groups b}) (w : account) (t : int) (t' : {t' : int | fitting b w t t'}) :
    {u : unit | let g = group_of b j in Bigint.equal (closed b j t w) (part w (tally_of g (pixels_from b t' 0)))} =
  accepted_shaped b; shaped_told b; let g = group_of b j in let n = pixels b in closed_def b j t w; account_told b j w t t' n; pixels_from_def b t' n; Tally_laws.tally_none g; Tally_laws.nothing_def (); part_def w (tally_of g [])
let rec (area_told @ total) (b : {b : bytes | accepted b}) (i : {i : int | 0 <= i && i <= pixels b}) :
    {u : unit | let l = pixels_from b (-1) i in let all = pixels_from b (-1) 0 in Bigint.equal (Bigint.add (area_of b false i) (weights l)) (weights all) && Bigint.equal (Bigint.add (area_of b true i) (weights (without_class l))) (weights (without_class all))} =
  area_of_def b false i; area_of_def b true i;
  if 0 < i then begin
    let k = i - 1 in area_told b k; pixels_from_def b (-1) k; let p = pixel_at b (-1) k in let later = pixels_from b (-1) i in weights_def (p :: later); without_class_def (p :: later); weights_def (p :: without_class later); weight_told b (-1) k;
    accepted_shaped b; class_place b k; pixel_at_def b (-1) k; let c = classes_start b + k in there_def (number b c); near_def 0; near_def 255; outside_told b c 0 255 end else ()
[@@decreases let i : int = i in if 0 < i then i else 0]
let rec (size_told @ total) (b : {b : bytes | accepted b}) (t : int) (i : {i : int | 0 <= i && i <= pixels b}) : {u : unit | Bigint.equal (size (pixels_from b t i)) (Bigint.of_int (pixels b - i))} =
  pixels_from_def b t i; size_def (pixels_from b t i); if i < pixels b then size_told b t (i + 1) else ()
[@@decreases let i : int = i in let n : int = pixels b in if 0 <= i && i < n then n - i else 0]
