(* Question 3: the reason for a refusal is the same in both statements, and the figures of the definition are right by the second one and the only ones. *)
open File_spec
open Asked_spec
open Made_spec
open Plain
open Plain_groups
open Plain_made
open Layout_laws
open Place_laws
open Figure_laws
open Row_laws

(* {1 The places} *)

let[@def] sized (b : file) : bool =
  let q = inner b in let c = maps b in 13 <= count b && counts_right q && 1 <= c && c <= 1_000 && Bigint.( <= ) (Bigint.mul (big c) (big (pixels q))) 1_000_000_000Z && 9 + groups q <= count q && lengths_right q (groups q)
let[@def] in_shape (b : file) : bool = sized b && extent b = 8 * (4 + names_start b + images (inner b))
let (inner_told @ total) (b : {b : file | 13 <= count b}) (k : int) : {u : unit | core b === inner b && count (inner b) = count b - 4 && (not (0 <= k && k < count b - 4) || number (inner b) k = number b (4 + k)) && maps b = number b 1} =
  File_laws.count_told b; core_def b; inner_def b; maps_def b; File_laws.extent_told b; let n = count b - 4 in count_def (Cut (b, 4, n)); bounded_def n; number_def (Cut (b, 4, n)) k; ()
let (sized_told @ total) (b : {b : file | sized b}) :
    {u : unit | let q = inner b in let n = pixels q in let c = maps b in core b === q && measured q && counted q && 13 <= count b && count q = count b - 4 && kinds b = c && 1 <= c && c <= 1_000 && many q = n && dates q = images q && sorts q = groups q && 0 <= n && n <= 10_000_000 && 0 <= images q && images q <= 1_000
      && 1 <= groups q && groups q <= 300 && times c n = stretch c n && 0 <= times c n && times c n <= 1_000_000_000 && times (images q) n = stretch (images q) n && 0 <= times (images q) n && times (images q) n <= 1_000_000_000 && 9 + groups q <= weights_start q && weights_start q <= 77_109
      && maps_start b = weights_start q + n && names_start b = maps_start b + times c n + times (images q) n && Bigint.equal (whole b 1) (Bigint.of_int c) && Bigint.equal (Bigint.of_int (times c n)) (Bigint.mul (whole b 1) (whole q 1))} =
  sized_def b; inner_told b 0; let q = inner b in counted_def q; measured_def q; measured_told q; counts_told q; kinds_def b; near_def 1; near_def 1_000; outside_told b 1 1 1_000; times_told (maps b) (pixels q); times_told (images q) (pixels q); big_def (maps b); big_def (pixels q); maps_start_def b; names_start_def b
let (shape_told @ total) (b : {b : file | in_shape b}) :
    {u : unit | let q = inner b in sized b && count b = 4 + names_start b + images q && first_name b = names_start b && first_image b = maps_start b + times (maps b) (pixels q) && first_map b = maps_start b} =
  in_shape_def b; sized_told b; File_laws.extent_told b; first_name_def b; first_image_def b; first_map_def b
(* A map less than all: its classes are among those of all. *)
let (map_less @ total) (c : {c : int | 0 <= c && c <= 1_000}) (all : {a : int | c < a && a <= 1_000}) (n : {n : int | 0 <= n && n <= 10_000_000}) : {u : unit | 0 <= times c n && times c n <= times all n && times c n + n <= times all n && times c n = stretch c n} =
  times_told c n; times_less (c + 1) all n; times_less c (c + 1) n; one_time n
let (year_is @ total) (b : {b : file | in_shape b}) (c : {c : int | 0 <= c && c < maps b}) : {u : unit | year b c === with_map b c} =
  shape_told b; sized_told b; let q = inner b in map_less c (maps b) (pixels q); year_def b c; with_map_def b c
let (map_numbers @ total) (b : {b : file | in_shape b}) (c : {c : int | 0 <= c && c < maps b}) (k : int) :
    {u : unit | let q = inner b in let n = pixels q in let s = maps_start b in let v = times (images q) n in let p = with_map b c in count p = s + n + v && extent p = 8 * (s + n + v)
      && number p k = (if k < 0 || s + n + v <= k then 0 else if k < s then number q k else if k < s + n then number q (s + times c n + (k - s)) else number q (s + times (maps b) n + (k - s - n)))} =
  shape_told b; sized_told b; let q = inner b in let n = pixels q in let s = maps_start b in map_less c (maps b) n; with_map_def b c; let mid = Cut (q, s + times c n, n) in cut_told q (s + times c n) n (k - s); let e = s + times (maps b) n in let v = times (images q) n in around_def q s mid e v; around_told q s mid e v k
(* The first numbers are those of question 1, so its lists and weights stand where they stood. *)
let (map_starts @ total) (b : {b : file | in_shape b}) (c : {c : int | 0 <= c && c < maps b}) :
    {u : unit | let q = inner b in let p = with_map b c in pixels p = pixels q && groups p = groups q && images p = images q && weights_start p = weights_start q && classes_start p = maps_start b && image_start p 0 = maps_start b + pixels q && image_start p (images p) = maps_start b + pixels q + times (images q) (pixels q)
      && lengths_right p (groups p) && counts_right p && 9 + groups p <= count p && 9 <= count p && number p 0 = number q 0} =
  shape_told b; sized_told b; let q = inner b in let p = with_map b c in let m = map_numbers b c in m 0; m 1; m 2; m 3; pixels_def p; pixels_def q; groups_def p; groups_def q; images_def p; images_def q; sized_def b; counts_right_def p; counts_right_def q; measured_def q;
  lists_same p q (groups q) (fun k -> map_numbers b c k); weights_start_def p; weights_start_def q; classes_start_def p; image_start_def p 0; image_start_def p (images p); times_told 0 (pixels q)

(* {1 Refusals} *)

let (fine @ total) (u : unit) : {u : unit | near 0 && near 1 && near 255 && near 1_000 && near 1_000_000_000 && near 1_000_000_000_000} = near_def 0; near_def 1; near_def 255; near_def 1_000; near_def 1_000_000_000; near_def 1_000_000_000_000
let (size_reason @ total) (b : {b : file | 13 <= count b}) :
    {u : unit | let q = inner b in let c = maps b in let n = pixels q in core b === q
      && (wrong_count q || outside 1Z (whole b 1) 1_000Z || Bigint.( < ) 1_000_000_000Z (Bigint.mul (whole b 1) (whole q 1))) = not (counts_right q && 1 <= c && c <= 1_000 && Bigint.( <= ) (Bigint.mul (big c) (big n)) 1_000_000_000Z)
      && (not (counts_right q) || (sorts q = groups q && (count q < 9 + groups q || wrong_list q (sorts q) = not (lengths_right q (groups q)))))} =
  inner_told b 0; let q = inner b in wrong_count_told q; counted_def q; fine (); outside_told b 1 1 1_000; big_def (maps b); big_def (pixels q); if counts_right q then begin counts_told q; if 9 + groups q <= count q then wrong_list_told q (groups q) else () end else ()
let (needs_told @ total) (b : {b : file | sized b}) : {u : unit | Bigint.equal (series_needs b) (Bigint.of_int (4 + names_start b + images (inner b)))} =
  sized_told b; let q = inner b in series_needs_def b; needed_told q; counts_told q; image_start_def q (images q); let n = whole q 1 in let c = whole b 1 in let _ : {u : unit | Bigint.mul (Bigint.sub c 1Z) n = Bigint.sub (Bigint.mul c n) n} = () in ()
let (reason_told @ total) (b : {b : file | 13 <= count b}) : {u : unit | Bigint.equal (series_reason b) (Bigint.of_int (series_refusal b))} =
  series_reason_def b; series_refusal_def b; size_reason b; let q = inner b in sized_def b;
  if sized b then begin
    needs_told b; in_shape_def b; sized_told b; File_laws.extent_told b;
    if in_shape b then begin
      shape_told b; map_starts b 0; year_is b 0; let p = with_map b 0 in Refusal_laws.groups_told p; fine (); let n = pixels q in let c = maps b in let t = images q in
      near_def c; some_told q (maps_start b) (times c n) 0 255; some_told q (names_start b) t 1 c;
      outside_told b 2 1 1_000_000_000; outside_told b 3 1 1_000_000_000_000; fits_def (number b 2) 1 1_000_000_000 false; fits_def (number b 3) 1 1_000_000_000_000 false end else () end
  else ()

(* {1 A question that is not refused} *)

let[@def] accepted_series (b : file) : bool = 13 <= count b && number b 4 = 1 && series_refusal b = 0
let (series_accepted @ total) (b : {b : file | accepted_series b}) :
    {u : unit | let q = inner b in in_shape b && number q 0 = 1 && groups_refusal (with_map b 0) = 0 && all_fit q (maps_start b) (times (maps b) (pixels q)) 0 255 true && all_fit q (names_start b) (images q) 1 (maps b) false && fits (number b 2) 1 1_000_000_000 false && fits (number b 3) 1 1_000_000_000_000 false} =
  accepted_series_def b; series_refusal_def b; sized_def b; in_shape_def b; inner_told b 0
let (map_accepted @ total) (b : {b : file | accepted_series b}) (c : {c : int | 0 <= c && c < maps b}) : {u : unit | accepted (with_map b c)} =
  series_accepted b; shape_told b; sized_told b; let q = inner b in let o = with_map b 0 in let p = with_map b c in map_starts b 0; map_starts b c; accepted_def o; let n = pixels q in let s = maps_start b in map_less c (maps b) n; map_numbers b c 0;
  accepted_too p o (fun k -> row_class_def o k; map_numbers b 0 k; map_numbers b c k)
    (fit_from p s n 0 255 true (fun i -> map_numbers b c (s + i); fit_at q s (times (maps b) n) 0 255 true (times c n + i)))
let (name_told @ total) (b : {b : file | accepted_series b}) (t : {t : int | 0 <= t && t < images (inner b)}) : {u : unit | let c = map_of b t in named b t = c && 0 <= c && c < maps b} =
  series_accepted b; shape_told b; sized_told b; let q = inner b in map_of_def b t; named_def b t; fine (); let k = names_start b + t in fit_at q (names_start b) (images q) 1 (maps b) false t; fits_def (number q k) 1 (maps b) false; near_def (maps b); outside_told q k 1 (maps b)
(* What a row for question 1 has in both statements. *)
let (row_told @ total) (b : {b : file | accepted_series b}) (c : {c : int | 0 <= c && c < maps b}) :
    {u : unit | let p = with_map b c in accepted p && year b c === p && sorts p = groups p && many p = pixels p && dates p = images p && images p = images (inner b) && 1 <= groups p && kinds b = maps b && core b === inner b && dates (core b) = images (inner b)} =
  series_accepted b; shape_told b; sized_told b; map_starts b c; map_accepted b c; year_is b c; let p = with_map b c in Account_laws.accepted_shaped p; counts_told p
let (first_told @ total) (b : {b : file | accepted_series b}) : {u : unit | let p = with_map b 0 in 1 <= maps b && maps b <= 1_000 && 1 <= images (inner b) + 1 && accepted p && 1 <= groups p && year b 0 === p && many p = pixels p && kinds b = maps b && core b === inner b && dates (core b) = images (inner b)} =
  series_accepted b; shape_told b; sized_told b; row_told b 0

(* {1 The figures of the class maps} *)

let (same_scale @ total) (b : file) (k : {k : int | 0 <= k && k < count b}) (high : {h : int | 1 <= h && h <= 1_000_000_000_000 && fits (number b k) 1 h false}) : {u : unit | Bigint.equal (whole b k) (big (number b k)) && Bigint.( <= ) 1Z (whole b k)} =
  near_def 1; near_def high; fits_def (number b k) 1 high false; outside_told b k 1 high; big_def (number b k)
let (unit_told @ total) (b : {b : file | accepted_series b}) (s : Bigint.t) : {u : unit | Bigint.( < ) 0Z (whole b 3) && rounded (Pixel_spec.Number (in_unit b s)) (Bigint.mul (whole b 2) s) (whole b 3)} =
  series_accepted b; shape_told b; sized_told b; fine (); same_scale b 2 1_000_000_000; same_scale b 3 1_000_000_000_000; in_unit_def b s; rounded_told (Bigint.mul s (big (number b 2))) (big (number b 3))
let rec (year_told @ total) (b : {b : file | accepted_series b}) (c : {c : int | 0 <= c && c < maps b}) (j : {j : int | 0 <= j}) (rest : Pixel_spec.field list) :
    {u : unit | let p = with_map b c in year_says b p j (map_groups b p j rest) === Some rest} =
  row_told b c; let p = with_map b c in let a = map_groups b p j rest in map_groups_def b p j rest; year_says_def b p j a;
  if j < groups p then begin
    let more = map_groups b p (j + 1) rest in let l = pixels_from p (-1) 0 in let t = Group_spec.tally_of (group_of p j) l in let other = Pixel_spec.Number (in_unit b t.s) in
    Group_spec.group_fields_def (big (pixels p)) (Group_spec.weights l) t (other :: more); Group_laws.group_told p j; Group_laws.group_sums p j; unit_told b t.s; year_told b c (j + 1) rest end else ()
[@@decreases let j : int = j in let n : int = groups (with_map b c) in if 0 <= j && j < n then n - j else 0]
let rec (one_year @ total) (b : {b : file | accepted_series b}) (c : {c : int | 0 <= c && c < maps b}) (j : {j : int | 0 <= j}) (a : Pixel_spec.field list) :
    {u : unit | let p = with_map b c in match year_says b p j a with None -> true | Some rest -> a === map_groups b p j rest} =
  row_told b c; let p = with_map b c in year_says_def b p j a; (match year_says b p j a with None -> () | Some rest -> map_groups_def b p j rest);
  if j < groups p then (match a with
    | m :: s :: share :: other :: later ->
      if group_says p j m s share && rounded other (Bigint.mul (whole b 2) (closed p j 0 Load)) (whole b 3) then begin
        let l = pixels_from p (-1) 0 in let t = Group_spec.tally_of (group_of p j) l in Group_laws.one_group p j m s share; Group_laws.group_sums p j; unit_told b t.s; let d = Bigint.mul (whole b 2) t.s in one_rounded d (whole b 3) other;
        one_rounded d (whole b 3) (Pixel_spec.Number (in_unit b t.s)); one_year b c (j + 1) later;
        (match year_says b p (j + 1) later with None -> () | Some rest -> Group_spec.group_fields_def (big (pixels p)) (Group_spec.weights l) t (Pixel_spec.Number (in_unit b t.s) :: map_groups b p (j + 1) rest)) end else ()
    | _ -> ()) else ()
[@@decreases let j : int = j in let n : int = groups (with_map b c) in if 0 <= j && j < n then n - j else 0]
let rec (years_told @ total) (b : {b : file | accepted_series b}) (c : {c : int | 0 <= c}) (rest : Pixel_spec.field list) : {u : unit | years_say b c (all_maps b c rest) === Some rest} =
  first_told b; let a = all_maps b c rest in all_maps_def b c rest; years_say_def b c a;
  if c < maps b then begin
    row_told b c; let p = with_map b c in let more = all_maps b (c + 1) rest in Group_laws.group_sums p 0; year_told b c 0 more; is_number_def (Pixel_spec.Number (Group_spec.weights (Group_spec.without_class (pixels_from p (-1) 0)))) (area_of p true (many p)); years_told b (c + 1) rest end else ()
[@@decreases let c : int = c in let n : int = maps b in if 0 <= c && c < n then n - c else 0]
let rec (one_years @ total) (b : {b : file | accepted_series b}) (c : {c : int | 0 <= c}) (a : Pixel_spec.field list) : {u : unit | match years_say b c a with None -> true | Some rest -> a === all_maps b c rest} =
  first_told b; years_say_def b c a; (match years_say b c a with None -> () | Some rest -> all_maps_def b c rest);
  if c < maps b then (match a with
    | open_ :: later ->
      row_told b c; let p = with_map b c in Group_laws.group_sums p 0;
      if is_number open_ (area_of p true (many p)) then begin
        one_number (area_of p true (many p)) open_; one_year b c 0 later; (match year_says b p 0 later with None -> () | Some more -> one_years b (c + 1) more) end else ()
    | _ -> ()) else ()
[@@decreases let c : int = c in let n : int = maps b in if 0 <= c && c < n then n - c else 0]

(* {1 The figures of the images} *)

let rec (date_told @ total) (p : {p : file | accepted p}) (t : {t : int | 0 <= t && t < images p}) (j : {j : int | 0 <= j}) (rest : Pixel_spec.field list) : {u : unit | date_says p t j (image_groups p t j rest) === Some rest} =
  Account_laws.accepted_shaped p; counts_told p; let a = image_groups p t j rest in image_groups_def p t j rest; date_says_def p t j a;
  if j < groups p then begin
    let more = image_groups p t (j + 1) rest in let u = Group_spec.tally_of (group_of p j) (pixels_from p t 0) in Group_spec.image_fields_def (big (number p 6)) (big (number p 7)) (big (number p 8)) (big (pixels p)) u more;
    Group_laws.why_of_def p u; Group_laws.mean_of_def p u; Group_laws.known_of_def u; Group_laws.image_told p j t; date_told p t (j + 1) rest end else ()
[@@decreases let j : int = j in let n : int = groups p in if 0 <= j && j < n then n - j else 0]
let rec (one_date @ total) (p : {p : file | accepted p}) (t : {t : int | 0 <= t && t < images p}) (j : {j : int | 0 <= j}) (a : Pixel_spec.field list) : {u : unit | match date_says p t j a with None -> true | Some rest -> a === image_groups p t j rest} =
  Account_laws.accepted_shaped p; counts_told p; date_says_def p t j a; (match date_says p t j a with None -> () | Some rest -> image_groups_def p t j rest);
  if j < groups p then (match a with
    | mean :: why :: k :: ks :: share :: later ->
      if image_says p j t mean why k ks share then begin
        Group_laws.one_image p j t mean why k ks share; one_date p t (j + 1) later; let u = Group_spec.tally_of (group_of p j) (pixels_from p t 0) in Group_laws.why_of_def p u; Group_laws.mean_of_def p u; Group_laws.known_of_def u;
        (match date_says p t (j + 1) later with None -> () | Some rest -> Group_spec.image_fields_def (big (number p 6)) (big (number p 7)) (big (number p 8)) (big (pixels p)) u (image_groups p t (j + 1) rest)) end else ()
    | _ -> ()) else ()
[@@decreases let j : int = j in let n : int = groups p in if 0 <= j && j < n then n - j else 0]
let rec (dates_told @ total) (b : {b : file | accepted_series b}) (t : {t : int | 0 <= t}) : {u : unit | dates_say b t (series b t)} =
  first_told b; let a = series b t in series_def b t; dates_say_def b t a;
  if t < images (inner b) then begin name_told b t; let c = map_of b t in row_told b c; date_told (with_map b c) t 0 (series b (t + 1)); dates_told b (t + 1) end else ()
[@@decreases let t : int = t in let n : int = images (inner b) in if 0 <= t && t < n then n - t else 0]
let rec (one_dates @ total) (b : {b : file | accepted_series b}) (t : {t : int | 0 <= t}) (a : {a : Pixel_spec.field list | dates_say b t a}) : {u : unit | a === series b t} =
  first_told b; series_def b t; dates_say_def b t a;
  if t < images (inner b) then begin
    name_told b t; let c = map_of b t in row_told b c; let p = with_map b c in one_date p t 0 a; (match date_says p t 0 a with None -> () | Some rest -> one_dates b (t + 1) rest) end else ()
[@@decreases let t : int = t in let n : int = images (inner b) in if 0 <= t && t < n then n - t else 0]

let (series_told @ total) (b : {b : file | accepted_series b}) : {u : unit | series_says b (series_fields b)} =
  first_told b; let p = with_map b 0 in let l = pixels_from p (-1) 0 in Group_laws.group_sums p 0; series_fields_def b; series_says_def b (series_fields b); years_told b 0 (series b 0); dates_told b 0;
  is_number_def (Pixel_spec.Number (Group_spec.size l)) (whole p 1); is_number_def (Pixel_spec.Number (Group_spec.weights l)) (area_of p false (many p))
let (one_series @ total) (b : {b : file | accepted_series b}) (a : {a : Pixel_spec.field list | series_says b a}) : {u : unit | a === series_fields b} =
  first_told b; let p = with_map b 0 in Group_laws.group_sums p 0; series_fields_def b; series_says_def b a;
  match a with n :: all :: rest -> one_number (whole p 1) n; one_number (area_of p false (many p)) all; one_years b 0 rest; (match years_say b 0 rest with None -> () | Some more -> one_dates b 0 more) | _ -> ()
