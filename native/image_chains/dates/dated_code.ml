(* The code for a series with dates. The row for question 3 is never built: its numbers are read where they stand in the file, and the map of an image is worked
   out when its number is read. *)
open File_spec
open Asked_spec
open Made_spec
open Group_code
open Dated_spec

(* What is known of the file before the row is read: A, the length, how many numbers of the row are in the file, how many maps and images, and whether the dates
   are right. *)
type known = { a : Bigint.t; length : Bigint.t; front_ : int; maps_ : int; dates_ : int; fine : bool }
let[@def] is_known (b : file) (h : known) : bool = h.a = big (number b 1) && h.length = big (number b 2) && h.front_ = front b && h.maps_ = maps (body b) && h.dates_ = dates b && h.fine = dates_fine b

let rec (map_with_of @ total) (b : {b : file | Dated_laws.placed b} @ ghost) (read : ((k : int) -> {v : int | v = number b k}) @ total) (at : {n : int | n = 3 + front b}) (n : {n : int | n = maps (body b)}) (d : Bigint.t) (c : {c : int | 0 <= c}) : {r : int | r = map_with b d c} =
  ghost_ (map_with_def b d c; year_of_def b c; Dated_laws.places_told b); if c < n then (if is_of_year (big (read (at + c))) d then c + 1 else map_with_of b read at n d (c + 1)) else 0
[@@decreases let c : int = c in let n : int = n in if 0 <= c && c < n then n - c else 0]
let (map_for_of @ total) (b : {b : file | Dated_laws.placed b} @ ghost) (read : ((k : int) -> {v : int | v = number b k}) @ total) (a : {v : Bigint.t | v = big (number b 1)}) (length : {v : Bigint.t | v = big (number b 2)}) (front_ : {n : int | n = front b}) (n : {n : int | n = maps (body b)})
    (t : int) : {r : int | r = map_for b t} =
  ghost_ (map_for_def b t; day_of_def b t; Dated_laws.places_told b); map_with_of b read (3 + front_) n (begun a length (big (read (3 + front_ + n + t)))) 0
let rec (has_year_of @ total) (b : file @ ghost) (read : ((k : int) -> {v : int | v = number b k}) @ total) (at : {n : int | n = 3 + front b}) (y : int) (all : bool @ ghost) (c : {c : int | all = has_year b y c}) : {r : bool | r = all} =
  ghost_ (has_year_def b y c; year_of_def b (c - 1)); if 0 < c then (if read (at + (c - 1)) = y then true else has_year_of b read at y (ghost_ all) (c - 1)) else false
[@@decreases let c : int = c in if 0 < c then c else 0]
let rec (years_fine_of @ total) (b : file @ ghost) (read : ((k : int) -> {v : int | v = number b k}) @ total) (at : {n : int | n = 3 + front b}) (c : int) : {r : bool | r = years_fine b c} =
  ghost_ (years_fine_def b c; year_of_def b (c - 1));
  if 0 < c then (let y = read (at + (c - 1)) in if fits y 1_970 2_199 false && not (has_year_of b read at y (ghost_ (has_year b y (c - 1))) (c - 1)) then years_fine_of b read at (c - 1) else false) else true
[@@decreases let c : int = c in if 0 < c then c else 0]
let (known_of @ total) (b : {b : file | Dated_laws.placed b} @ ghost) (read : ((k : int) -> {v : int | v = number b k}) @ total) (front_ : {n : int | n = front b}) (n : {n : int | n = maps (body b)}) (t : {t : int | t = dates b}) : {h : known | is_known b h} =
  ghost_ (dates_fine_def b; Dated_laws.places_told b); let a = read 1 in let l = read 2 in let at = 3 + front_ in
  let fine = fits a 0 84_005 false && fits l 1 366 false && years_fine_of b read at n && fit_of b read (at + n) t a 84_005 false in
  let h = { a = big a; length = big l; front_; maps_ = n; dates_ = t; fine } in ghost_ (is_known_def b h); h
let (row_from @ total) (b : {b : file | Dated_laws.placed b} @ ghost) (read : ((k : int) -> {v : int | v = number b k}) @ total) (h : {h : known | is_known b h}) (k : int) : {v : int | v = number (row b) k} =
  ghost_ (is_known_def b h; Dated_laws.places_told b; Dated_laws.row_numbers b k); let f = h.front_ in
  if k < 0 || f + h.dates_ <= k then 0
  else if k < f then read (3 + k)
  else begin ghost_ (name_of_def b (dates_fine b) (k - f)); if h.fine then (let c = map_for_of b read h.a h.length f h.maps_ (k - f) in if c = 0 then 1 else c) else 1 end
let rec (all_mapped_of @ total) (b : {b : file | Dated_laws.placed b} @ ghost) (read : ((k : int) -> {v : int | v = number b k}) @ total) (h : {h : known | is_known b h}) (t : int) : {r : bool | r = all_mapped b t} =
  ghost_ (all_mapped_def b t; is_known_def b h); if 0 < t then (if map_for_of b read h.a h.length h.front_ h.maps_ (t - 1) = 0 then false else all_mapped_of b read h (t - 1)) else true
[@@decreases let t : int = t in if 0 < t then t else 0]
let rec (years_of @ total) (b : {b : file | Dated_laws.placed b} @ ghost) (read : ((k : int) -> {v : int | v = number b k}) @ total) (h : {h : known | is_known b h}) (t : int) (rest : Pixel_spec.field list) : {l : Pixel_spec.field list | l === years_from b t rest} =
  ghost_ (years_from_def b t rest; is_known_def b h; year_of_def b (map_for b t - 1));
  if 0 <= t && t < h.dates_ then (let c = map_for_of b read h.a h.length h.front_ h.maps_ t in Pixel_spec.Number (big (read (3 + h.front_ + (c - 1)))) :: years_of b read h (t + 1) rest) else rest
[@@decreases let t : int = t in let n : int = dates b in if 0 <= t && t < n then n - t else 0]

(* {1 The whole answer} *)

let (dated_fields_of @ total) (b : file @ ghost) (read : ((k : int) -> {v : int | v = number b k}) @ total) (bytes : {n : int | n = extent b}) (length : {n : int | n = count b}) (blank : {a : Tally_code.table | Iarray.length a = 257}) : {l : Pixel_spec.field list | l === dated_fields b} =
  let q = ghost_ (body b) in ghost_ (dated_fields_def b; dated_refusal_def b; body_def b; File_laws.count_told b; Dated_laws.left_told b 0; Dated_laws.left_told b 4);
  let (refused @ total) (why : {w : int | w <> 0 && w = dated_refusal b}) : {l : Pixel_spec.field list | l === dated_fields b} = [ Pixel_spec.Number (Bigint.of_int why) ] in
  if length < 16 then refused 1
  else begin
    let (body_read @ total) (k : int) : {v : int | v = number q k} = Made_code.cut_from b read 3 (length - 3) k in
    if not (read 0 = 5 && body_read 0 = 3 && body_read 4 = 1) then refused 1
    else begin
      let r = ghost_ (inner q) in ghost_ (Series_laws.inner_told q 0; inner_def q; counts_right_def r; Series_laws.sized_def q; maps_def q);
      let (inner_read @ total) (k : int) : {v : int | v = number r k} = Made_code.cut_from q body_read 4 (length - 7) k in
      let c = body_read 1 in let n = pixels_of r inner_read in let g = groups_of r inner_read in let t = images_of r inner_read in
      let sized = 0 <= n && n <= 10_000_000 && 1 <= g && g <= 300 && 0 <= t && t <= 1_000 && Bigint.( <= ) (Bigint.mul (big t) (big n)) 1_000_000_000Z && 1 <= c && c <= 1_000 && Bigint.( <= ) (Bigint.mul (big c) (big n)) 1_000_000_000Z && 9 + g <= length - 7 && lengths_of r inner_read g in
      if not sized then begin ghost_ (Dated_laws.sized_or_refused q; extent_def q; File_laws.extent_told q); refused (Made_code.series_refusal_of q body_read (8 * (length - 3)) (length - 3)) end
      else begin
        ghost_ (Series_laws.sized_told q; front_def b; names_start_def q; maps_start_def q; weights_start_def r; dates_def b; Dated_laws.placed_def b);
        let front_ = 4 + (start_of r inner_read g + n + times c n + times t n) in
        if bytes <> 8 * (3 + front_ + c + t) then refused 2
        else begin
          let h = known_of b read front_ c t in let p = ghost_ (row b) in ghost_ (is_known_def b h; Dated_laws.places_told b; Dated_laws.row_numbers b 0; Dated_laws.row_numbers b 4);
          let (row_read @ total) (k : int) : {v : int | v = number p k} = row_from b read h k in
          let why = Made_code.series_refusal_of p row_read (8 * (front_ + t)) (front_ + t) in
          if why <> 0 then refused why
          else if not h.fine then refused 20
          else if not (all_mapped_of b read h t) then refused 18
          else begin ghost_ (Series_laws.accepted_series_def p); let l = Made_code.series_fields_of p row_read (front_ + t) blank in Pixel_spec.Number 0Z :: years_of b read h 0 l end end end end end
