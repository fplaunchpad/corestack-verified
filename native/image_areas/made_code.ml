(* The code for questions 3 and 4. A row that is put together is never built: its numbers are read where they stand in the file, and a code of question 2 is
   worked out when it is read. *)
open File_spec
open Group_spec
open Asked_spec
open Made_spec
open Tally_laws
open Tally_code
open Group_code
open Row_laws

(* {1 Rows} *)

let (cut_from @ total) (b : file @ ghost) (read : ((k : int) -> {v : int | v = number b k}) @ total) (from : {f : int | 0 <= f}) (n : {n : int | 0 <= n && n <= 576_460_752_303_423_487}) (k : int) : {v : int | v = number (Cut (b, from, n)) k} =
  ghost_ (cut_told b from n k; number_def (Cut (b, from, n)) k); if 0 <= k && k < n then read (from + k) else 0

(* {1 A series} *)

(* Where the class maps begin in [inner b], the pixels, how many classes and how many values there are, and the place of the class map. *)
type spot = { s : int; n : int; classes : int; values : int; map : int }
let[@def] is_spot (b : file) (c : int) (h : spot) : bool =
  let q = inner b in h.s = maps_start b && h.n = pixels q && h.classes = times (maps b) (pixels q) && h.values = times (images q) (pixels q) && h.map = times c (pixels q)
let (map_from @ total) (b : file @ ghost) (read : ((k : int) -> {v : int | v = number b k}) @ total) (c : {c : int | Series_laws.in_shape b && 0 <= c && c < maps b}) (h : {h : spot | is_spot b c h}) (k : int) : {v : int | v = number (with_map b c) k} =
  let inner_ = ghost_ (inner b) in
  ghost_ (Series_laws.map_numbers b c k; is_spot_def b c h; Series_laws.shape_told b; Series_laws.sized_told b; Series_laws.map_less c (maps b) (pixels inner_));
  if k < 0 || h.s + h.n + h.values <= k then 0
  else begin
    let j = if k < h.s then k else if k < h.s + h.n then h.s + h.map + (k - h.s) else h.s + h.classes + (k - h.s - h.n) in ghost_ (Series_laws.inner_told b j); read (4 + j) end

let (series_refusal_of @ total) (b : file @ ghost) (read : ((k : int) -> {v : int | v = number b k}) @ total) (bytes : {n : int | n = extent b}) (length : {n : int | n = count b && 13 <= n}) : {v : int | v = series_refusal b} =
  let q = ghost_ (inner b) in ghost_ (series_refusal_def b; Series_laws.inner_told b 0; inner_def b; File_laws.count_told b; counts_right_def q; Series_laws.sized_def b; Series_laws.in_shape_def b; maps_start_def b; names_start_def b; weights_start_def q; maps_def b);
  let (inner_read @ total) (k : int) : {v : int | v = number q k} = cut_from b read 4 (length - 4) k in
  let c = read 1 in let n = pixels_of q inner_read in let g = groups_of q inner_read in let t = images_of q inner_read in
  if not (0 <= n && n <= 10_000_000 && 1 <= g && g <= 300 && 0 <= t && t <= 1_000 && Bigint.( <= ) (Bigint.mul (big t) (big n)) 1_000_000_000Z && 1 <= c && c <= 1_000 && Bigint.( <= ) (Bigint.mul (big c) (big n)) 1_000_000_000Z) then 11
  else if length - 4 < 9 + g then 2
  else if not (lengths_of q inner_read g) then 11
  else begin
    let s = start_of q inner_read g + n in let classes = times c n in let values = times t n in let names = s + classes + values in
    if bytes <> 8 * (4 + names + t) then 2
    else begin
      let p = ghost_ (with_map b 0) in let h = { s; n; classes; values; map = times 0 n } in
      ghost_ (is_spot_def b 0 h; Series_laws.map_numbers b 0 0; Series_laws.shape_told b; Series_laws.sized_told b);
      let (first @ total) (k : int) : {v : int | v = number p k} = map_from b read 0 h k in
      let why = Group_code.refusal_of p first (8 * (s + n + values)) (s + n + values) in
      if why = 12 then 12
      else if not (fit_of q inner_read s classes 0 255 true) then 13
      else if why <> 0 then why
      else if not (fit_of q inner_read names t 1 c false) then 18
      else if not (fits (read 2) 1 1_000_000_000 false && fits (read 3) 1 1_000_000_000_000 false) then 19
      else 0 end end

(* The places of the groups from [j] on. The class maps have the same groups. *)
let[@def] rec all_spread (p : file) (l : spread list) (j : int) : bool @ ghost = ghost_ (
  if 0 <= j && j < groups p then (match l with [] -> false | cs :: later -> is_spread p j cs && all_spread p later (j + 1)) else true)
[@@decreases let j : int = j in let n : int = groups p in if 0 <= j && j < n then n - j else 0]
let rec (spreads_from @ total) (p : file @ ghost) (read : ((k : int) -> {v : int | v = number p k}) @ total) (j : {j : int | Layout_laws.accepted p && 0 <= j}) : {l : spread list | all_spread p l j} =
  if j < groups_of p read then begin let cs = spread_of p read j in let l = cs :: spreads_from p read (j + 1) in ghost_ (all_spread_def p l j); l end else begin ghost_ (all_spread_def p [] j); [] end
[@@decreases let j : int = j in let n : int = groups p in if 0 <= j && j < n then n - j else 0]
let (group_same @ total) (b : {b : file | Series_laws.accepted_series b}) (c : {c : int | 0 <= c && c < maps b}) (j : {j : int | 0 <= j && j < groups (inner b)}) : {u : unit | group_of (with_map b c) j === group_of (inner b) j} =
  Series_laws.series_accepted b; Series_laws.shape_told b; Series_laws.sized_told b; Series_laws.sized_def b; let q = inner b in let p = with_map b c in Series_laws.map_starts b c; Series_laws.map_numbers b c (9 + j); group_of_def p j; group_of_def q j; list_length_def p j; list_length_def q j;
  lists_same p q j (fun k -> Series_laws.map_numbers b c k); weights_start_def q; Layout_laws.start_grows q (groups q) j; Layout_laws.length_told q (groups q) j;
  if list_length q j = -1 then () else run_same p q (list_start q j) (list_length q j) (fun i -> Series_laws.map_numbers b c (list_start q j + i))
let rec (spreads_same @ total) (b : {b : file | Series_laws.accepted_series b}) (c : {c : int | 0 <= c && c < maps b}) (l : spread list) (j : {j : int | 0 <= j && all_spread (with_map b 0) l j}) : {u : unit | all_spread (with_map b c) l j} =
  Series_laws.first_told b; Series_laws.series_accepted b; Series_laws.map_starts b 0; Series_laws.map_starts b c; let o = with_map b 0 in let p = with_map b c in all_spread_def o l j; all_spread_def p l j;
  if j < groups p then (match l with [] -> () | cs :: later -> group_same b 0 j; group_same b c j; is_spread_def o j cs; is_spread_def p j cs; spreads_same b c later (j + 1)) else ()
[@@decreases let j : int = j in let n : int = groups (with_map b c) in if 0 <= j && j < n then n - j else 0]

let rec (map_groups_of @ total) (b : file @ ghost) (up : {v : Bigint.t | v = big (number b 2)}) (down : {v : Bigint.t | v = big (number b 3)}) (p : file @ ghost) (read : ((k : int) -> {v : int | v = number p k}) @ total)
    (n : {n : Bigint.t | n = big (pixels p)}) (whole : {w : Bigint.t | w = weights (pixels_from p (-1) 0)}) (a : {a : table | Iarray.length a = 257 && filled a (pixels_from p (-1) 0) 0}) (j : {j : int | 0 <= j}) (l : {l : spread list | all_spread p l j}) (rest : Pixel_spec.field list) :
    {r : Pixel_spec.field list | r === map_groups b p j rest} =
  ghost_ (map_groups_def b p j rest; all_spread_def p l j);
  if j < groups_of p read then
    (match l with
     | [] -> rest
     | cs :: later ->
       let t = sums_for p read j cs (-1) a in let more = map_groups_of b up down p read n whole a (j + 1) later rest in ghost_ (in_unit_def b t.s);
       group_fields n whole t (Pixel_spec.Number (Pixel_spec.nearest (Bigint.mul t.s up) down) :: more))
  else rest
[@@decreases let j : int = j in let n : int = groups p in if 0 <= j && j < n then n - j else 0]
let rec (image_groups_of @ total) (p : file @ ghost) (read : ((k : int) -> {v : int | v = number p k}) @ total) (c : {c : scale | is_scale p c}) (t : int) (x : {x : table | Iarray.length x = 257 && filled x (pixels_from p t 0) 0})
    (j : {j : int | 0 <= j}) (l : {l : spread list | all_spread p l j}) (rest : Pixel_spec.field list) : {r : Pixel_spec.field list | r === image_groups p t j rest} =
  ghost_ (image_groups_def p t j rest; all_spread_def p l j; is_scale_def p c);
  if j < groups_of p read then
    (match l with [] -> rest | cs :: later -> let u = sums_for p read j cs t x in let more = image_groups_of p read c t x (j + 1) later rest in image_fields c.least c.a c.b c.n u more)
  else rest
[@@decreases let j : int = j in let n : int = groups p in if 0 <= j && j < n then n - j else 0]

(* What is the same for all class maps: the places but for that of the map, where the weights begin, the groups and the scale. *)
type common = { base : spot; w : int; groups_ : spread list; scale : scale }
let[@def] is_common (b : file) (m : common) : bool @ ghost = ghost_ (is_spot b 0 m.base && m.w = weights_start (inner b) && all_spread (with_map b 0) m.groups_ 0 && is_scale (with_map b 0) m.scale)
let (common_told @ total) (b : {b : file | Series_laws.accepted_series b}) (m : {m : common | is_common b m}) (c : {c : int | 0 <= c && c < maps b}) :
    {u : unit | let p = with_map b c in Series_laws.in_shape b && is_spot b c { m.base with map = times c m.base.n } && Layout_laws.accepted p && m.w = weights_start p && 0 <= pixels p && pixels p = m.base.n && all_spread p m.groups_ 0 && is_scale p m.scale && images p = images (inner b)} =
  Series_laws.series_accepted b; is_common_def b m; is_spot_def b 0 m.base; is_spot_def b c { m.base with map = times c m.base.n }; Series_laws.row_told b c; Series_laws.map_starts b c; Series_laws.map_starts b 0; spreads_same b c m.groups_ 0; Series_laws.shape_told b; Series_laws.sized_told b;
  let o = with_map b 0 in let p = with_map b c in is_scale_def o m.scale; is_scale_def p m.scale; let v = Series_laws.map_numbers b in v 0 6; v 0 7; v 0 8; v c 6; v c 7; v c 8
let rec (all_maps_of @ total) (b : file @ ghost) (read : ((k : int) -> {v : int | v = number b k}) @ total) (m : {m : common | Series_laws.accepted_series b && is_common b m}) (blank : {a : table | Iarray.length a = 257}) (c : {c : int | 0 <= c}) (rest : Pixel_spec.field list) :
    {r : Pixel_spec.field list | r === all_maps b c rest} =
  ghost_ (all_maps_def b c rest; maps_def b);
  if c < read 1 then begin
    ghost_ (common_told b m c); let p = ghost_ (with_map b c) in let h = { m.base with map = times c m.base.n } in
    let (here @ total) (k : int) : {v : int | v = number p k} = map_from b read c h k in
    let a = table_of p here (sheet_of p here m.w (-1)) blank in let whole = weight_of p here a in let open_ = open_of p here a in let more = all_maps_of b read m blank (c + 1) rest in
    let own = map_groups_of b (big (read 2)) (big (read 3)) p here (big (pixels_of p here)) whole a 0 m.groups_ more in Pixel_spec.Number open_ :: own end
  else rest
[@@decreases let c : int = c in let n : int = maps b in if 0 <= c && c < n then n - c else 0]
let rec (series_of @ total) (b : file @ ghost) (read : ((k : int) -> {v : int | v = number b k}) @ total) (m : {m : common | Series_laws.accepted_series b && is_common b m}) (images_ : {t : int | t = images (inner b)}) (blank : {a : table | Iarray.length a = 257}) (t : {t : int | 0 <= t}) :
    {r : Pixel_spec.field list | r === series b t} =
  ghost_ (series_def b t);
  if t < images_ then begin
    let k = m.base.s + m.base.classes + m.base.values + t in
    ghost_ (Series_laws.name_told b t; map_of_def b t; Series_laws.series_accepted b; Series_laws.shape_told b; Series_laws.sized_told b; names_start_def b; is_common_def b m; is_spot_def b 0 m.base; Series_laws.inner_told b k);
    let c = read (4 + k) - 1 in ghost_ (common_told b m c); let p = ghost_ (with_map b c) in let h = { m.base with map = times c m.base.n } in
    let (here @ total) (k : int) : {v : int | v = number p k} = map_from b read c h k in
    let x = table_of p here (sheet_of p here m.w t) blank in let more = series_of b read m images_ blank (t + 1) in image_groups_of p here m.scale t x 0 m.groups_ more end
  else []
[@@decreases let t : int = t in let n : int = images (inner b) in if 0 <= t && t < n then n - t else 0]
let (series_fields_of @ total) (b : file @ ghost) (read : ((k : int) -> {v : int | v = number b k}) @ total) (length : {n : int | n = count b}) (blank : {a : table | Series_laws.accepted_series b && Iarray.length a = 257}) : {r : Pixel_spec.field list | r === series_fields b} =
  let q = ghost_ (inner b) in let p = ghost_ (with_map b 0) in
  ghost_ (series_fields_def b; Series_laws.series_accepted b; Series_laws.first_told b; Series_laws.shape_told b; Series_laws.sized_told b; Series_laws.inner_told b 0; inner_def b; maps_def b; weights_start_def q; File_laws.count_told b);
  let (inner_read @ total) (k : int) : {v : int | v = number q k} = cut_from b read 4 (length - 4) k in
  let n = pixels_of q inner_read in let w = start_of q inner_read (groups_of q inner_read) in let t = images_of q inner_read in
  let base = { s = w + n; n; classes = times (read 1) n; values = times t n; map = times 0 n } in ghost_ (is_spot_def b 0 base; Series_laws.map_starts b 0);
  let (first @ total) (k : int) : {v : int | v = number p k} = map_from b read 0 base k in
  let scale = { least = big (first 6); a = big (first 7); b = big (first 8); n = big (pixels_of p first) } in ghost_ (is_scale_def p scale);
  let m = { base; w; groups_ = spreads_from p first 0; scale } in ghost_ (is_common_def b m; common_told b m 0);
  let a = table_of p first (sheet_of p first w (-1)) blank in let more = series_of b read m t blank 0 in let more = all_maps_of b read m blank 0 more in
  ghost_ (let l = pixels_from p (-1) 0 in tally_of_def All l; whole_told l);
  Pixel_spec.Number (all_of p first a).m :: Pixel_spec.Number (weight_of p first a) :: more

(* {1 Rings with their groups} *)

let rec (class_told @ total) (r : {r : file | 0 <= pixels r && pixels r <= 10_000_000}) (i : {i : int | 0 <= i}) (k : {k : int | 0 <= k && k < pixels r - i}) : {u : unit | nth (as_classes (codes_from r i)) k = as_class (Ring_spec.code (point_of r) (spot_at r (i + k)))} =
  codes_from_def r i; as_classes_def (codes_from r i); nth_def (as_classes (codes_from r i)) k; if k = 0 then () else class_told r (i + 1) (k - 1)
[@@decreases let k : int = k in if 0 < k then k else 0]
(* The numbers of question 2 in the file, and the point. *)
type rings = { long_ : int; point : Ring_spec.point; first : int; many : int }
let[@def] is_rings (b : file) (h : rings) : bool @ ghost = ghost_ (let r = ring_row b in h.long_ = count r && h.point === point_of r && h.first = spots_start r && h.many = pixels r && Circle_laws.is_point h.point)
let (codes_from_file @ total) (b : file @ ghost) (read : ((k : int) -> {v : int | v = number b k}) @ total) (h : {h : rings | Both_laws.fitting b && is_rings b h}) (s : {s : int | let q = behind_rings b in s = weights_start q + pixels q}) (values : {v : int | let q = behind_rings b in v = times (images q) (pixels q)})
    (k : int) : {v : int | v = number (with_codes b) k} =
  let r = ghost_ (ring_row b) in let q = ghost_ (behind_rings b) in let l = ghost_ (as_classes (codes_from r 0)) in
  ghost_ (Both_laws.fitting_def b; Both_laws.parts_told b; is_rings_def b h; Both_laws.row_told b; Place_laws.measured_told q; Place_laws.counts_told q; Place_laws.times_told (images q) (pixels q); with_codes_def b; Both_laws.codes_long r 0; count_def (Given l); around_def q s (Given l) s values; around_told q s (Given l) s values k; File_laws.count_told b; behind_rings_def b);
  let n = h.many in
  if k < 0 || s + n + values <= k then 0
  else if s <= k && k < s + n then begin
    ghost_ (number_def (Given l) (k - s); class_told r 0 (k - s); ring_row_def b);
    let (ring_read @ total) (k : int) : {v : int | v = number r k} = cut_from b read 1 h.long_ k in
    as_class (Ring_code.code_of h.point (Ring_code.spot_of r ring_read h.first n (k - s))) end
  else begin
    let j = if k < s then k else k - n in let from = 1 + h.long_ in ghost_ (cut_told b from (count b - from) j; File_laws.extent_told b); read (from + j) end
let (rings_of @ total) (b : file @ ghost) (r : {r : file | 12 <= count b && r === ring_row b && Ring_code.accepted r} @ ghost) (read : ((k : int) -> {v : int | v = number r k}) @ total) (long_ : {n : int | n = count r}) : {h : rings | is_rings b h} =
  ghost_ (pixels_def r; spots_start_def r; asked_for_def r; Ring_code.point_told r); let h = { long_; point = Ring_code.point_from r read; first = 11 + read 3; many = read 1 } in ghost_ (is_rings_def b h); h
let (long_of @ total) (b : file @ ghost) (read : ((k : int) -> {v : int | v = number b k}) @ total) (length : {n : int | n = count b && 12 <= n}) : {n : int | n = count (ring_row b)} =
  let a = ghost_ (Cut (b, 1, count b - 1)) in
  ghost_ (Both_laws.parts_told b; File_laws.count_told b; cut_told b 1 (count b - 1) 1; cut_told b 1 (count b - 1) 3; ring_row_def b; ring_long_def a; pixels_def a; asked_for_def a; spots_start_def a; cut_told b 1 (ring_long a) 0);
  let n = read 2 in let l = read 4 in if 0 <= n && n <= 10_000_000 && 1 <= l && l <= 256 then 11 + l + 4 * n else 11
let (both_refusal_of @ total) (b : file @ ghost) (read : ((k : int) -> {v : int | v = number b k}) @ total) (bytes : {n : int | n = extent b}) (length : {n : int | n = count b && 12 <= n && number b 1 = 2}) : {v : int | v = both_refusal b} =
  let r = ghost_ (ring_row b) in let q = ghost_ (behind_rings b) in
  ghost_ (both_refusal_def b; Both_laws.parts_told b; File_laws.extent_told b; ring_row_def b; behind_rings_def b; counts_right_def q; weights_start_def q; pixels_def r; extent_def r);
  let long_ = long_of b read length in
  let (ring_read @ total) (k : int) : {v : int | v = number r k} = cut_from b read 1 long_ k in
  let why = Ring_code.refusal_of r ring_read (8 * long_) in
  if why = 21 then 21
  else if length < 1 + long_ + 9 then 2
  else begin
    let from = 1 + long_ in let rest = length - from in
    let (group_read @ total) (k : int) : {v : int | v = number q k} = cut_from b read from rest k in
    if group_read 0 <> 1 then 2
    else if why <> 0 then why
    else begin
      let n = pixels_of q group_read in let g = groups_of q group_read in let t = images_of q group_read in
      if not (0 <= n && n <= 10_000_000 && 1 <= g && g <= 300 && 0 <= t && t <= 1_000 && Bigint.( <= ) (Bigint.mul (big t) (big n)) 1_000_000_000Z) then 11
      else if rest < 9 + g then 2
      else if not (lengths_of q group_read g) then 11
      else begin
        let s = start_of q group_read g + n in let values = times t n in
        if n <> ring_read 1 || bytes <> 8 * (1 + long_ + s + values) then 2
        else begin
          ghost_ (Ring_code.accepted_def r; Ring_laws.accepted_told r; Ring_laws.shaped_told r; Both_laws.fitting_def b; Both_laws.row_told b; let l = as_classes (codes_from r 0) in Both_laws.codes_long r 0; count_def (Given l); Place_laws.measured_told q; Place_laws.counts_told q; Place_laws.times_told t n; with_codes_def b; around_def q s (Given l) s values; around_told q s (Given l) s values 0);
          let h = rings_of b r ring_read long_ in let p = ghost_ (with_codes b) in
          let (here @ total) (k : int) : {v : int | v = number p k} = codes_from_file b read h s values k in
          Group_code.refusal_of p here (8 * (s + n + values)) (s + n + values) end end end end
let (both_fields_of @ total) (b : file @ ghost) (read : ((k : int) -> {v : int | v = number b k}) @ total) (length : {n : int | n = count b && Both_laws.accepted_both b}) (blank : {a : table | Iarray.length a = 257}) : {l : Pixel_spec.field list | l === groups_fields (with_codes b)} =
  let r = ghost_ (ring_row b) in let q = ghost_ (behind_rings b) in
  ghost_ (Both_laws.accepted_both_def b; Both_laws.both_accepted b; Both_laws.parts_told b; File_laws.count_told b; ring_row_def b; behind_rings_def b; Both_laws.fitting_def b; weights_start_def q);
  let long_ = long_of b read length in let from = 1 + long_ in
  let (ring_read @ total) (k : int) : {v : int | v = number r k} = cut_from b read 1 long_ k in
  let (group_read @ total) (k : int) : {v : int | v = number q k} = cut_from b read from (length - from) k in
  let n = pixels_of q group_read in let s = start_of q group_read (groups_of q group_read) + n in let values = times (images_of q group_read) n in
  let h = rings_of b r ring_read long_ in let p = ghost_ (with_codes b) in
  let (here @ total) (k : int) : {v : int | v = number p k} = codes_from_file b read h s values k in
  Group_code.fields_of p here blank
