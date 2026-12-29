(* The code for a question about groups: refusing and answering. *)
open Number_spec
open Pixel_code
open Group_spec
open Asked_spec
open Tally_laws
open Tally_code
open Layout_laws

(* {1 Numbers} *)

let rec (run_of @ total) (s : string) (at : int) (n : int) : {l : int list | l === run (View.contents s) at n} =
  ghost_ (run_def (View.contents s) at n); if 0 < n then (let v = number_of s at in v :: run_of s (at + 1) (n - 1)) else []
[@@decreases let n : int = n in if 0 < n then n else 0]
let rec (all_fit_of @ total) (s : string) (at : int) (low : int) (high : int) (gaps : bool) (all : bool @ ghost) (n : {n : int | all = all_fit (View.contents s) at n low high gaps}) : {t : bool | t = all} =
  ghost_ (all_fit_def (View.contents s) at n low high gaps);
  if 0 < n then (if fits (number_of s (at + n - 1)) low high gaps then all_fit_of s at low high gaps (ghost_ all) (n - 1) else false) else true
[@@decreases let n : int = n in if 0 < n then n else 0]
let (fit_of @ total) (s : string) (at : int) (n : int) (low : int) (high : int) (gaps : bool) : {t : bool | t = all_fit (View.contents s) at n low high gaps} =
  all_fit_of s at low high gaps (ghost_ (all_fit (View.contents s) at n low high gaps)) n

let (pixels_of @ total) (s : string) : {n : int | n = pixels (View.contents s)} = ghost_ (pixels_def (View.contents s)); number_of s 1
let (groups_of @ total) (s : string) : {n : int | n = groups (View.contents s)} = ghost_ (groups_def (View.contents s)); number_of s 2
let (images_of @ total) (s : string) : {n : int | n = images (View.contents s)} = ghost_ (images_def (View.contents s)); number_of s 3
let (length_of @ total) (s : string) (j : int) : {n : int | n = list_length (View.contents s) j} = ghost_ (list_length_def (View.contents s) j); number_of s (9 + j)
let rec (start_of @ total) (s : string) (j : int) : {n : int | n = list_start (View.contents s) j} =
  ghost_ (list_start_def (View.contents s) j); if 0 < j then (let n = length_of s (j - 1) in start_of s (j - 1) + (if n < 0 then 0 else n)) else 9 + groups_of s
[@@decreases let j : int = j in if 0 < j then j else 0]
let rec (lengths_of @ total) (s : string) (j : int) : {t : bool | t = lengths_right (View.contents s) j} =
  ghost_ (lengths_right_def (View.contents s) j); if 0 < j then (let n = length_of s (j - 1) in if n = -1 || (1 <= n && n <= 256) then lengths_of s (j - 1) else false) else true
[@@decreases let j : int = j in if 0 < j then j else 0]

(* {1 Refusals} *)

let (refusal_of @ total) (s : string) : {v : int | v = groups_refusal (View.contents s)} =
  ghost_ (let b = View.contents s in groups_refusal_def b; counts_right_def b; limits_right_def b; weights_start_def b; classes_start_def b; image_start_def b 0; image_start_def b (images b));
  let n = pixels_of s in let g = groups_of s in let t = images_of s in
  if not (0 <= n && n <= 10_000_000 && 1 <= g && g <= 300 && 0 <= t && t <= 1_000 && Bigint.( <= ) (Bigint.mul (big t) (big n)) 1_000_000_000Z) then 11
  else if count_of s < 9 + g then 2
  else if not (lengths_of s g) then 11
  else begin
    let w = start_of s g in
    if View.length s <> 8 * (w + 2 * n + times t n) then 2
    else if not (fit_of s w n 1 1_000_000_000_000 false) then 12
    else if not (fit_of s (w + n) n 0 255 true) then 13
    else if not (fit_of s (9 + g) (w - (9 + g)) 0 255 false) then 13
    else if not (fits (number_of s 4) (-10_000_000_000_000) 10_000_000_000_000 false && fits (number_of s 5) (-10_000_000_000_000) 10_000_000_000_000 false && number_of s 4 <= number_of s 5) then 14
    else if not (fit_of s (w + 2 * n + times 0 n) (times t n) (-10_000_000_000_000) 10_000_000_000_000 true) then 15
    else if not (fits (number_of s 6) 0 1_000_000 false) then 16
    else if not (fits (number_of s 7) 1 1_000_000_000 false && fits (number_of s 8) 1 1_000_000_000_000 false) then 17
    else 0 end

(* {1 The tables of the images} *)

let (sheet_of @ total) (s : string) (w : {w : int | w = weights_start (View.contents s)}) (t : int) : {h : sheet | is_sheet (View.contents s) h && h.t = t && h.n = pixels (View.contents s)} =
  let n = pixels_of s in let h = { n; w; c = w + n; v = (if t < 0 then 0 else w + 2 * n + times t n); t; lo = number_of s 4; hi = number_of s 5 } in
  ghost_ (let b = View.contents s in is_sheet_def b h; classes_start_def b; image_start_def b t); h
(* A table for each image from [t] on. *)
let[@def] rec tabled (b : bytes) (a : table list) (t : int) : bool @ ghost = ghost_ (
  if 0 <= t && t < images b then (match a with [] -> false | x :: later -> Iarray.length x = 257 && filled x (pixels_from b t 0) 0 && tabled b later (t + 1)) else a === [])
[@@decreases let t : int = t in let n : int = images b in if 0 <= t && t < n then n - t else 0]
let rec (tables_of @ total) (s : string) (w : {w : int | w = weights_start (View.contents s) && 0 <= pixels (View.contents s)}) (blank : {a : table | Iarray.length a = 257})
    (t : {t : int | 0 <= t && t <= images (View.contents s)}) (a : {a : table list | tabled (View.contents s) a t}) : {r : table list | tabled (View.contents s) r 0} =
  if t = 0 then a else begin
    let x = table_of s (sheet_of s w (t - 1)) blank in let r = x :: a in ghost_ (tabled_def (View.contents s) r (t - 1)); tables_of s w blank (t - 1) r end
[@@decreases let t : int = t in if 0 < t then t else 0]

(* {1 The answer} *)

type spread = int list
let[@def] is_spread (b : bytes) (j : int) (cs : spread) : bool @ ghost = ghost_ (cs === places (group_of b j) && is_group (group_of b j))
let (spread_of @ total) (s : string) (j : {j : int | accepted (View.contents s) && 0 <= j && j < groups (View.contents s)}) : {cs : spread | is_spread (View.contents s) j cs} =
  let n = length_of s j in ghost_ (let b = View.contents s in is_group_told b j; group_of_def b j);
  let g = if n = -1 then All else Listed (run_of s (start_of s j) n) in let cs = places g in ghost_ (is_spread_def (View.contents s) j cs); cs
let (sums_for @ total) (s : string) (j : int) (cs : {cs : spread | is_spread (View.contents s) j cs}) (t : int) (a : {a : table | Iarray.length a = 257 && filled a (pixels_from (View.contents s) t 0) 0}) :
    {r : tally | r === tally_of (group_of (View.contents s) j) (pixels_from (View.contents s) t 0)} =
  ghost_ (let b = View.contents s in is_spread_def b j cs; places_fair (group_of b j); gathered (group_of b j) (pixels_from b t 0)); sums_of a (ghost_ (pixels_from (View.contents s) t 0)) cs

type scale = { least : Bigint.t; a : Bigint.t; b : Bigint.t; n : Bigint.t }
let[@def] is_scale (f : bytes) (c : scale) : bool = Bigint.equal c.least (big (number f 6)) && Bigint.equal c.a (big (number f 7)) && Bigint.equal c.b (big (number f 8)) && Bigint.equal c.n (big (pixels f))
let rec (images_answer_of @ total) (s : string) (c : {c : scale | is_scale (View.contents s) c}) (j : int) (cs : {cs : spread | is_spread (View.contents s) j cs}) (t : {t : int | 0 <= t})
    (a : {a : table list | tabled (View.contents s) a t}) (rest : Pixel_spec.field list) : {l : Pixel_spec.field list | l === images_answer (View.contents s) j t rest} =
  ghost_ (tabled_def (View.contents s) a t; images_answer_def (View.contents s) j t rest; is_scale_def (View.contents s) c);
  match a with
  | [] -> rest
  | x :: later -> let u = sums_for s j cs t x in let more = images_answer_of s c j cs (t + 1) later rest in image_fields c.least c.a c.b c.n u more
[@@decreases let t : int = t in let n : int = images_of s in if 0 <= t && t < n then n - t else 0]
let rec (all_images_of @ total) (s : string) (c : {c : scale | is_scale (View.contents s) c}) (a : {a : table list | tabled (View.contents s) a 0}) (j : {j : int | accepted (View.contents s) && 0 <= j}) :
    {l : Pixel_spec.field list | l === all_images (View.contents s) j} =
  ghost_ (all_images_def (View.contents s) j);
  if j < groups_of s then begin let cs = spread_of s j in let more = all_images_of s c a (j + 1) in images_answer_of s c j cs 0 a more end else []
[@@decreases let j : int = j in let n : int = groups_of s in if 0 <= j && j < n then n - j else 0]
let rec (groups_answer_of @ total) (s : string) (n : {n : Bigint.t | n = big (pixels (View.contents s))}) (whole : Bigint.t) (a : {a : table | Iarray.length a = 257 && filled a (pixels_from (View.contents s) (-1) 0) 0})
    (j : {j : int | accepted (View.contents s) && 0 <= j}) (rest : Pixel_spec.field list) : {l : Pixel_spec.field list | l === groups_answer (View.contents s) whole j rest} =
  ghost_ (groups_answer_def (View.contents s) whole j rest);
  if j < groups_of s then begin let u = sums_for s j (spread_of s j) (-1) a in let more = groups_answer_of s n whole a (j + 1) rest in group_fields n whole u more end else rest
[@@decreases let j : int = j in let n : int = groups_of s in if 0 <= j && j < n then n - j else 0]

(* The area is the group of all pixels, and those without a class stand in the last place. *)
let rec (whole_told @ total) (l : pixel list) : {u : unit | members All l === l} = members_def All l; match l with [] -> () | p :: later -> is_member_def All p; whole_told later
let[@def] rec classed (l : pixel list) : bool = match l with [] -> true | p :: later -> (match p.kind with None -> true | Some c -> 0 <= c && c <= 255) && classed later
let rec (open_told @ total) (l : {l : pixel list | classed l}) : {u : unit | Bigint.equal (gather [ 256 ] l).s (weights (without_class l))} =
  classed_def l; gather_def [ 256 ] l; without_class_def l; weights_def (without_class l);
  match l with [] -> nothing_def () | p :: later -> open_told later; among_def (place_of p) [ 256 ]; among_def (place_of p) []; place_of_def p; added_def p (gather [ 256 ] later)
let rec (classed_told @ total) (b : {b : bytes | accepted b}) (t : int) (i : int) : {u : unit | classed (pixels_from b t i)} =
  pixels_from_def b t i; classed_def (pixels_from b t i);
  if 0 <= i && i < pixels b then begin
    accepted_told b; fit_at b (classes_start b) (pixels b) 0 255 true i; let v = number b (classes_start b + i) in fits_def v 0 255 true; pixel_at_def b t i; there_def v; classed_told b t (i + 1) end else ()
[@@decreases let i : int = i in let n : int = pixels b in if 0 <= i && i < n then n - i else 0]
let (area_of @ total) (s : string) (a : {a : table | accepted (View.contents s) && Iarray.length a = 257 && filled a (pixels_from (View.contents s) (-1) 0) 0}) (u : {u : tally | u === tally_of All (pixels_from (View.contents s) (-1) 0)}) (rest : Pixel_spec.field list) :
    {l : Pixel_spec.field list | l === area_fields (pixels_from (View.contents s) (-1) 0) rest} =
  ghost_ (let b = View.contents s in let l = pixels_from b (-1) 0 in area_fields_def l rest; whole_told l; tally_of_def All l; classed_told b (-1) 0; open_told l; filled_at a l 256 0; Vox_iarray.at_get a 256);
  Pixel_spec.Number u.m :: Pixel_spec.Number u.s :: Pixel_spec.Number (Vox_iarray.get a 256).s :: rest
let (all_of @ total) (s : string) (a : {a : table | Iarray.length a = 257 && filled a (pixels_from (View.contents s) (-1) 0) 0}) : {u : tally | u === tally_of All (pixels_from (View.contents s) (-1) 0)} =
  ghost_ (is_group_def All; places_fair All; gathered All (pixels_from (View.contents s) (-1) 0)); sums_of a (ghost_ (pixels_from (View.contents s) (-1) 0)) (places All)
let (fields_of @ total) (s : string) (blank : {a : table | accepted (View.contents s) && Iarray.length a = 257}) : {l : Pixel_spec.field list | l === groups_fields (View.contents s)} =
  ghost_ (let b = View.contents s in groups_fields_def b; accepted_told b; counts_right_def b; weights_start_def b; tabled_def b [] (images b));
  let w = start_of s (groups_of s) in let n = big (pixels_of s) in
  let c = { least = big (number_of s 6); a = big (number_of s 7); b = big (number_of s 8); n } in ghost_ (is_scale_def (View.contents s) c);
  let a = table_of s (sheet_of s w (-1)) blank in let u = all_of s a in ghost_ (let l = pixels_from (View.contents s) (-1) 0 in tally_of_def All l; whole_told l);
  let images_ = tables_of s w blank (images_of s) [] in
  let more = all_images_of s c images_ 0 in let more = groups_answer_of s n u.s a 0 more in area_of s a u more
