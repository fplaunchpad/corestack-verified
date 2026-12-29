(* The sums of all groups in one image, in one pass over its pixels: an array has the sums for each class, and the last place those of the pixels
   without one. The file is the string [s], and nothing of it is copied. *)
open Number_spec
open Group_spec
open Asked_spec
open Tally_laws
open Borrow_iarray
module View = Vox_string_view

type table = tally iarray
(* Each place from [c] on has the sums over the pixels of [l] that stand there. *)
let[@def] rec filled (a : table) (l : pixel list) (c : int) : bool @ ghost = ghost_ (if 0 <= c && c < 257 then Vox_iarray.at a c === Some (gather [ c ] l) && filled a l (c + 1) else true)
[@@decreases let c : int = c in if 0 <= c && c < 257 then 257 - c else 0]
let rec (filled_at @ total) (a : table) (l : pixel list) (c : {c : int | 0 <= c && c < 257}) (from : {f : int | 0 <= f && f <= c && filled a l f}) : {u : unit | Vox_iarray.at a c === Some (gather [ c ] l)} =
  filled_def a l from; if from = c then () else filled_at a l c (from + 1)
[@@decreases let c : int = c in let from : int = from in c - from]
let (place_range @ total) (p : pixel) : {u : unit | 0 <= place_of p && place_of p < 257} = place_of_def p
(* One pixel more changes one place. *)
let rec (filled_more @ total) (a : {a : table | Iarray.length a = 257}) (l : pixel list) (p : pixel) (v : {v : tally | v === added p (gather [ place_of p ] l)}) (from : {f : int | 0 <= f && f <= 257 && filled a l f}) :
    {u : unit | filled (Vox_iarray.updated a (place_of p) v) (p :: l) from} =
  let d = place_of p in place_range p; let r = Vox_iarray.updated a d v in filled_def a l from; filled_def r (p :: l) from;
  if from < 257 then begin Vox_iarray.updated_read a d v from; gather_def [ from ] (p :: l); among_def d [ from ]; among_def d []; filled_more a l p v (from + 1) end else ()
[@@decreases let from : int = from in 257 - from]

(* {1 An empty table} *)

let rec (blank_more @ total) (a : {a : table | Iarray.length a = 257}) (c : {c : int | 0 <= c && c < 257}) (from : {f : int | c < f && f <= 257 && filled a [] f}) : {u : unit | filled (Vox_iarray.updated a c (nothing ())) [] from} =
  let r = Vox_iarray.updated a c (nothing ()) in filled_def a [] from; filled_def r [] from; if from < 257 then begin Vox_iarray.updated_read a c (nothing ()) from; blank_more a c (from + 1) end else ()
[@@decreases let from : int = from in 257 - from]
type owned = tally Owned_array.t
let rec (clear @ total) (c : {c : int | 0 <= c && c <= 257}) (a : {a : owned | Iarray.length (Owned_array.contents a) = 257 && filled (Owned_array.contents a) [] c} @ unique) :
    {r : owned | Iarray.length (Owned_array.contents r) = 257 && filled (Owned_array.contents r) [] 0} @ unique =
  if c = 0 then a
  else begin
    let before = ghost_ (Owned_array.contents (borrow_ a)) in let zero = nothing () in
    ghost_ (blank_more before (c - 1) c; let r = Vox_iarray.updated before (c - 1) zero in filled_def r [] (c - 1); Vox_iarray.updated_read before (c - 1) zero (c - 1); Vox_iarray.updated_length before (c - 1) zero; gather_def [ c - 1 ] []);
    clear (c - 1) (Owned_array.set a (c - 1) zero) end
[@@decreases let c : int = c in c]

(* {1 One pass}  [n] pixels, and the places in the file of the first weight, the first class and the first value of image [t]. *)

type sheet = { n : int; w : int; c : int; v : int; t : int; lo : int; hi : int }
let[@def] is_sheet (b : bytes) (h : sheet) : bool =
  h.n = pixels b && h.w = weights_start b && h.c = classes_start b && (h.t < 0 || h.v = image_start b h.t) && h.lo = number b 4 && h.hi = number b 5
let (missing_is @ total) (u : unit) : {u : unit | Pixel_spec.missing = -1_000_000_000_000_000_000} = ()
let (place_at @ total) (s : string) (h : {h : sheet | is_sheet (View.contents s) h}) (i : int) : {d : int | d = place_of (pixel_at (View.contents s) h.t i) && 0 <= d && d < 257} =
  ghost_ (let b = View.contents s in missing_is (); is_sheet_def b h; pixel_at_def b h.t i; there_def (number b (classes_start b + i)); place_of_def (pixel_at b h.t i));
  let c = Pixel_code.number_of s (h.c + i) in if 0 <= c && c <= 255 then c else 256
let (added_at @ total) (s : string) (h : {h : sheet | is_sheet (View.contents s) h}) (i : int) (old : tally) : {r : tally | r === added (pixel_at (View.contents s) h.t i) old} =
  ghost_ (let b = View.contents s in is_sheet_def b h; pixel_at_def b h.t i; big_def (number b (weights_start b + i)); kept_def (number b 4) (number b (image_start b h.t + i)) (number b 5); added_def (pixel_at b h.t i) old);
  let w = Bigint.of_int (Pixel_code.number_of s (h.w + i)) in
  let m = Bigint.add 1Z old.m in let sum = Bigint.add w old.s in
  if h.t < 0 then { old with m; s = sum }
  else begin
    let v = Pixel_code.number_of s (h.v + i) in
    if v = Pixel_spec.missing || v < h.lo || h.hi < v then { old with m; s = sum }
    else { m; s = sum; k = Bigint.add 1Z old.k; ks = Bigint.add w old.ks; q = Bigint.add (Bigint.mul w (Bigint.of_int v)) old.q } end
(* The pixels from [i] on are in the table, and those before are added. *)
let rec (pass @ total) (s : string) (h : {h : sheet | is_sheet (View.contents s) h}) (i : {i : int | i <= h.n})
    (a : {a : owned | Iarray.length (Owned_array.contents a) = 257 && filled (Owned_array.contents a) (pixels_from (View.contents s) h.t i) 0} @ unique) :
    {r : owned | Iarray.length (Owned_array.contents r) = 257 && filled (Owned_array.contents r) (pixels_from (View.contents s) h.t (if i <= 0 then i else 0)) 0} @ unique =
  if i <= 0 then a
  else begin
    let b = ghost_ (View.contents s) in let before = ghost_ (Owned_array.contents (borrow_ a)) in
    let j = i - 1 in let d = place_at s h j in let old = Owned_array.get (borrow_ a) d in
    let l = ghost_ (pixels_from b h.t i) in let p = ghost_ (pixel_at b h.t j) in
    ghost_ (filled_at before l d 0);
    let r = added_at s h j old in
    ghost_ (filled_more before l p r 0; Vox_iarray.updated_length before d r; pixels_from_def b h.t j; is_sheet_def b h);
    pass s h j (Owned_array.set a d r) end
[@@decreases let i : int = i in if 0 < i then i else 0]
(* [blank] only gives the array its length. *)
let (table_of @ total) (s : string) (h : {h : sheet | is_sheet (View.contents s) h && 0 <= h.n}) (blank : {a : table | Iarray.length a = 257}) :
    {r : table | Iarray.length r = 257 && filled r (pixels_from (View.contents s) h.t 0) 0} =
  ghost_ (filled_def blank [] 257; pixels_from_def (View.contents s) h.t h.n; is_sheet_def (View.contents s) h);
  Owned_array.into_iarray (pass s h h.n (clear 257 (Owned_array.of_iarray blank)))

(* {1 The sums of a group} *)

let rec (sums_of @ total) (a : {a : table | Iarray.length a = 257}) (l : {l : pixel list | filled a l 0} @ ghost) (cs : {cs : int list | apart cs && all_in cs 256}) : {r : tally | r === gather cs l} =
  ghost_ (apart_def cs; all_in_def cs 256);
  match cs with
  | [] -> ghost_ (gather_none l); nothing ()
  | c :: later -> let r = sums_of a (ghost_ l) later in ghost_ (filled_at a l c 0; one_place_more c later l; Vox_iarray.at_get a c); plus (Vox_iarray.get a c) r
