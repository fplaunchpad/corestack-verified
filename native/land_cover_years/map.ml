(* Whole maps as they run. The file is a string, and nothing of it is copied but the pixel at hand. *)
open Years_spec
open Corrected
open Map_spec
module View = Vox_string_view

let[@inline] (byte_of @ total) (s : string) (i : int) : {v : int | v = byte (View.contents s) i} =
  ghost_ (byte_def (View.contents s) i; Vox_iarray.at_outside (View.contents s) i);
  if 0 <= i && i < View.length s then code (View.get s i) else -1

let rec (row_of @ total) (s : string) (at : int) (n : int) : {l : int list | l === row (View.contents s) at n} =
  ghost_ (row_def (View.contents s) at n);
  if 0 < n then begin let v = byte_of s at in v :: row_of s (at + 1) (n - 1) end else []
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@inline] (history_of @ total) (s : string) (n : int) (at : int) : {h : history | h === history_at (View.contents s) n at} =
  ghost_ (history_at_def (View.contents s) n at);
  { y = row_of s at n; crop = row_of s (at + n) n }

let (rule_of @ total) (s : string) : {r : rule | r === rule_in (View.contents s)} =
  ghost_ (rule_in_def (View.contents s));
  { table = Words.filled Words.zeros_49 0 (row_of s 4 49); later = byte_of s 1; same = byte_of s 2; again = byte_of s 3 }

(* [k] pixels before byte [at] are accepted. *)
let rec (count @ total) (s : string) (n : {n : int | 6 <= n && n <= 40}) (at : {i : int | 0 <= i && i <= Iarray.length (View.contents s)}) (k : {k : int | 0 <= k && k <= at}) :
    {o : int | o = (let rest = pixels_from (View.contents s) n at in if rest < 0 then -1 else k + rest)} =
  ghost_ (pixels_from_def (View.contents s) n at; if 2 * n <= Iarray.length (View.contents s) - at then Map_laws.fits (View.contents s) n (at + 2 * n) else ());
  let length = View.length s in
  if at = length then k
  else if 2 * n <= length - at && Years.history_check (history_of s n at) then count s n (at + 2 * n) (k + 1)
  else -1
[@@decreases let i : int = at in View.length s - i]

let (pixels_of @ total) (s : string) : {k : int | k = pixels (View.contents s)} =
  ghost_ (pixels_def (View.contents s); header_good_def (View.contents s));
  let n = byte_of s 0 in
  ghost_ (if 53 <= Iarray.length (View.contents s) && 6 <= n && n <= 40 then Map_laws.fits (View.contents s) n 53 else ());
  if 53 <= View.length s && 6 <= n && n <= 40 && Years.rule_check (rule_of s) then count s n 53 0 else -1

(* The number of years of an accepted file. *)
let (years @ total) (s : string) (k : {k : int | k = pixels (View.contents s) && 0 <= k}) : {n : int | n = byte (View.contents s) 0 && 6 <= n && n <= 40} =
  ghost_ (pixels_def (View.contents s); header_good_def (View.contents s)); byte_of s 0

(* {1 The pixels one after another} *)

let[@inline] (next @ total) (n : {n : int | 6 <= n && n <= 40}) (p : {p : int | 0 <= p && p < 4_611_686_018_427_387_903}) (at : {a : int | a = start n p}) : {a : int | a = start n (p + 1)} =
  ghost_ (start_def n (p + 1)); at + 2 * n

(* The statuses, which are the same for every pixel. *)
let rec (status_after @ total) (n : {n : int | 6 <= n && n <= 40}) (t : {t : int | 1 <= t && t <= n + 1}) : {l : int list | l === status_from n t} =
  ghost_ (status_from_def n t; status_at_def n t);
  if t <= n then (if t = n then 0 else 1) :: status_after n (t + 1) else []
[@@decreases let n : int = n in let t : int = t in n - t + 1]

let (status @ total) (n : {n : int | 6 <= n && n <= 40}) : {l : int list | l === status_from n 1} = status_after n 1

(* Calls [f] with every pixel of an accepted file, in order, and its answer. *)
let each (s : string) (pixels : {k : int | k = pixels (View.contents s) && 0 <= k})
    (f : (p : int) -> {o : result | o === pixel (View.contents s) p} -> unit) : unit =
  ghost_ (pixels_def (View.contents s); header_good_def (View.contents s));
  let r = rule_of s in
  let n = byte_of s 0 in
  let same = status n in
  let rec go : (p : {p : int | 0 <= p && p <= pixels}) -> (at : {a : int | a = start n p}) -> unit = fun p at ->
    if p < pixels then begin
      let h = history_of s n at in
      ghost_ (Map_laws.pixel_good (View.contents s) p; pixel_def (View.contents s) p);
      ghost_ (history_good_def h; result_of_def r h; history_at_def (View.contents s) n at; Map_laws.row_size (View.contents s) at n);
      f p { classes = Years.classes_of r h; status = same };
      go (p + 1) (next n p at)
    end in
  ghost_ (start_def n 0);
  go 0 53
