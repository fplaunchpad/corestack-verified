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

let rec (status_place @ total) (n : {n : int | 6 <= n && n <= 40}) (t : {t : int | 1 <= t && t <= n + 1}) (k : {k : int | 0 <= k && k <= n - t}) :
    {u : unit | Plain.nth (status_from n t) k = status_at n (t + k)} =
  status_from_def n t; Plain.nth_def (status_from n t) k; if k = 0 then () else status_place n (t + 1) (k - 1)
[@@decreases let k : int = k in k]

let rec (status_length @ total) (n : {n : int | 6 <= n && n <= 40}) (t : {t : int | 1 <= t && t <= n + 1}) : {u : unit | Plain.has_length (status_from n t) (n - t + 1)} =
  status_from_def n t; Plain.has_length_def (status_from n t) (n - t + 1); if t <= n then status_length n (t + 1) else ()
[@@decreases let n : int = n in let t : int = t in n - t + 1]

(* The byte of year [t + 1] is the next one, and after year n comes year 1 of the next row. *)
let rec (next_byte @ total) (n : int) (p : {p : int | -1 <= p}) (t : int) : {u : unit | before n p (t + 1) = before n p t + 1} =
  before_def n p t; before_def n p (t + 1); if 0 < p then next_byte n (p - 1) t else ()
[@@decreases let p : int = p in if 0 < p then p else 0]

let rec (next_row @ total) (n : int) (p : {p : int | -1 <= p && p < 4_611_686_018_427_387_903}) : {u : unit | before n p (n + 1) = before n (p + 1) 1} =
  before_def n p (n + 1); before_def n (p + 1) 1; before_def n p 1; before_def n 0 1; if 0 < p then next_row n (p - 1) else ()
[@@decreases let p : int = p in if 0 < p then p else 0]

(* The numbers of [l] after the first [k]. *)
let[@def] rec tail (l : int list) (k : int) : int list = if k <= 0 then l else match l with [] -> [] | _ :: later -> tail later (k - 1)

let rec (tail_is @ total) (l : int list) (n : {n : int | Plain.has_length l n && 0 <= n}) (k : {k : int | 0 <= k && k <= n}) :
    {u : unit | match tail l k with [] -> k = n | v :: later -> k < n && v = Plain.nth l k && later === tail l (k + 1)} =
  tail_def l k; tail_def l (k + 1); Plain.nth_def l k; Plain.has_length_def l n;
  match l with [] -> () | _ :: later -> tail_def later 0; if k = 0 then () else tail_is later (n - 1) (k - 1)

(* {2 Writing}  [f] gets the bytes of OUT one after another, each with its row and its year, and hands a state
   on. [seen] is any way to say how many bytes a state has got. *)

(* Row [p]. [l] are its bytes, which [same] says. *)
let row (type a) (s : string) (n : {n : int | n = byte (View.contents s) 0 && 6 <= n && n <= 40}) (p : {p : int | -1 <= p}) (l : {l : int list | Plain.has_length l n})
    (same : ((t : {t : int | 1 <= t && t <= n}) -> {u : unit | Plain.nth l (t - 1) = in_row (View.contents s) p t}) @ total ghost)
    (seen : (a @ immutable -> int) @ total ghost)
    (f : (p : int) -> (t : int) -> {v : int | v = in_row (View.contents s) p t} -> {x : a | seen x = before (byte (View.contents s) 0) p t} -> {x : a | seen x = before (byte (View.contents s) 0) p t + 1})
    (x : {x : a | seen x = before (byte (View.contents s) 0) p 1}) : {x : a | seen x = before (byte (View.contents s) 0) p (n + 1)} =
  let rec go : (t : {t : int | 1 <= t && t <= n + 1}) -> {r : int list | r === tail l (t - 1)} -> {x : a | seen x = before (byte (View.contents s) 0) p t} -> {x : a | seen x = before (byte (View.contents s) 0) p (n + 1)} = fun t r x ->
    ghost_ (tail_is l n (t - 1));
    match r with
    | [] -> x
    | v :: later ->
      ghost_ (same t; next_byte n p t);
      let x = f p t v x in go (t + 1) later x in
  ghost_ (tail_def l 0);
  go 1 l x

(* All bytes of OUT for an accepted file. *)
let write (type a) (s : string) (pixels : {k : int | k = pixels (View.contents s) && 0 <= k}) (seen : (a @ immutable -> int) @ total ghost)
    (f : (p : int) -> (t : int) -> {v : int | v = in_row (View.contents s) p t} -> {x : a | seen x = before (byte (View.contents s) 0) p t} -> {x : a | seen x = before (byte (View.contents s) 0) p t + 1})
    (x : {x : a | seen x = 0}) : {x : a | seen x = before (byte (View.contents s) 0) pixels 1} =
  ghost_ (pixels_def (View.contents s); header_good_def (View.contents s));
  let r = rule_of s in
  let n = byte_of s 0 in
  let rec go : (p : {p : int | 0 <= p && p <= pixels}) -> (at : {a : int | a = start n p}) -> {x : a | seen x = before (byte (View.contents s) 0) p 1} -> {x : a | seen x = before (byte (View.contents s) 0) pixels 1} = fun p at x ->
    if p < pixels then begin
      let h = history_of s n at in
      ghost_ (Map_laws.pixel_good (View.contents s) p; pixel_def (View.contents s) p; Corrected.answer_def r h;
        history_good_def h; result_of_def r h; history_at_def (View.contents s) n at; Map_laws.row_size (View.contents s) at n;
        let o = pixel (View.contents s) p in Told.says r h o 1; Plain.says_def r h o n 1; next_row n p);
      let x = row s n p (Years.classes_of r h) (ghost_ (fun t -> in_row_def (View.contents s) p t)) seen f x in
      go (p + 1) (next n p at) x
    end else x in
  let l = status n in
  ghost_ (start_def n 0; before_def n (-1) 1; next_row n (-1); status_length n 1);
  let x = row s n (-1) l (ghost_ (fun t -> in_row_def (View.contents s) (-1) t; status_place n 1 (t - 1))) seen f x in
  go 0 53 x
