(* The code of section 5: it reads the numbers of the file from its bytes, in numbers of the machine, and gives one byte for one pixel after
   the other. *)
open Text_spec
open Bytes_spec
open Bytes_read
open Potential_spec
module View = Vox_string_view

(* {1 Reading} *)

(* A density as a number of the machine, and [strange] when it is none that is allowed. *)
let[@def] strange (u : unit) : int = 2_000_000_000_000_000
let[@def] stands_for (v : int) (exact : Bigint.t) : bool = if is_missing exact || not (far exact) then Bigint.equal (Bigint.of_int v) exact else v = strange ()
let[@inline] (value_at @ total) (s : string) (i : {i : int | 0 <= i && i <= Iarray.length (View.contents s) - 8}) : {v : int | stands_for v (word (View.contents s) i)} =
  let b = ghost_ (View.contents s) in
  let low = four_of s i in let high = upper_of s (i + 4) in
  ghost_ (word_def b i; strange_def (); let w = word b i in far_def w; is_missing_def w);
  if -500_000_000 <= high && high <= 500_000_000 then begin
    let v = 4_294_967_296 * high + low in
    let v = if (-1_000_000_000_000_000 <= v && v <= 1_000_000_000_000_000) || v = -1_000_000_000_000_000_000 then v else 2_000_000_000_000_000 in
    ghost_ (stands_for_def v (word b i)); v end
  else begin ghost_ (stands_for_def 2_000_000_000_000_000 (word b i)); 2_000_000_000_000_000 end

(* {1 Refusals} *)

(* The file is as long as its [n] pixels need. *)
let[@def] is_whole (b : characters) (n : int) : bool = n = count b && 0 <= n && n <= 1_000_000_000 && Iarray.length b = 32 + 11 * n
(* [all] is the answer for all pixels when it is the one for those from [i] on. *)
let rec (marks_of @ total) (s : string) (n : {n : int | is_whole (View.contents s) n}) (all : bool @ ghost) (i : {i : int | 0 <= i && i <= n && all = all_marks (View.contents s) i}) : {r : bool | r = all} =
  ghost_ (let b = View.contents s in is_whole_def b n; all_marks_def b i; marks_right_def b i; lineament_def b i; rock_def b i; spot_def i);
  if i < n then begin let at = 32 + 11 * i in if byte s (at + 8) <= 1 && byte s (at + 9) <= 2 && byte s (at + 10) <= 3 then marks_of s n (ghost_ all) (i + 1) else false end else true
[@@decreases let i : int = i in let n : int = n in if i <= n then n - i else 0]
let rec (near_of @ total) (s : string) (n : {n : int | is_whole (View.contents s) n}) (all : bool @ ghost) (i : {i : int | 0 <= i && i <= n && all = all_near (View.contents s) i}) : {r : bool | r = all} =
  ghost_ (let b = View.contents s in is_whole_def b n; all_near_def b i; density_def b i; spot_def i);
  if i < n then begin
    let v = value_at s (32 + 11 * i) in
    ghost_ (let w = density (View.contents s) i in stands_for_def v w; strange_def (); is_missing_def w; far_def w);
    if v = 2_000_000_000_000_000 then false else near_of s n (ghost_ all) (i + 1) end
  else true
[@@decreases let i : int = i in let n : int = n in if i <= n then n - i else 0]

(* The reason, or the number of pixels when there is none. *)
type judged = Bad of int | Good of int
let (judge @ total) (s : string) : {r : judged | match r with Bad why -> why <> 0 && refusal (View.contents s) = why | Good n -> refusal (View.contents s) = 0 && is_whole (View.contents s) n} =
  let b = ghost_ (View.contents s) in
  ghost_ (refusal_def b; is_own_def b; count_def b; whole_def (word b 24); spot_def (count b));
  if View.length s < 32 then Bad 1
  else begin
    let kind = word_of s 0 in let n = word_of s 24 in
    if not (Bigint.equal kind 0Z || Bigint.equal kind 1Z) || Bigint.( < ) n 0Z then Bad 1
    else if Bigint.( < ) 1_000_000_000Z n then Bad 51
    else begin
      let n = whole n in
      if View.length s <> 32 + 11 * n then Bad 2
      else begin
        ghost_ (is_whole_def b n);
        if not (marks_of s n (ghost_ (all_marks b 0)) 0) then Bad 2
        else begin
          let lo = word_of s 8 in let hi = word_of s 16 in let own = Bigint.equal kind 0Z in
          if not own && (far lo || far hi) then Bad 52 else if not own && Bigint.( < ) hi lo then Bad 53
          else if not (near_of s n (ghost_ (all_near b 0)) 0) then Bad 54 else Good n end end end end

(* {1 The limits} *)

type found = { any : bool; lo : int; hi : int }
let[@def transparent] is_near (v : int) : bool = -1_000_000_000_000_000 <= v && v <= 1_000_000_000_000_000
let[@def] is_found (f : found) (l : limits) : bool =
  is_near f.lo && is_near f.hi && (match l with Without -> not f.any | Between (lo, hi) -> f.any && Bigint.equal (Bigint.of_int f.lo) lo && Bigint.equal (Bigint.of_int f.hi) hi)

let rec (near_at @ total) (b : characters) (n : {n : int | is_whole b n}) (i : {i : int | 0 <= i && all_near b i}) (k : {k : int | i <= k && k < n}) : {u : unit | is_missing (density b k) || not (far (density b k))} =
  is_whole_def b n; all_near_def b i; if k = i then () else near_at b n (i + 1) k
[@@decreases let k : int = k in let i : int = i in k - i]
(* The density of a pixel of a file that is not refused. *)
type accepted = {s : string | refusal (View.contents s) = 0}
let[@inline] (density_of @ total) (s : accepted) (n : {n : int | is_whole (View.contents s) n}) (i : {i : int | 0 <= i && i < n}) :
    {v : int | Bigint.equal (Bigint.of_int v) (density (View.contents s) i) && (is_near v || v = -1_000_000_000_000_000_000) && is_missing (density (View.contents s) i) = (v = -1_000_000_000_000_000_000)} =
  ghost_ (let b = View.contents s in refusal_def b; is_whole_def b n; density_def b i; spot_def i; near_at b n 0 i; is_missing_def (density b i); far_def (density b i));
  let v = value_at s (32 + 11 * i) in ghost_ (stands_for_def v (density (View.contents s) i)); v

let rec (own_of @ total) (s : accepted) (n : {n : int | is_whole (View.contents s) n}) (i : {i : int | 0 <= i && i <= n}) (f : {f : found | is_found f (own_limits (View.contents s) i)}) :
    {f : found | is_found f (own_limits (View.contents s) n)} =
  if i < n then begin
    ghost_ (let b = View.contents s in is_whole_def b n; own_limits_def b (i + 1); sets_def b i; in_area_def b i; spot_def i; is_found_def f (own_limits b i); wider_def (density b i) (own_limits b i));
    let v = density_of s n i in
    let g = if byte s (32 + 11 * i + 8) = 1 && v <> -1_000_000_000_000_000_000 then (if f.any then { any = true; lo = (if v < f.lo then v else f.lo); hi = (if f.hi < v then v else f.hi) } else { any = true; lo = v; hi = v }) else f in
    ghost_ (is_found_def g (own_limits (View.contents s) (i + 1)));
    own_of s n (i + 1) g end
  else f
[@@decreases let i : int = i in let n : int = n in if i <= n then n - i else 0]

(* What is asked of a file that is not refused. *)
type job = { n : int; limits : found }
let[@def] is_job (b : characters) (j : job) : bool = is_whole b j.n && is_found j.limits (limits_of b)
let (job_of @ total) (s : accepted) (n : {n : int | is_whole (View.contents s) n}) : {j : job | is_job (View.contents s) j} =
  let b = ghost_ (View.contents s) in
  ghost_ (refusal_def b; is_whole_def b n; limits_of_def b; is_own_def b; own_limits_def b 0; far_def (word b 8); far_def (word b 16));
  let f =
    if Bigint.equal (word_of s 0) 0Z then begin let f = { any = false; lo = 0; hi = 0 } in ghost_ (is_found_def f Without); own_of s n 0 f end
    else begin let lo = whole (word_of s 8) in let hi = whole (word_of s 16) in ghost_ (whole_def (word b 8); whole_def (word b 16)); let f = { any = true; lo; hi } in ghost_ (is_found_def f (limits_of b)); f end in
  let j = { n; limits = f } in ghost_ (is_job_def b j); j

(* {1 One pixel after the other} *)

let[@inline] (score_of @ total) (lo : {v : int | is_near v}) (hi : {v : int | is_near v}) (d : {v : int | is_near v}) : {r : int | r = score (Bigint.of_int lo) (Bigint.of_int hi) (Bigint.of_int d) && 1 <= r && r <= 3} =
  ghost_ (score_def (Bigint.of_int lo) (Bigint.of_int hi) (Bigint.of_int d));
  let above = 1_000 * (d - lo) in let range = hi - lo in if above <= 334 * range then 1 else if above <= 667 * range then 2 else 3
let (potential_of @ total) (s : accepted) (j : {j : job | is_job (View.contents s) j}) (i : {i : int | 0 <= i && i < j.n}) : {v : int | v = potential (View.contents s) (limits_of (View.contents s)) i && 0 <= v && v <= 3} =
  let b = ghost_ (View.contents s) in let l = ghost_ (limits_of b) in
  ghost_ (is_job_def b j; is_whole_def b j.n; potential_def b l i; in_area_def b i; lineament_def b i; rock_def b i; spot_def i; is_found_def j.limits l);
  let at = 32 + 11 * i in
  let d = density_of s j.n i in let fracture = byte s (at + 9) in let rock = byte s (at + 10) in
  if byte s (at + 8) <> 1 || d = -1_000_000_000_000_000_000 || fracture = 2 || rock = 0 then 0
  else if fracture = 1 then 1
  else if not j.limits.any then 0
  else begin
    let k = score_of j.limits.lo j.limits.hi d in let p = product k rock in
    if p <= 2 then 1 else if p <= 4 then 2 else 3 end

(* A place is used up by asking for its pixel, and the answer comes with the next place. *)
type spot = { i : int }
type step = Done | One of int @@ aliased * spot
let[@def transparent] is_spot (b : characters) (i : int) : bool = 0 <= i && i <= count b
let (origin @ total) (s : string) (j : {j : job | is_job (View.contents s) j}) : {q : spot | is_spot (View.contents s) q.i && q.i = 0} @ unique =
  ghost_ (is_job_def (View.contents s) j; is_whole_def (View.contents s) j.n); { i = 0 }
let (next @ total) (s : accepted) (j : {j : job | is_job (View.contents s) j}) (q : {q : spot | is_spot (View.contents s) q.i} @ unique) :
    {r : step | let b = View.contents s in match r with
      | Done -> potentials b (limits_of b) q.i === []
      | One (v, later) -> potentials b (limits_of b) q.i === v :: potentials b (limits_of b) later.i && 0 <= v && v <= 255 && is_spot b later.i && q.i < later.i} @ unique =
  let i = q.i in let b = ghost_ (View.contents s) in
  ghost_ (is_job_def b j; is_whole_def b j.n; potentials_def b (limits_of b) i);
  if i < j.n then begin let v = potential_of s j i in One (v, { i = i + 1 }) end else Done
