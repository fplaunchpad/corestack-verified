(* The code of section 6: it reads the numbers of the file from its bytes and gives one byte for one pixel after the other. *)
open Text_spec
open Bytes_spec
open Bytes_read
open Clart_spec
module View = Vox_string_view

(* {1 Refusals} *)

(* The file is as long as its [n] pixels need. *)
let[@def] is_whole (b : characters) (n : int) : bool = n = count b && 0 <= n && n <= 1_000_000_000 && Iarray.length b = 32 + 34 * n
(* [all] is the answer for all pixels when it is the one for those from [i] on. *)
let rec (marks_of @ total) (s : string) (n : {n : int | is_whole (View.contents s) n}) (all : bool @ ghost) (i : {i : int | 0 <= i && i <= n && all = all_marks (View.contents s) i}) : {r : bool | r = all} =
  ghost_ (let b = View.contents s in is_whole_def b n; all_marks_def b i; marks_right_def b i; potential_def b i; spot_def i);
  if i < n then begin let at = 32 + 34 * i in if byte s at <= 1 && byte s (at + 1) <= 3 then marks_of s n (ghost_ all) (i + 1) else false end else true
[@@decreases let i : int = i in let n : int = n in if i <= n then n - i else 0]
let rec (slopes_of @ total) (s : string) (n : {n : int | is_whole (View.contents s) n}) (all : bool @ ghost) (i : {i : int | 0 <= i && i <= n && all = all_slopes (View.contents s) i}) : {r : bool | r = all} =
  ghost_ (let b = View.contents s in is_whole_def b n; all_slopes_def b i; is_steep_def b i; upper_part_def b i; lower_part_def b i; spot_def i);
  if i < n then begin
    let at = 32 + 34 * i in let d = wide_of s (at + 18) in
    if not (Bigint.( < ) 0Z d) || is_slope (wide_of s (at + 2)) d then slopes_of s n (ghost_ all) (i + 1) else false end
  else true
[@@decreases let i : int = i in let n : int = n in if i <= n then n - i else 0]

(* The reason, or the number of pixels when there is none. *)
type judged = Bad of int | Good of int
let (judge @ total) (s : string) : {r : judged | match r with Bad why -> why <> 0 && refusal (View.contents s) = why | Good n -> refusal (View.contents s) = 0 && is_whole (View.contents s) n} =
  let b = ghost_ (View.contents s) in
  ghost_ (refusal_def b; is_own_def b; count_def b; whole_def (word b 24); spot_def (count b));
  if View.length s < 32 then Bad 1
  else begin
    let kind = word_of s 8 in let n = word_of s 24 in
    if not (is_mark (word_of s 0)) || not (is_mark kind) || Bigint.( < ) n 0Z then Bad 1
    else if Bigint.( < ) 1_000_000_000Z n then Bad 61
    else begin
      let n = whole n in
      if View.length s <> 32 + 34 * n then Bad 2
      else begin
        ghost_ (is_whole_def b n);
        if not (marks_of s n (ghost_ (all_marks b 0)) 0) then Bad 2
        else begin
          let top = word_of s 16 in
          if not (Bigint.equal kind 0Z) && (Bigint.( < ) top 0Z || Bigint.( < ) 1_000_000Z top) then Bad 62
          else if not (slopes_of s n (ghost_ (all_slopes b 0)) 0) then Bad 63 else Good n end end end end

(* {1 The steepest slope} *)

let rec (steepest_of @ total) (s : string) (n : {n : int | is_whole (View.contents s) n}) (i : {i : int | 0 <= i && i <= n}) (m : {m : height | m === steepest (View.contents s) i}) : {m : height | m === steepest (View.contents s) n} =
  if i < n then begin
    ghost_ (let b = View.contents s in is_whole_def b n; steepest_def b (i + 1); in_area_def b i; is_steep_def b i; upper_part_def b i; lower_part_def b i; spot_def i);
    let at = 32 + 34 * i in
    let next =
      if byte s at = 1 then begin
        let d = wide_of s (at + 18) in
        if Bigint.( < ) 0Z d then begin let n = wide_of s (at + 2) in if Bigint.( < ) (Bigint.mul m.n d) (Bigint.mul n m.d) then { n; d } else m end else m end
      else m in
    steepest_of s n (i + 1) next end
  else m
[@@decreases let i : int = i in let n : int = n in if i <= n then n - i else 0]

(* What is asked of a file that is not refused. *)
type job = { count_ : int; fill : bool; top : height }
let[@def] is_job (b : characters) (j : job) : bool @ ghost = ghost_ (is_whole b j.count_ && j.fill = Bigint.equal (word b 0) 1Z && j.top === top_of b)
let (job_of @ total) (s : string) (n : {n : int | is_whole (View.contents s) n}) : {j : job | is_job (View.contents s) j} =
  let b = ghost_ (View.contents s) in
  ghost_ (is_whole_def b n; top_of_def b; is_own_def b; steepest_def b 0);
  let top = if Bigint.equal (word_of s 8) 0Z then steepest_of s n 0 { n = 0Z; d = 1Z } else begin let v = word_of s 16 in { n = Bigint.mul v v; d = 100_000_000Z } end in
  let j = { count_ = n; fill = Bigint.equal (word_of s 0) 1Z; top } in ghost_ (is_job_def b j); j

(* {1 One pixel after the other} *)

let (class_of_pixel @ total) (s : string) (j : {j : job | is_job (View.contents s) j}) (i : {i : int | 0 <= i && i < j.count_}) : {v : int | v = class_at (View.contents s) (top_of (View.contents s)) i && 0 <= v && v <= 255} =
  let b = ghost_ (View.contents s) in
  ghost_ (is_job_def b j; is_whole_def b j.count_; class_at_def b (top_of b) i; in_area_def b i; potential_def b i; is_steep_def b i; upper_part_def b i; lower_part_def b i; spot_def i);
  let at = 32 + 34 * i in let p = byte s (at + 1) in
  if byte s at <> 1 || p = 0 then 255
  else begin
    let d = wide_of s (at + 18) in
    if not (Bigint.( < ) 0Z d) then 255
    else begin let here = { n = wide_of s (at + 2); d } in ghost_ (class_of_def j.fill p here j.top); class_of j.fill p here j.top end end

(* A place is used up by asking for its pixel, and the answer comes with the next place. *)
type spot = { i : int }
type step = Done | One of int @@ aliased * spot
let[@def transparent] is_spot (b : characters) (i : int) : bool = 0 <= i && i <= count b
let (origin @ total) (s : string) (j : {j : job | is_job (View.contents s) j}) : {q : spot | is_spot (View.contents s) q.i && q.i = 0} @ unique =
  ghost_ (is_job_def (View.contents s) j; is_whole_def (View.contents s) j.count_); { i = 0 }
let (next @ total) (s : string) (j : {j : job | is_job (View.contents s) j}) (q : {q : spot | is_spot (View.contents s) q.i} @ unique) :
    {r : step | let b = View.contents s in match r with
      | Done -> classes b (top_of b) q.i === []
      | One (v, later) -> classes b (top_of b) q.i === v :: classes b (top_of b) later.i && 0 <= v && v <= 255 && is_spot b later.i && q.i < later.i} @ unique =
  let i = q.i in let b = ghost_ (View.contents s) in
  ghost_ (is_job_def b j; is_whole_def b j.count_; classes_def b (top_of b) i);
  if i < j.count_ then begin let v = class_of_pixel s j i in One (v, { i = i + 1 }) end else Done
