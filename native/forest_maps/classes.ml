(* The code of program B, and why it gives what the definition says. *)
open Bytes_spec
open Bytes_read
open Classes_spec
module View = Vox_string_view

(* {1 Reading} *)

type job = { count : int; count_uses : int; n_ : int; top_ : int }
let[@def] is_job (b : bytes) (j : job) = j.count = risks b && j.count_uses = uses b && j.n_ = classes b && j.top_ = top b
let (number_of @ total) (s : string) (k : int) : {v : int | v = number (View.contents s) k} = ghost_ (number_def (View.contents s) k); large_of s (8 * k)
let (job_of @ total) (s : string) : {j : job | is_job (View.contents s) j} =
  let j = { count = number_of s 0; count_uses = number_of s 1; n_ = number_of s 2; top_ = number_of s 3 } in
  ghost_ (let b = View.contents s in risks_def b; uses_def b; classes_def b; top_def b; is_job_def b j); j
let[@inline] (risk_of @ total) (s : string) (i : int) : {v : int | v = risk (View.contents s) i} = ghost_ (risk_def (View.contents s) i); small_of s (32 + 4 * i)
let[@inline] (use_of @ total) (s : string) (n : {n : int | n = risks (View.contents s)}) (i : int) : {v : int | v = use (View.contents s) i} =
  ghost_ (use_def (View.contents s) i); small_of s (32 + 4 * n + 4 * i)

(* From the last to the first: [all] is the answer for all when it is the one for the first [n]. *)
let rec (risks_ok @ total) (s : string) (all : bool @ ghost) (n : {n : int | all = risks_right (View.contents s) n}) : {t : bool | t = all} =
  ghost_ (risks_right_def (View.contents s) n);
  if 0 < n then (let v = risk_of s (n - 1) in if -1 <= v && v <= 1_000_000_000 then risks_ok s (ghost_ all) (n - 1) else false) else true
[@@decreases let n : int = n in if 0 < n then n else 0]
let rec (uses_ok @ total) (s : string) (w : {w : int | w = risks (View.contents s)}) (all : bool @ ghost) (n : {n : int | all = uses_right (View.contents s) n}) : {t : bool | t = all} =
  ghost_ (uses_right_def (View.contents s) n);
  if 0 < n then (let v = use_of s w (n - 1) in if v = 0 || v = 1 then uses_ok s w (ghost_ all) (n - 1) else false) else true
[@@decreases let n : int = n in if 0 < n then n else 0]
(* [so_far] is the largest one after the first [n]. *)
let[@def] larger (a : int) (b : int) = if a < b then b else a
let rec (largest_of @ total) (s : string) (w : {w : int | w = risks (View.contents s)}) (all : int @ ghost) (so_far : {m : int | -1 <= m}) (n : {n : int | all = larger so_far (largest (View.contents s) n)}) : {m : int | m = all} =
  ghost_ (let b = View.contents s in largest_def b n; counts_def b (n - 1); larger_def so_far (largest b n));
  if 0 < n then begin
    let v = if use_of s w (n - 1) = 1 then risk_of s (n - 1) else -1 in let m = if so_far < v then v else so_far in
    ghost_ (larger_def m (largest (View.contents s) (n - 1))); largest_of s w (ghost_ all) m (n - 1) end
  else so_far
[@@decreases let n : int = n in if 0 < n then n else 0]
let rec (largest_from @ total) (b : bytes) (n : int) : {u : unit | -1 <= largest b n} = largest_def b n; counts_def b (n - 1); if 0 < n then largest_from b (n - 1) else ()
[@@decreases let n : int = n in if 0 < n then n else 0]

(* {1 The powers} *)

let rec (raise @ total) (x : Bigint.t) (k : int) : {p : Bigint.t | p = power x k} = ghost_ (power_def x k); if 0 < k then Bigint.mul x (raise x (k - 1)) else 1Z
[@@decreases let k : int = k in if 0 < k then k else 0]

module Powers = struct
  open Bigint
  let rec (grows @ total) (x : {x : t | 0Z <= x}) (y : {y : t | x <= y}) (k : int) : {u : unit | 0Z <= power x k && power x k <= power y k} =
    power_def x k; power_def y k;
    if Stdlib.( < ) 0 k then begin
      let k1 = Stdlib.( - ) k 1 in grows x y k1; let p = ghost_ (power x k1) in let q = ghost_ (power y k1) in
      let _ : {u : unit | x * p <= x * q} = () in let _ : {u : unit | x * q <= y * q} = () in () end else ()
  [@@decreases let k : int = k in if Stdlib.( < ) 0 k then k else 0]
  let (one_more @ total) (j : {j : int | Stdlib.( && ) (Stdlib.( <= ) 0 j) (Stdlib.( <= ) j 60)}) (q : {q : t | 0Z <= q}) : {u : unit | power 2Z (Stdlib.( + ) j 1) * q = 2Z * (power 2Z j * q) && 0Z <= power 2Z j * q} =
    power_def 2Z (Stdlib.( + ) j 1); grows 0Z 2Z j; let p = ghost_ (power 2Z j) in
    let _ : {u : unit | (2Z * p) * q = 2Z * (p * q)} = () in ()
  let rec (positive @ total) (x : {x : t | 1Z <= x}) (k : int) : {u : unit | 1Z <= power x k} =
    power_def x k; if Stdlib.( < ) 0 k then begin positive x (Stdlib.( - ) k 1); let p = ghost_ (power x (Stdlib.( - ) k 1)) in let _ : {u : unit | 0Z <= (x - 1Z) * p} = () in () end else ()
  [@@decreases let k : int = k in if Stdlib.( < ) 0 k then k else 0]
  (* (2 v)^k is 2^k v^k. *)
  let rec (split @ total) (v : {v : t | 0Z <= v}) (k : int) : {u : unit | power (2Z * v) k = power 2Z k * power v k} =
    power_def (2Z * v) k; power_def 2Z k; power_def v k;
    if Stdlib.( < ) 0 k then begin
      let k1 = Stdlib.( - ) k 1 in split v k1; let p = ghost_ (power 2Z k1) in let q = ghost_ (power v k1) in
      let _ : {u : unit | (2Z * v) * (p * q) = (2Z * p) * (v * q)} = () in () end else ()
  [@@decreases let k : int = k in if Stdlib.( < ) 0 k then k else 0]
end

let[@def] is_scale (s : scale) = 1 <= s.v && s.v <= 1_000_000_000 && 1 <= s.n && s.n <= 60
type right_scale = {s : scale | is_scale s}

(* A larger number of the rule is reached too, and a larger risk reaches at least as much. *)
let rec (reached_later @ total) (s : right_scale) (x : {x : int | 0 <= x && x <= s.v}) (j : {j : int | 0 <= j && reaches s x j}) (k : {k : int | j <= k && k <= 60}) : {u : unit | reaches s x k} =
  if j = k then () else begin
    is_scale_def s; reached_later s x j (k - 1); reaches_def s x (k - 1); reaches_def s x k; let v = Bigint.of_int s.v in Powers.grows 0Z v s.n; Powers.one_more (k - 1) (power v s.n) end
[@@decreases let k : int = k in let j : int = j in if j < k then k - j else 0]
let (reached_above @ total) (s : right_scale) (x : {x : int | 0 <= x && x <= s.v}) (y : {y : int | x <= y && y <= s.v}) (j : {j : int | reaches s x j}) : {u : unit | reaches s y j} =
  is_scale_def s; reaches_def s x j; reaches_def s y j; Powers.grows (Bigint.of_int (2 * s.v - y)) (Bigint.of_int (2 * s.v - x)) s.n
(* n is always reached, and risk V reaches 1. *)
let (last_reached @ total) (s : right_scale) (x : {x : int | 0 <= x && x <= s.v}) : {u : unit | reaches s x s.n && reaches s s.v 1} =
  is_scale_def s; let v = Bigint.of_int s.v in reaches_def s 0 s.n; Powers.split v s.n; reached_above s 0 x s.n;
  reaches_def s s.v 1; power_def 2Z 1; power_def 2Z 0; Powers.grows 0Z v s.n

(* What [first_reached] gives. *)
let rec (first_told @ total) (s : right_scale) (x : {x : int | 0 <= x && x <= s.v}) (j : {j : int | 1 <= j && j <= s.n}) (k : int) :
    {u : unit | let r = first_reached s x j in j <= r && r <= s.n && reaches s x r && not (j <= k && k < r && reaches s x k)} =
  first_reached_def s x j; last_reached s x; if j < s.n && not (reaches s x j) then first_told s x (j + 1) k else ()
[@@decreases let j : int = j in let n : int = s.n in if j < n then n - j else 0]
let (first_is @ total) (s : right_scale) (x : {x : int | 0 <= x && x <= s.v}) (j : {j : int | 1 <= j && j <= s.n && reaches s x j && (j = 1 || not (reaches s x (j - 1)))}) : {u : unit | first_reached s x 1 = j} =
  is_scale_def s; let r = first_reached s x 1 in first_told s x 1 j; if r < j then reached_later s x r (j - 1) else ()
let (class_is @ total) (s : right_scale) (x : {x : int | 0 <= x && x <= s.v}) (c : {c : int | 1 <= c && c <= s.n && reaches s x (s.n + 1 - c) && (c = s.n || not (reaches s x (s.n - c)))}) : {u : unit | class_of s x = c} =
  is_scale_def s; class_of_def s x; first_is s x (s.n + 1 - c); if x = s.v then begin last_reached s x; if c < s.n then reached_later s x 1 (s.n - c) else () end else ()

(* {1 The limits}  Place c has the smallest risk that reaches n + 1 - c. A class is then found by comparing whole numbers. *)

let[@def] is_limit : scale @ immutable total -> (int -> int -> bool) @ total stateless = fun s c l ->
  c < 1 || s.n < c || (0 <= l && l <= s.v && reaches s l (s.n + 1 - c) && (l = 0 || not (reaches s (l - 1) (s.n + 1 - c))))
let rec (limit_between @ total) (s : right_scale) (j : int) (t : {t : Bigint.t | t = Bigint.mul (power 2Z j) (power (Bigint.of_int s.v) s.n)})
    (no : {l : int | -1 <= l && (l = -1 || not (reaches s l j))}) (yes : {h : int | no < h && h <= s.v && reaches s h j}) :
    {l : int | 0 <= l && l <= s.v && reaches s l j && (l = 0 || not (reaches s (l - 1) j))} =
  ghost_ (is_scale_def s);
  if yes - no <= 1 then yes
  else begin
    let m = no + Int.Refined.div (yes - no) 2 in ghost_ (reaches_def s m j);
    if Bigint.( <= ) (raise (Bigint.of_int (2 * s.v - m)) s.n) t then limit_between s j t no m else limit_between s j t m yes end
[@@decreases let a : int = no in let b : int = yes in if a < b then b - a else 0]
let (limit_of @ total) (s : right_scale) (c : int) : {l : int | is_limit s c l} =
  if c < 1 || s.n < c then begin ghost_ (is_limit_def s c 0); 0 end
  else begin
    let j = s.n + 1 - c in ghost_ (is_scale_def s; last_reached s s.v; reached_later s s.v 1 j);
    let l = limit_between s j (Bigint.mul (raise 2Z j) (raise (Bigint.of_int s.v) s.n)) (-1) s.v in ghost_ (is_limit_def s c l); l end

let sixty_one : {a : int iarray | Iarray.length a = 61} =
  [: 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0 :]
let[@def] are_limits (s : scale) (t : int iarray) : bool @ ghost = ghost_ (Iarray.length t = 61 && Fill.every (is_limit s) t 0 61)
let (limits_of @ total) (s : right_scale) : {t : int iarray | are_limits s t} =
  let t = Fill.tabulate (is_limit s) 61 (fun c -> limit_of s c) sixty_one in ghost_ (are_limits_def s t); t

(* The last limit that is not above [x] is that of its class. *)
let rec (find @ total) (s : right_scale @ ghost) (t : {t : int iarray | are_limits s t}) (x : {x : int | 0 <= x && x <= s.v})
    (lo : {c : int | 1 <= c && c <= s.n && reaches s x (s.n + 1 - c)}) (hi : {c : int | lo < c && c <= s.n + 1 && (c = s.n + 1 || not (reaches s x (s.n + 1 - c)))}) : {c : int | c = class_of s x} =
  ghost_ (is_scale_def s);
  if hi - lo <= 1 then begin ghost_ (class_is s x lo); lo end
  else begin
    let m = lo + Int.Refined.div (hi - lo) 2 in ghost_ (are_limits_def s t);
    let l = Iarray.Refined.get t m in
    ghost_ (Fill.every_at (is_limit s) t m 0 61; is_limit_def s m l; let j = s.n + 1 - m in if l <= x then reached_above s l x j else if reaches s x j then reached_above s x (l - 1) j else ());
    if l <= x then find (ghost_ s) t x m hi else find (ghost_ s) t x lo m end
[@@decreases let a : int = lo in let b : int = hi in if a < b then b - a else 0]
