(* Program B, from the bytes of its file to those of the output and to the characters of the page. *)
open Bytes_spec
open Classes_spec
open Classes
module View = Vox_string_view

type accepted = {b : bytes | refused b === None}
let (accepted @ total) (b : accepted) : {u : unit | 1 <= risks b && risks b <= 1_000_000_000 && uses b = risks b && 1 <= classes b && classes b <= 60 && 0 <= top b && top b <= 1_000_000_000
    && Iarray.length b = 32 + 8 * risks b && risks_right b (risks b) && uses_right b (risks b) && (top b = 0 || largest b (risks b) <= top b) && (top b <> 0 || largest b (risks b) <> 0)} = refused_def b

let rec (each_risk @ total) (b : bytes) (n : {n : int | risks_right b n}) (i : {i : int | 0 <= i && i < n}) : {u : unit | -1 <= risk b i && risk b i <= 1_000_000_000} =
  risks_right_def b n; if i = n - 1 then () else each_risk b (n - 1) i
[@@decreases let n : int = n in if 0 < n then n else 0]
let rec (each_use @ total) (b : bytes) (n : {n : int | uses_right b n}) (i : {i : int | 0 <= i && i < n}) : {u : unit | use b i = 0 || use b i = 1} =
  uses_right_def b n; if i = n - 1 then () else each_use b (n - 1) i
[@@decreases let n : int = n in if 0 < n then n else 0]
let rec (none_larger @ total) (b : bytes) (n : int) (i : {i : int | 0 <= i && i < n && counts b i}) : {u : unit | risk b i <= largest b n} =
  largest_def b n; if i = n - 1 then () else none_larger b (n - 1) i
[@@decreases let n : int = n in if 0 < n then n else 0]
let rec (largest_bound @ total) (b : bytes) (n : {n : int | risks_right b n}) : {u : unit | -1 <= largest b n && largest b n <= 1_000_000_000} =
  largest_def b n; risks_right_def b n; counts_def b (n - 1); if 0 < n then largest_bound b (n - 1) else ()
[@@decreases let n : int = n in if 0 < n then n else 0]
let (upper_range @ total) (b : accepted) : {u : unit | 0 <= upper b && upper b <= 1_000_000_000} = accepted b; largest_bound b (risks b); upper_def b
(* A pixel that counts has its risk on the scale. *)
let (in_scale @ total) (b : accepted) (i : {i : int | 0 <= i && i < risks b && counts b i}) : {u : unit | is_scale { v = upper b; n = classes b } && 0 <= risk b i && risk b i <= upper b} =
  accepted b; upper_range b; none_larger b (risks b) i; counts_def b i; upper_def b; is_scale_def { v = upper b; n = classes b }

(* {1 The answer} *)

let (check @ total) (s : string) (j : {j : job | is_job (View.contents s) j}) : {r : reason option * int | match r with
    | None, m -> refused (View.contents s) === None && m = largest (View.contents s) (risks (View.contents s)) | Some why, _ -> refused (View.contents s) === Some why} =
  ghost_ (refused_def (View.contents s); is_job_def (View.contents s) j);
  let length = View.length s in
  if length < 32 then Some Short, 0
  else if j.count < 1 || 1_000_000_000 < j.count then Some Pixels, 0
  else if j.count_uses <> j.count then Some Lengths, 0
  else if j.n_ < 1 || 60 < j.n_ then Some Classes, 0
  else if j.top_ < 0 || 1_000_000_000 < j.top_ then Some Top, 0
  else if length <> 32 + 8 * j.count then Some Length, 0
  else if not (risks_ok s (ghost_ (risks_right (View.contents s) j.count)) j.count) then Some Risk, 0
  else if not (uses_ok s j.count (ghost_ (uses_right (View.contents s) j.count)) j.count) then Some Use, 0
  else begin
    ghost_ (largest_from (View.contents s) j.count; larger_def (-1) (largest (View.contents s) j.count));
    let m = largest_of s j.count (ghost_ (largest (View.contents s) j.count)) (-1) j.count in
    if j.top_ <> 0 && j.top_ < m then Some Above, 0 else if j.top_ = 0 && m = 0 then Some Zero, 0 else None, m end

(* What the bytes are made from. *)
let[@def] is_ready (b : bytes) (m : made) : bool @ ghost = ghost_ (
  refused b === None && made_right b m && (m.upper_ = 0 || (is_scale { v = m.upper_; n = classes b } && are_limits { v = m.upper_; n = classes b } m.limits)))
let[@def] can_write (b : bytes) (a : answer) : bool @ ghost = ghost_ (match a with Refused _ -> true | Made m -> is_ready b m)

let (answer_of @ total) (s : string) : {a : answer | right (View.contents s) a && can_write (View.contents s) a} =
  let j = job_of s in
  ghost_ (is_job_def (View.contents s) j);
  match check s j with
  | Some why, _ -> ghost_ (right_def (View.contents s) (Refused why); can_write_def (View.contents s) (Refused why)); Refused why
  | None, l ->
    let upper_ = if l = -1 then 0 else if j.top_ = 0 then l else j.top_ in
    ghost_ (upper_def (View.contents s); upper_range (View.contents s); accepted (View.contents s); is_scale_def { v = upper_; n = j.n_ });
    let limits = if upper_ = 0 then [: :] else limits_of { v = upper_; n = j.n_ } in
    let m = { pixels = j.count; upper_; limits } in
    ghost_ (made_right_def (View.contents s) m; is_ready_def (View.contents s) m; right_def (View.contents s) (Made m); can_write_def (View.contents s) (Made m)); Made m

let (page_of @ total) (a : answer) : {t : int list | t === page a} = page a

(* {1 What is written}  One byte after the other. *)

type place = { i : int }
let[@def] is_place (m : made) (q : place) = 0 <= q.i && q.i <= m.pixels
type step = Done | Bytes of int list @@ aliased * place

let (ready_is @ total) (b : bytes) (m : {m : made | is_ready b m}) : {u : unit | refused b === None && m.pixels = risks b && m.upper_ = upper b && 1 <= m.pixels && m.pixels <= 1_000_000_000
    && (m.upper_ = 0 || (is_scale { v = m.upper_; n = classes b } && are_limits { v = m.upper_; n = classes b } m.limits))} = is_ready_def b m; made_right_def b m; accepted b
let (first @ total) (s : string) (m : {m : made | is_ready (View.contents s) m}) : {q : place | is_place m q && q.i = 0} @ unique =
  ghost_ (ready_is (View.contents s) m; is_place_def m { i = 0 }); { i = 0 }

let (result_of @ total) (s : string) (m : {m : made | is_ready (View.contents s) m}) (n : {n : int | n = classes (View.contents s)}) (i : {i : int | 0 <= i && i < m.pixels}) : {v : int | v = result (View.contents s) i} =
  let b = ghost_ (View.contents s) in ghost_ (ready_is b m; result_def b i; accepted b; each_risk b (risks b) i; each_use b (risks b) i; counts_def b i);
  if use_of s m.pixels i = 0 then 0
  else begin
    let x = risk_of s i in
    if x = -1 then -1
    else begin
      ghost_ (in_scale b i; is_scale_def { v = upper b; n = classes b }; last_reached { v = upper b; n = classes b } x);
      find (ghost_ { v = upper (View.contents s); n = classes (View.contents s) }) m.limits x 1 (n + 1) end end

let (next @ total) (s : string) (n : {n : int | n = classes (View.contents s)}) (m : {m : made | is_ready (View.contents s) m}) (q : {q : place | is_place m q} @ unique) :
    {r : step | match r with
      | Done -> q.i = m.pixels
      | Bytes (l, later) -> q.i < m.pixels && l === part (View.contents s) q.i && later.i = q.i + 1 && is_place m later} @ unique =
  let i = q.i in
  ghost_ (ready_is (View.contents s) m; is_place_def m { i }; is_place_def m { i = i + 1 }; part_def (View.contents s) i);
  if i < m.pixels then Bytes (one (result_of s m n i) [], { i = i + 1 }) else Done
let (classes_in @ total) (s : string) : {n : int | n = classes (View.contents s)} = ghost_ (classes_def (View.contents s)); number_of s 2
(* What the runner writes from: nothing after a refusal. *)
type output = Nothing | Ready of made
let (output_of @ total) (s : string) (a : {a : answer | can_write (View.contents s) a}) :
    {o : output | match o, a with Nothing, Refused _ -> true | Ready m, Made k -> m === k && is_ready (View.contents s) m | _ -> false} =
  ghost_ (can_write_def (View.contents s) a); match a with Refused _ -> Nothing | Made m -> Ready m
