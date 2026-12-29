(* A profile over rings: the answer of rings_spec.ml is right by plain_rings.ml, and no other is. *)
open Bigint
open Frac_spec
open Asked_spec
open Rings_spec
open Plain
open Plain_curve
open Plain_series
open Plain_rings
open Near_laws

(* {1 The slopes}  [m] are those of piece [j] and of all pieces behind it. *)

let[@def] rec stand (p : t list) (n : t) (j : t) (m : t list) : bool @ ghost = ghost_ (match m with [] -> pieces n <= j | v :: r -> j < pieces n && v = slope_at p n j && stand p n (j + 1Z) r)
let (pieces_are @ total) (n : t) (j : t) : {u : unit | (j < pieces n) === (3Z * j + 2Z <= n)} = pieces_def n
let rec (slopes_are @ total) (p : t list) (n : t) (j : {j : t | 0Z <= j && 3Z * j < n}) : {u : unit | stand p n j (slopes (smoothed p (3Z * j) (n - 3Z * j)))} =
  let i = 3Z * j in let k = n - i in let s = smoothed p i k in let m = slopes s in let i1 = i + 1Z in let i2 = i1 + 1Z in let i3 = i2 + 1Z in
  smoothed_def p i k; smoothed_def p i1 (k - 1Z); smoothed_def p i2 (k - 1Z - 1Z); smoothed_def p i3 (k - 1Z - 1Z - 1Z); slopes_def s; pieces_are n j; pieces_are n (j + 1Z); stand_def p n j m; slope_at_def p n j;
  Best_laws.value_at p (i + 0Z); Best_laws.value_at p i1; Best_laws.value_at p i2; Best_laws.value_at p i3; stand_def p n (j + 1Z) [];
  if k <= 3Z then () else slopes_are p n (j + 1Z)
[@@decreases n - 3Z * j]
let rec (stands_behind @ total) (p : t list) (n : t) (j : t) (m : {m : t list | stand p n j m}) (k : {k : t | 0Z <= k}) : {u : unit | stand p n (j + k) (behind_ m k)} =
  behind__def m k; stand_def p n j m; if k = 0Z then () else match m with [] -> stand_def p n (j + k) [] | _ :: r -> stands_behind p n (j + 1Z) r (k - 1Z)

(* {1 Which one is taken} *)

let (goes_def_2 @ total) (s : t) (k : t) (j : t) (u_ : t) (l : t) (m : t) : {u : unit | goes_before s k j u_ l m === (u_ < s || (s = u_ && (k < l || (k = l && m < j))))} = goes_before_def s k j u_ l m
let rec (beats @ total) (p : t list) (n : t) (bar : t) (k : t) (j : t) (l : t) (h : {h : t | h <= pieces n - 2Z && bar <= score_at p n l h && goes_before (score_at p n l h) l h (score_at p n k j) k j}) (m : {m : t | m <= h}) : {u : unit | beaten_from p n bar k j l m} =
  beaten_from_def p n bar k j l m; if m = h then () else beats p n bar k j l h (m + 1Z)
[@@decreases h - m]
let rec (reached_by @ total) (p : t list) (n : t) (bar : t) (l : t) (h : {h : t | h <= pieces n - 2Z && bar <= score_at p n l h}) (m : {m : t | m <= h}) : {u : unit | reached p n bar l m} = reached_def p n bar l m; if m = h then () else reached_by p n bar l h (m + 1Z)
[@@decreases h - m]
let rec (none_beats @ total) (p : t list) (n : t) (bar : t) (k : t) (j : t) (l : t) (m : {m : t | not (reached p n bar l m)}) : {u : unit | not (beaten_from p n bar k j l m)} =
  beaten_from_def p n bar k j l m; reached_def p n bar l m; if m <= pieces n - 2Z then none_beats p n bar k j l (m + 1Z) else ()
[@@decreases if m <= pieces n then pieces n - m + 1Z else 0Z]
(* What does not go before one does not go before a better one. *)
let rec (better @ total) (p : t list) (n : t) (bar : t) (k : t) (j : t) (k' : t) (j' : {j' : t | goes_before (score_at p n k j) k j (score_at p n k' j') k' j' || (k = k' && j = j')}) (l : t) (m : {m : t | not (beaten_from p n bar k' j' l m)}) :
    {u : unit | not (beaten_from p n bar k j l m)} =
  beaten_from_def p n bar k j l m; beaten_from_def p n bar k' j' l m; let s = score_at p n k j in let s' = score_at p n k' j' in let u_ = score_at p n l m in goes_def_2 s k j s' k' j'; goes_def_2 u_ l m s k j; goes_def_2 u_ l m s' k' j';
  if m <= pieces n - 2Z then better p n bar k j k' j' l (m + 1Z) else ()
[@@decreases if m <= pieces n then pieces n - m + 1Z else 0Z]
let[@def] is_found (p : t list) (n : t) (bar : t) (r : taken option) : bool =
  match r with None -> true | Some x -> x.from_piece <= x.to_piece && x.to_piece <= pieces n - 2Z && x.score = score_at p n x.from_piece x.to_piece && bar <= x.score
(* Nothing from start [l] and piece [m] on goes before it. *)
let[@def] wins (p : t list) (n : t) (bar : t) (r : taken option) (l : t) (m : t) : bool = match r with None -> not (reached p n bar l m) | Some x -> not (beaten_from p n bar x.from_piece x.to_piece l m)
let rec (farthest_told @ total) (p : t list) (n : t) (bar : t) (k : t) (j : {j : t | k <= j}) (score : {s : t | s = score_at p n k (j - 1Z)}) (m : {m : t list | stand p n j m}) :
    {u : unit | let r = farthest bar k j score m in is_found p n bar r && wins p n bar r k j && (match r with Some x -> x.from_piece = k && j <= x.to_piece | None -> true)} =
  farthest_def bar k j score m; let r = farthest bar k j score m in stand_def p n j m; is_found_def p n bar r; wins_def p n bar r k j; reached_def p n bar k j; score_at_def p n k j;
  (match r with Some x -> beaten_from_def p n bar k x.to_piece k j; goes_def_2 (score_at p n k j) k j x.score k x.to_piece | None -> ());
  match m with
  | [] -> ()
  | v :: rest ->
    (match rest with
      | [] -> stand_def p n (j + 1Z) []
      | _ :: _ ->
        let s = score - v in stand_def p n (j + 1Z) rest; farthest_told p n bar k (j + 1Z) s rest; let later = farthest bar k (j + 1Z) s rest in is_found_def p n bar later; wins_def p n bar later k (j + 1Z);
        (match later with None -> none_beats p n bar k j k (j + 1Z) | Some x -> goes_def_2 s k j x.score k x.to_piece; if x.score < s then better p n bar k j k x.to_piece k (j + 1Z) else ()))
let (start_told @ total) (p : t list) (n : t) (bar : t) (m : {m : t list | stand p n 0Z m}) (k : {k : t | 0Z <= k}) :
    {u : unit | let r = from_start bar m k in is_found p n bar r && wins p n bar r k k && (match r with Some x -> x.from_piece = k | None -> true)} =
  from_start_def bar m k; stands_behind p n 0Z m k; score_at_def p n k (k - 1Z); farthest_told p n bar k k 0Z (behind_ m k)
(* The higher of two wins where one of them does. *)
let (higher_told @ total) (p : t list) (n : t) (bar : t) (x : {x : taken option | is_found p n bar x}) (y : {y : taken option | is_found p n bar y && (match x, y with Some v, Some w -> v.from_piece < w.from_piece | _ -> true)}) (l : t) :
    {u : unit | let r = higher x y in is_found p n bar r && (not (wins p n bar x l l || wins p n bar y l l) || wins p n bar r l l)} =
  higher_def x y; let r = higher x y in is_found_def p n bar x; is_found_def p n bar y; wins_def p n bar x l l; wins_def p n bar y l l; wins_def p n bar r l l;
  match x, y with
  | None, None -> ()
  | None, Some w -> if wins p n bar x l l then none_beats p n bar w.from_piece w.to_piece l l else ()
  | Some v, None -> if wins p n bar y l l then none_beats p n bar v.from_piece v.to_piece l l else ()
  | Some v, Some w ->
    goes_def_2 v.score v.from_piece v.to_piece w.score w.from_piece w.to_piece; goes_def_2 w.score w.from_piece w.to_piece v.score v.from_piece v.to_piece;
    if v.score < w.score then (if wins p n bar x l l then better p n bar w.from_piece w.to_piece v.from_piece v.to_piece l l else ()) else if wins p n bar y l l then better p n bar v.from_piece v.to_piece w.from_piece w.to_piece l l else ()
let (found_told @ total) (p : t list) (n : t) (bar : t) (start : start) (m : {m : t list | stand p n 0Z m}) :
    {u : unit | match found start bar m with None -> not (any_reached p n bar start) | Some x -> any_reached p n bar start && x.score = score_at p n x.from_piece x.to_piece && is_taken p n bar start x.from_piece x.to_piece} =
  let r = found start bar m in found_def start bar m; any_reached_def p n bar start; is_start_def start 0Z; is_start_def start 1Z; is_start_def start 2Z; is_found_def p n bar r; wins_def p n bar r 0Z 0Z; wins_def p n bar r 1Z 1Z; wins_def p n bar r 2Z 2Z;
  start_told p n bar m 0Z; start_told p n bar m 1Z; start_told p n bar m 2Z;
  (match start with
    | Best ->
      let a = from_start bar m 0Z in let b = from_start bar m 1Z in let c = from_start bar m 2Z in let d = higher b c in higher_def b c; higher_told p n bar b c 0Z; higher_told p n bar b c 1Z; higher_told p n bar b c 2Z;
      higher_def a d; higher_told p n bar a d 0Z; higher_told p n bar a d 1Z; higher_told p n bar a d 2Z
    | First | Third -> ());
  match r with
  | None -> ()
  | Some x -> let k = x.from_piece in is_taken_def p n bar start k x.to_piece; beaten_def p n bar start k x.to_piece; is_start_def start k; reached_by p n bar k x.to_piece k

(* {1 The flag} *)

let rec (falls_are @ total) (p : t list) (n : t) (bar : t) (k : t) (i : {i : t | 0Z <= i}) (score : {s : t | s = score_at p n k (k + i - 1Z)}) (m : {m : t list | stand p n (k + i) m}) :
    {u : unit | falls bar i score m === ((i <= 2Z && falls_by p n bar k (k + 2Z)) || (i <= 3Z && falls_by p n bar k (k + 3Z)) || (i <= 4Z && falls_by p n bar k (k + 4Z)) || (i <= 5Z && falls_by p n bar k (k + 5Z)))} =
  falls_def bar i score m; stand_def p n (k + i) m; score_at_def p n k (k + i); falls_by_def p n bar k (k + 2Z); falls_by_def p n bar k (k + 3Z); falls_by_def p n bar k (k + 4Z); falls_by_def p n bar k (k + 5Z);
  match m with [] -> () | v :: r -> falls_are p n bar k (i + 1Z) (score - v) r
let (flag_told @ total) (p : t list) (n : t) (bar : t) (m : {m : t list | stand p n 0Z m}) : {u : unit | impact bar m === (has_impact p n bar 0Z || has_impact p n bar 1Z || has_impact p n bar 2Z)} =
  impact_def bar m; stands_behind p n 0Z m 1Z; stands_behind p n 0Z m 2Z; score_at_def p n 0Z (-1Z); score_at_def p n 1Z 0Z; score_at_def p n 2Z 1Z;
  falls_are p n bar 0Z 0Z 0Z m; falls_are p n bar 1Z 0Z 0Z (behind_ m 1Z); falls_are p n bar 2Z 0Z 0Z (behind_ m 2Z); has_impact_def p n bar 0Z; has_impact_def p n bar 1Z; has_impact_def p n bar 2Z

(* {1 The answer is right} *)

let rec (rings_are @ total) (l : t option list) : {u : unit | all_there l === not (one_missing l) && ring_values l === numbers l && Curve_spec.long (numbers l) = many_rings l && ring_count l = many_rings l} =
  all_there_def l; one_missing_def l; ring_values_def l; numbers_def l; Curve_spec.long_def (numbers l); many_rings_def l; ring_count_def l; match l with [] -> () | v :: r -> gone_is v; rings_are r
let rec (says_so @ total) (q : rings) (p : t list) (n : t) (low : t) (k : t) (h : t) (distance : t option) (score : {s : t option | h <= pieces n - 2Z && says_taken q p n low k h distance s}) (j : {j : t | j <= h}) : {u : unit | says_some q p n low k j distance score} =
  says_some_def q p n low k j distance score; if j = h then () else says_so q p n low k h distance score (j + 1Z)
[@@decreases h - j]
let[@def] is_sound (q : rings) : bool = 4Z <= many_rings q.profile && 0Z <= q.degree && 0Z < q.rings_scale.b
let[@def] fitted (q : rings) : Curve_spec.stage = let n = many_rings q.profile in Curve_spec.stage (numbers q.profile) n (if n <= q.degree then n - 1Z else q.degree)
let (rings_told @ total) (q : {q : rings | is_sound q}) : {u : unit | says_rings q (Some 0Z :: rings_figures q)} =
  let a = rings_figures q in is_sound_def q; rings_figures_def q; says_rings_def q (Some 0Z :: a); rings_are q.profile;
  if one_missing q.profile then begin gone_is None; is_that (Some 1Z) 1Z end
  else begin
    let l = numbers q.profile in let n = many_rings q.profile in let g = if n <= q.degree then n - 1Z else q.degree in smaller_def q.degree (n - 1Z); let c = Curve_spec.stage l n g in let p = c.Curve_spec.best in let u_ = c.Curve_spec.under in
    Best_laws.stage_is_best l g; is_best_def l g p u_; let low = 10Z * u_ in let bar = q.threshold * low in slopes_are p n 0Z; let m = slopes (smoothed p 0Z n) in flag_told p n bar m; found_told p n bar q.start m;
    match a with
    | [ distance; reason; f; score ] ->
      is_that f (if has_impact p n bar 0Z || has_impact p n bar 1Z || has_impact p n bar 2Z then 1Z else 0Z); is_that reason 0Z; is_that reason 2Z; gone_is distance; gone_is score;
      (match found q.start bar m with
        | None -> ()
        | Some x ->
          let k = x.from_piece in let j = x.to_piece in is_taken_def p n bar q.start k j; is_start_def q.start k; let v = { top = x.score; low } in near_told v v q.rings_scale; is_that distance (q.inner + 3Z * q.width * (j + 1Z));
          says_taken_def q p n low k j distance score; says_so q p n low k j distance score k)
    | _ -> () end

(* {1 No other answer} *)

let (one_taken @ total) (p : t list) (n : t) (bar : t) (start : start) (k : t) (j : {j : t | is_taken p n bar start k j}) (k' : t) (j' : {j' : t | is_taken p n bar start k' j'}) : {u : unit | k = k' && j = j'} =
  is_taken_def p n bar start k j; is_taken_def p n bar start k' j'; beaten_def p n bar start k j; beaten_def p n bar start k' j'; is_start_def start k; is_start_def start k'; let s = score_at p n k j in let s' = score_at p n k' j' in
  goes_def_2 s k j s' k' j'; goes_def_2 s' k' j' s k j; if goes_before s k j s' k' j' then beats p n bar k' j' k j k else if goes_before s' k' j' s k j then beats p n bar k j k' j' k' else ()
let rec (which @ total) (q : rings) (p : t list) (n : t) (low : t) (k : t) (j : t) (distance : t option) (score : {s : t option | says_some q p n low k j distance s}) : {h : t | says_taken q p n low k h distance score} @ ghost =
  ghost_ (says_some_def q p n low k j distance score; if says_taken q p n low k j distance score then j else which q p n low k (j + 1Z) distance score)
[@@decreases if j <= pieces n then pieces n - j + 1Z else 0Z]
type pieces_ = { k_ : t; j_ : t }
let (which_start @ total) (q : rings) (p : t list) (n : t) (low : t) (distance : t option) (score : {s : t option | says_some q p n low 0Z 0Z distance s || says_some q p n low 1Z 1Z distance s || says_some q p n low 2Z 2Z distance s}) :
    {r : pieces_ | says_taken q p n low r.k_ r.j_ distance score} @ ghost =
  ghost_ (if says_some q p n low 0Z 0Z distance score then { k_ = 0Z; j_ = which q p n low 0Z 0Z distance score } else if says_some q p n low 1Z 1Z distance score then { k_ = 1Z; j_ = which q p n low 1Z 1Z distance score }
    else { k_ = 2Z; j_ = which q p n low 2Z 2Z distance score })
let (rings_one @ total) (q : {q : rings | is_sound q}) (a : {a : t option list | gives a 0Z 0Z && says_rings q a}) (b : {b : t option list | gives b 0Z 0Z && says_rings q b}) : {u : unit | a === b} =
  ghost_ (is_sound_def q; rings_are q.profile; says_rings_def q a; says_rings_def q b; gives_def a 0Z 0Z; gives_def b 0Z 0Z; out_def a 0Z; out_def b 0Z;
  match a, b with
  | [ _; d; r; f; s ], [ _; d'; r'; f'; s' ] ->
    gone_is d; gone_is d'; gone_is f; gone_is f'; gone_is s; gone_is s'; is_that r 0Z; is_that r' 0Z; is_that r 1Z; is_that r' 1Z; is_that r 2Z; is_that r' 2Z;
    if one_missing q.profile then ()
    else begin
      let l = numbers q.profile in let n = many_rings q.profile in let g = if n <= q.degree then n - 1Z else q.degree in let c = Curve_spec.stage l n g in let p = c.Curve_spec.best in is_best_def l g p c.Curve_spec.under;
      let low = 10Z * c.Curve_spec.under in let bar = q.threshold * low in let yes = if has_impact p n bar 0Z || has_impact p n bar 1Z || has_impact p n bar 2Z then 1Z else 0Z in is_that f yes; is_that f' yes;
      if any_reached p n bar q.start then (
        let x = which_start q p n low d s in let y = which_start q p n low d' s' in says_taken_def q p n low x.k_ x.j_ d s; says_taken_def q p n low y.k_ y.j_ d' s'; one_taken p n bar q.start x.k_ x.j_ y.k_ y.j_;
        let v = q.inner + 3Z * q.width * (x.j_ + 1Z) in is_that d v; is_that d' v; near_one { top = score_at p n x.k_ x.j_; low } q.rings_scale s s') else () end
  | _ -> ()); ()
