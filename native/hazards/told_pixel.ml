(* The answer for an accepted pixel in the words of plain.ml and plain_years.ml, year by year. *)
open Spec
open Questions
open Plain
open Plain_years
open Agree_z
open Agree_years
open Agree_scores

let[@def] rec nth_score (l : score list) (t : int) : score option = match l with [] -> None | s :: later -> if t <= 1 then Some s else nth_score later (t - 1)

(* Year [t] of the pixel, for every fraction [u] / [v], and what does not belong to one year. *)
let[@def] pixel_says (p : pixel) (a : answer) (t : int) (u : Bigint.t) (v : Bigint.t) =
  let c = usual_years p p.start in let s = usual_sum p p.start in
  has_length a.z p.years && has_length a.woods p.last
  && (t < 1 || p.years < t || z_says p (value p.index t) (value a.z t) u v)
  && (if t < 1 || p.last < t then true
      else value a.woods t = (if wood p t then 1 else 0) && (match nth_score a.scores t with Some r -> score_says p t r | None -> false))
  && (match nth_score a.scores (p.last + 1) with None -> true | Some _ -> false)
  && period_says p a.forest_years a.from_year a.to_year t
  && Bigint.of_int a.normal_years = c && (if some_base p c s then Exact.nearest s c (Bigint.of_int a.baseline) else missing a.baseline)
  && Means.hold_says a.scores a.hold_mean && Means.again_says a.scores a.again_mean

let rec (all_z_at @ total) (z : Zscore.scale) (l : int list) (n : {n : few | has_length l n}) (t : year_of) :
    {u : unit | has_length (all_z z l) n && (n < t || value (all_z z l) t = z_of z (value l t))} = ghost_ (
  has_length_def l n; all_z_def z l; has_length_def (all_z z l) n; value_def l t; value_def (all_z z l) t;
  match l with [] -> () | _ :: later -> all_z_at z later (n - 1) (if t = 1 then 1 else t - 1))

let rec (woods_length @ total) (p : ready) (t : {t : int | 1 <= t && t <= p.last + 1}) : {u : unit | has_length (forests p t) (p.last - t + 1)} = ghost_ (
  ranges p; forests_def p t; has_length_def (forests p t) (p.last - t + 1); if t <= p.last then woods_length p (t + 1) else ())
[@@decreases let t : int = t in let n : int = p.last in if t <= n then n - t + 1 else 0]

let[@def] scores_from (p : pixel) (t : int) = scores p (kinds_of p) (term p) (norm p) t

let rec (scores_at @ total) (p : ready) (from : {f : int | 1 <= f && f <= p.last + 1}) (t : year_of) :
    {u : unit | tidy (scores_from p from) (p.last - from + 1) && nth_score (scores_from p from) t === (if from + t - 1 <= p.last then Some (score_of p (from + t - 1)) else None)} = ghost_ (
  ranges p; let l = scores_from p from in let n = p.last - from + 1 in
  scores_from_def p from; scores_def p (kinds_of p) (term p) (norm p) from; tidy_def l n; nth_score_def l t;
  if from <= p.last then begin
    scores_from_def p (from + 1); score_of_def p from; score_is p from; score_says_def p from (score_of p from); all_missing_def (score_of p from);
    scores_at p (from + 1) (if t = 1 then 1 else t - 1)
  end else ())
[@@decreases let f : int = from in let n : int = p.last in if f <= n then n - f + 1 else 0]

let (pixel_told @ total) (p : ready) (t : int) (u : Bigint.t) (v : Bigint.t) : {w : unit | pixel_says p (answer p) t u v} = ghost_ (
  gone_is (); ranges p; let a = answer p in
  answer_def p; pixel_says_def p a t u v; woods_def p; term_def p; norm_def p; scores_from_def p 1;
  let y = if 1 <= t && t <= 1000 then t else 1 in
  all_z_at (scale p) p.index p.years y; (if 1 <= t && t <= p.years then begin index_value p t; z_law p (value p.index t) u v end else ());
  woods_length p 1; forests_at p 1 y; same_value a.woods y;
  scores_at p 1 y; scores_at p 1 (p.last + 1); (if 1 <= t && t <= p.last then score_is p t else ());
  period_is p t; inside_def (term p) t; period_says_def p a.forest_years a.from_year a.to_year t; length_of_def (term p);
  norm_is p; let b = norm p in (if has_base p b then begin has_base_def p b; near_is b.s b.c end else ());
  means_are a.scores p.last)

(* What the areas take from a pixel is the same. *)
let (same_scores @ total) (p : pixel) : {u : unit | scores_of p === (answer p).scores} = scores_of_def p; answer_def p
