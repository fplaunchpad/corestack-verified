(* A number added to all rings changes nothing in the answer. *)
open Bigint
open Curve_spec
open Asked_spec
open Rings_spec
open Best_laws

let rec (smoothed_raised @ total) (rings : t list) (c : t) (g : {g : t | 0Z <= g && g < long rings}) (i : {i : t | 0Z <= i}) (k : {k : t | i + k <= long rings}) : {u : unit | let n = long rings in let s = stage rings n g in
    smoothed (stage (raised rings c) n g).best i k === raised (smoothed s.best i k) (c * s.under)} =
  let n = long rings in let s = stage rings n g in smoothed_def s.best i k; smoothed_def (stage (raised rings c) n g).best i k; raised_def (smoothed s.best i k) (c * s.under); if k <= 0Z then () else begin raised_at rings c g i; smoothed_raised rings c g (i + 1Z) (k - 1Z) end
[@@decreases if k <= 0Z then 0Z else k]
let rec (slopes_raised @ total) (s : t list) (c : t) : {u : unit | slopes (raised s c) === slopes s} =
  let m = raised s c in raised_def s c; slopes_def s; slopes_def m;
  match s with
  | [] -> ()
  | _ :: s1 -> raised_def s1 c; (match s1 with [] -> () | _ :: s2 -> raised_def s2 c; (match s2 with [] -> () | _ :: s3 -> raised_def s3 c; (match s3 with [] -> () | _ :: _ -> slopes_raised s3 c)))
(* Every ring with [c] more. *)
let[@def] rec all_more (l : t option list) (c : t) : t option list = match l with [] -> [] | v :: r -> (match v with Some v -> Some (v + c) | None -> None) :: all_more r c
let rec (rings_more @ total) (l : t option list) (c : t) : {u : unit | all_there (all_more l c) === all_there l && (not (all_there l) || ring_values (all_more l c) === raised (ring_values l) c)} =
  let m = all_more l c in all_more_def l c; all_there_def l; all_there_def m; ring_values_def l; ring_values_def m; raised_def (ring_values l) c; match l with [] -> () | _ :: r -> rings_more r c
let (rings_any_level @ total) (q : {q : rings | Fits_spec.refusal_of (Rings q) = 0Z}) (c : {c : t | Fits_spec.refusal_of (Rings { q with profile = all_more q.profile c }) = 0Z}) :
    {u : unit | Fits_spec.answer (Rings { q with profile = all_more q.profile c }) === Fits_spec.answer (Rings q)} =
  let p = { q with profile = all_more q.profile c } in Fits_spec.answer_def (Rings q); Fits_spec.answer_def (Rings p); Fits_spec.figures_def (Rings q); Fits_spec.figures_def (Rings p); Answer_laws.rings_refused q; Rings_laws.is_sound_def q;
  rings_figures_def q; rings_figures_def p; rings_more q.profile c; Rings_laws.rings_are q.profile; if not (all_there q.profile) then () else begin
    let l = ring_values q.profile in let n = long l in raised_long l c; let g = smaller q.degree (n - 1Z) in smaller_def q.degree (n - 1Z); smoothed_raised l c g 0Z n; let s = stage l n g in slopes_raised (smoothed s.best 0Z n) (c * s.under); same_under l (raised l c) n g end
