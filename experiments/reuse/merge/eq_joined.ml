open Weather_spec
module S = Source_spec
module J = Joined
(* The clause on drought of the old [Joined.is_answer], for an answer that [Source_spec.right] takes. *)
let (joined_eq @ total) (i : J.input) (l : lists) (x : Season_spec.weather) (r : {r : S.answer | S.right (J.files_of i x) r}) :
  {u : unit | (match r with Figures f -> J.exact_figures (J.sky_of i) l f | S.Refused _ -> true)
    = (match r with
        | Figures { dry = Some d; _ } -> J.all_exact (J.sky_of i) l d.drought 0 (count i.sky.seasons)
        | Figures { no_dry = Some (Zone j); _ } -> let g = J.files_of i x in let cm2 = S.ground_at g.ground in S.lacks_dry g cm2 (Zone j)
        | Figures { dry = None; _ } -> false
        | Refused _ -> true)} =
  let g = J.files_of i x in let cm2 = S.ground_at g.ground in S.right_def g r; J.sky_of_def i;
  match r with Figures f -> S.figures_right_def g cm2 f; J.exact_figures_def (J.sky_of i) l f | Refused _ -> ()
let (grounded_eq @ total) (i : Grounded_season.input) (l : lists) (r : Grounded_spec.answer) :
  {u : unit | let j = Grounded_season.join_of i in (match r with Grounded_spec.Figures f -> J.exact_figures (J.sky_of j) l f | Refused _ -> true)
    = (match r with
        | Figures { dry = Some d; _ } -> J.all_exact (J.sky_of j) l d.drought 0 (count i.sky.seasons)
        | Figures { no_dry = Some (Zone _); _ } -> true
        | Figures { dry = None; _ } -> false
        | Refused _ -> true)} =
  let j = Grounded_season.join_of i in Grounded_season.join_of_def i; J.sky_of_def j;
  match r with Grounded_spec.Figures f -> J.exact_figures_def (J.sky_of j) l f | Refused _ -> ()
