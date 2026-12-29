(* The answer to a line, with the values for a percentile sorted by merging. All other questions run their definition. *)
open Bigint
open Word_spec

let (quick_sorted @ total) (q : Figure_spec.asked) (l : t list) : {r : t list | r === Figure_spec.sorted_for q l} = ghost_ (Figure_spec.sorted_for_def q l); if q.what = 4Z then Sorting.quick_order l else []
let (quick_figure @ total) (l : word list) : {r : t option list | r === Figure_spec.figure_reply l} =
  ghost_ (Figure_spec.figure_reply_def l);
  match Figure_spec.figure_read l with
  | None -> Cell_spec.refuse 2Z
  | Some { asked = q; given } ->
    let known = Figure_spec.known_values given in let images = Figure_spec.all_of given in let why = Figure_spec.figure_refusal q images known in
    if why <> 0Z then Cell_spec.refuse why
    else let kept = Figure_spec.kept_values q.above known in Some 0Z :: Figure_spec.figure_put q images (Figure_spec.long_ known) kept (quick_sorted q kept)
let (quick_for @ total) (q : Figures_spec.choice) (l : t option list) : {r : t option list | r === Figures_spec.figure_for q l} = ghost_ (Figures_spec.figure_for_def q l); Figures_spec.behind_first (quick_figure (Figures_spec.line_for q l))
let rec (quick_each @ total) (q : Figures_spec.choice) (m : Figures_spec.making) (zone : t) (l : Figures_spec.shot list) (ws : Window_spec.window list) : {r : t option list | r === Figures_spec.figures_for q m zone l ws} =
  ghost_ (Figures_spec.figures_for_def q m zone l ws);
  match ws with [] -> [] | w :: rest -> let a = quick_for q (Figures_spec.made_in m zone w l) in let later = quick_each q m zone l rest in Figures_spec.joined a later
let (quick_figures @ total) (q : Figures_spec.drawn) (l : Figures_spec.shot list) : {r : t option list | r === Figures_spec.drawn_figures q l} =
  ghost_ (Figures_spec.drawn_figures_def q l); let ws = Window_spec.windows_of q.Figures_spec.ways_of in let m = q.Figures_spec.making in let zone = q.Figures_spec.zone_of in let asked = q.Figures_spec.asked_ in
  if Figures_spec.is_other q then (let a = quick_for q.Figures_spec.up (Figures_spec.made_in m zone q.Figures_spec.frame l) in let later = quick_each (Figures_spec.above_other asked a) m zone l ws in Figures_spec.joined a later) else quick_each asked m zone l ws
let (quick_drawn @ total) (l : word list) : {r : t option list | r === Figures_spec.drawn_reply l} =
  ghost_ (Figures_spec.drawn_reply_def l);
  match Figures_spec.drawn_read l with
  | None -> Cell_spec.refuse 2Z
  | Some r ->
    let q = r.Figures_spec.drawn in let shots = r.Figures_spec.shots in let why = Figures_spec.drawn_refusal q shots in
    if why <> 0Z then Cell_spec.refuse why else let ws = Window_spec.windows_of q.Figures_spec.ways_of in let later = quick_figures q shots in Some 0Z :: Some (Window_spec.amount_of ws) :: Figures_spec.joined (Window_spec.days_of ws) later
let (quick_reply @ total) (l : word list) : {r : t option list | r === Question_spec.reply l} =
  ghost_ (Question_spec.reply_def l);
  match l with Word (Some k) :: _ when k = 3Z -> quick_figure l | Word (Some k) :: _ when k = 10Z -> quick_drawn l | _ -> Question_spec.reply l
