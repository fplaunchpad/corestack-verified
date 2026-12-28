(* The answer of question_spec.ml to one question, without looking through all of the input for each part of it. *)
open Bigint
open Crop_spec
open Question_spec

let rec (all_kinds @ total) (width : {w : t | 0Z <= w}) (l : Land_spec.shed list) (k : {k : Shelves.rack | Shelves.made (2Z * width) (Shelves.land_pieces l) (-90_000_000_000_000_000Z) 90_000_000_000_000_000Z k})
    (p : {p : Land_spec.corner list | corners_right p}) : {r : t list | r === kinds width l p} =
  ghost_ (corners_right_def p; kinds_def width l p);
  match p with
  | [] -> []
  | c :: rest ->
    ghost_ (on_map_def c);
    let v = Shelves.point_kind width l (-90_000_000_000_000_000Z) 90_000_000_000_000_000Z k c in let more = all_kinds width l k rest in v :: more
let (quick_item @ total) (first : first) (shift : t) (p : prediction) (s : season) : {r : item | r === prediction_item first shift p s} =
  ghost_ (prediction_item_def first shift p s; prediction_says_def shift p s; day_of_def shift p.from; day_of_def shift p.upto);
  { key = 10_000Z * p.field + s.year; r1 = (match first with Long -> s.part | Sure -> p.s1); r2 = (match first with Long -> p.s1 | Sure -> s.part); r3 = 0Z - p.from;
    says = [ p.c1; p.c2; p.c3; p.s1; p.s2; p.s3; Division.by (p.from + shift) 86_400; Division.by (p.upto + shift) 86_400; s.part ] }
let rec (all_predictions @ total) (first : first) (shift : {s : t | shift_right s}) (k : {k : Seasons.years | Seasons.all_years shift 1899Z 2099Z k}) (l : {l : prediction list | times_right l}) : {r : item option list | r === prediction_items first shift l} =
  ghost_ (times_right_def l; prediction_items_def first shift l; shift_right_def shift);
  match l with
  | [] -> []
  | p :: rest ->
    ghost_ (usable_def p; time_right_def p.from; time_right_def p.upto);
    let i = if usable p then begin ghost_ (Seasons.in_span shift p.from p.upto); Some (quick_item first shift p (Seasons.quick_season shift k p.from p.upto)) end else None in
    let more = all_predictions first shift k rest in i :: more
let (quick @ total) (q : {q : question | refusal q = 0Z}) : {r : t list | r === answer q} =
  ghost_ (refusal_def q; answer_def q);
  match q with
  | Points (width, l, p) -> let k = Shelves.put_up (2Z * width) (Shelves.land_pieces l) (-90_000_000_000_000_000Z) 90_000_000_000_000_000Z 26Z in all_kinds width l k p
  | Farms (cut, drop, l) ->
    let i = shape_items cut drop l in ghost_ (Fit_laws.shapes_fit cut drop l);
    let f = Picks.fill_all i 1Z in Picks.all_marks i f.tree i 1Z [ f.twice; without_number cut drop l ]
  | Year (start, stop, shift) ->
    ghost_ (time_right_def start; time_right_def stop; shift_right_def shift);
    if start < stop then begin ghost_ (Seasons.in_span shift start stop); let s = Seasons.quick_season shift (Seasons.years_for shift false) start stop in [ 1Z; s.year; s.part ] end else [ 0Z ]
  | Crops (shift, first, l) -> let i = all_predictions first shift (Seasons.years_for shift (match l with _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ -> true | _ -> false)) l in ghost_ (Fit_laws.predictions_fit first shift l); Picks.all_lines i
  | Series _ -> answer q
let (quick_reply @ total) (l : t list) : {r : t list | r === reply l && (match r with [] -> false | _ -> true)} =
  ghost_ (reply_def l);
  match read l with
  | None -> [ 2Z ]
  | Some q -> let why = refusal q in if why = 0Z then begin let r = quick q in 0Z :: r end else [ why ]
