(* The code for the watershed of a feature. Only the regions that the feature touches or shares an area with are looked at further. *)
open Form_spec
open Shape_spec
open Region_spec
open Shape_code
open Site_spec

type held = { g : region; b : boxed }
let[@def] rec all_held (h : held list) (l : region list) : bool @ ghost = ghost_ (
  match h with [] -> (match l with [] -> true | _ -> false) | k :: h -> (match l with [] -> false | g :: l -> k.g === g && k.b.o === g.shape && is_boxed k.b && all_held h l))
let rec (held_of @ total) (l : region list) : {h : held list | all_held h l} =
  match l with [] -> ghost_ (all_held_def [] []); [] | g :: later -> let h = { g; b = boxed g.shape } :: held_of later in ghost_ (all_held_def h l); h

(* A feature with the box of its outline. *)
type sited = { f : place; around : boxed }
let[@def] is_sited (s : sited) : bool @ ghost = ghost_ (is_boxed s.around && (match s.f with Shape o -> s.around.o === o | _ -> true))
let (sited_of @ total) (f : place) : {s : sited | is_sited s && s.f === f} =
  let s = { f; around = boxed (match f with Shape o -> o | _ -> []) } in ghost_ (is_sited_def s); s

(* The regions that matter for the feature. *)
let[@def] rec that_matter (l : met list) : met list = match l with [] -> [] | g :: later -> if g.can || positive g.much then g :: that_matter later else that_matter later
let rec (matter_told @ total) (pick : int) (number : int) (l : met list) : {u : unit | best pick (that_matter l) === best pick l && others number (that_matter l) = others number l} =
  that_matter_def l; best_def pick l; best_def pick (that_matter l); others_def number l; others_def number (that_matter l); match l with [] -> () | _ :: later -> matter_told pick number later
let rec (met_of @ total) (pick : int) (s : {s : sited | is_sited s}) (h : held list) (l : region list @ ghost) (fact : {u : unit | all_held h l} @ ghost) : {m : met list | m === that_matter (all_met pick s.f l)} =
  ghost_ (all_held_def h l; is_sited_def s; all_met_def pick s.f l; that_matter_def (all_met pick s.f l));
  match h with
  | [] -> []
  | k :: later ->
    ghost_ (met_def pick s.f k.g; amount_def s.f k.g.shape; touches_def s.f k.g.shape);
    let much = (match s.f with Nowhere -> nothing () | At p -> if inside_of p k.b then whole () else nothing () | Shape _ -> shared_of s.around k.b) in
    let can = if pick = 1 then (match s.f with Nowhere -> false | At p -> point_touches_of p k.b | Shape _ -> touch_of s.around k.b) else positive much in
    let rest = met_of pick s later (ghost_ (match l with [] -> [] | _ :: more -> more)) (ghost_ ()) in
    if can || positive much then { of_ = k.g; much; can } :: rest else rest
let (feature_of @ total) (pick : int) (h : held list) (l : region list @ ghost) (fact : {u : unit | all_held h l} @ ghost) (f : place) : {c : cell list | c === feature pick l f} =
  ghost_ (feature_def pick l f);
  if not (is_somewhere f) then [ N 3Z; N 0Z; M; N 0Z ]
  else begin
    let m = met_of pick (sited_of f) h (ghost_ l) (ghost_ ()) in ghost_ (matter_told pick 0 (all_met pick f l));
    match best pick m with
    | None -> [ N 2Z; N 0Z; M; N 0Z ]
    | Some g -> ghost_ (matter_told pick g.of_.number (all_met pick f l)); [ N 1Z; N (big g.of_.number); share g.much (own f); N (others g.of_.number m) ] end
let rec (features_of @ total) (pick : int) (h : held list) (l : region list @ ghost) (fact : {u : unit | all_held h l} @ ghost) (m : line list) : {c : cell list list | c === features pick l m} =
  ghost_ (features_def pick l m); match m with [] -> [] | k :: later -> feature_of pick h (ghost_ l) (ghost_ ()) k.place :: features_of pick h (ghost_ l) (ghost_ ()) later
let (answer_of @ total) (q : question) : {r : cell list list | r === answer q} =
  ghost_ (answer_def q); let r = Region_code.regions_of q.one in features_of q.a (held_of r) (ghost_ r) (ghost_ ()) q.two
