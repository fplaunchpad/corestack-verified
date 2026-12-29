(* The answer to a question that is not refused, with the quick functions in the place of the slow ones of the definition. *)
open Bigint
open Shape_spec
open Map_spec
open Meet_spec
open Census_spec
open Question_spec
open Quick_meet

(* {1 Section 5} *)

type ready_place = { name_ : Text_order.letters option; ready_ : ready }
let[@def] rec same_places (k : ready_place list) (l : place list) : bool @ ghost = ghost_ (match k, l with [], [] -> true | r :: k, p :: l -> is_ready r.ready_ && r.ready_.of_o === p.land_ && r.name_ === p.name && same_places k l | _ -> false)
let rec (ready_places @ total) (l : place list) : {r : ready_place list | same_places r l} =
  match l with [] -> ghost_ (same_places_def [] l); [] | p :: rest -> let r = { name_ = p.name; ready_ = make_ready p.land_ } in let later = ready_places rest in ghost_ (same_places_def (r :: later) l); r :: later
let rec (quick_met @ total) (how : meet) (o : {o : ready | is_ready o}) (k : ready_place list) (l : {l : place list | same_places k l} @ ghost) : {r : Text_order.letters option list | r === met how o.of_o l} =
  ghost_ (same_places_def k l; met_def how o.of_o l);
  match k with [] -> [] | r :: later -> let rest = ghost_ (match l with [] -> [] | _ :: rest -> rest) in if quick_meets how o r.ready_ then r.name_ :: quick_met how o later rest else quick_met how o later rest
let[@def] same_villages (k : ready_place list option) (l : place list option) : bool @ ghost = ghost_ (match k, l with None, None -> true | Some k, Some l -> same_places k l | _ -> false)
let (quick_record @ total) (how : meet) (kw : ready_place list) (w : {l : place list | same_places kw l} @ ghost) (kv : ready_place list option) (v : {l : place list option | same_villages kv l} @ ghost) (o : outline) (i : t) :
    {r : record | r === record_of how w v o i} =
  let r = make_ready o in let names = quick_met how r kw w in ghost_ (record_of_def how w v o i; same_villages_def kv v);
  { id = identifier names i; watersheds = length names; of_villages = (match kv with None -> None | Some k -> let l = ghost_ (match v with None -> [] | Some l -> l) in Some (villages_of (quick_met how r k l))) }
let rec (quick_records @ total) (how : meet) (kw : ready_place list) (w : {l : place list | same_places kw l} @ ghost) (kv : ready_place list option) (v : {l : place list option | same_villages kv l} @ ghost) (l : outline list) (i : t) :
    {r : record list | r === records how w v l i} =
  ghost_ (records_def how w v l i); match l with [] -> [] | o :: rest -> let r = quick_record how kw w kv v o i in r :: quick_records how kw w kv v rest (i + 1Z)
let (quick_places @ total) (how : meet) (l : outline list) (w : place list) (v : place list option) : {r : t list | r === records_written (records how w v l 0Z)} =
  let kw = ready_places w in let kv = (match v with None -> None | Some l -> Some (ready_places l)) in ghost_ (same_villages_def kv v); records_written (quick_records how kw w kv v l 0Z)

(* {1 Section 7} *)

let[@def] rec same_outlines (k : ready list) (l : outline list) : bool @ ghost = ghost_ (match k, l with [], [] -> true | r :: k, o :: l -> is_ready r && r.of_o === o && same_outlines k l | _ -> false)
let rec (ready_outlines @ total) (l : outline list) : {r : ready list | same_outlines r l} =
  match l with [] -> ghost_ (same_outlines_def [] l); [] | o :: rest -> let r = make_ready o in let later = ready_outlines rest in ghost_ (same_outlines_def (r :: later) l); r :: later
let rec (quick_pairs_of @ total) (how : meet) (o : {o : ready | is_ready o}) (i : t) (k : ready list) (l : {l : outline list | same_outlines k l} @ ghost) (j : t) (more : pair list) : {r : pair list | r === pairs_of how o.of_o i l j more} =
  ghost_ (same_outlines_def k l; pairs_of_def how o.of_o i l j more);
  match k with [] -> more | p :: later -> let rest = ghost_ (match l with [] -> [] | _ :: rest -> rest) in let others = quick_pairs_of how o i later rest (j + 1Z) more in if quick_meets how o p then { body = i; pond = 0Z - j } :: others else others
let rec (quick_pairs @ total) (how : meet) (bodies : outline list) (i : t) (k : ready list) (l : {l : outline list | same_outlines k l} @ ghost) : {r : pair list | r === pairs how bodies i l} =
  ghost_ (pairs_def how bodies i l); match bodies with [] -> [] | o :: rest -> let r = make_ready o in let later = quick_pairs how rest (i + 1Z) k l in quick_pairs_of how r i k l 1Z later
let (quick_merged @ total) (how : meet) (join : join) (bodies : outline list) (ponds : outline list) : {r : t list | r === merged_answer how join bodies ponds} =
  ghost_ (merged_answer_def how join bodies ponds; lines_def how join bodies ponds);
  let pairs_ = quick_pairs how bodies 1Z (ready_outlines ponds) ponds in let nb = number_of_outlines bodies in let np = number_of_outlines ponds in
  let l = (match join with Groups -> Quick_groups.all_groups pairs_ nb np | Each_body -> each_body pairs_ 1Z nb np) in
  lines_count l :: lines_written bodies ponds l (list_written (shared_ponds l 1Z np) [])

(* {1 All sections} *)

let (quick_census @ total) (c : {c : census | 0Z <= c.reach && scales_right c.points}) : {r : t list | r === census_answer c} =
  ghost_ (census_answer_def c);
  let chosen = Quick_near.quick_choices c (Quick_near.ready_waters c.waters) c.points in let keeps = kept c 1Z c.waters chosen in let columns = all_columns c in
  list_written chosen (list_written keeps (how_many columns :: names_written columns (tables_written (all_values c c.waters keeps))))
let (quick_answer @ total) (q : {q : question | refusal q = 0Z}) : {r : t list | r === answer q} =
  ghost_ (refusal_def q; answer_def q);
  match q with
  | Repair (fill, kx, ky, o, l) -> ghost_ (is_scale_def kx ky; within_limits_def 1Z kx 120_000_000Z; within_limits_def 1Z ky 120_000_000Z; Distance_laws.not_below kx ky); Quick_area.quick_repaired fill kx ky o l
  | Pixels (b, m, n, o) ->
    ghost_ (is_scale_def b.kx b.ky; within_limits_def 1Z b.kx 120_000_000Z; within_limits_def 1Z b.ky 120_000_000Z); let first = Quick_pixels.quick_map b o m in let second = Quick_pixels.quick_map b o n in found_written first (found_written second [])
  | Places (how, l, w, v) -> quick_places how l w v
  | Records c -> ghost_ (within_limits_def 0Z c.reach 10_000_000Z); quick_census c
  | Merge (how, join, l, k) -> quick_merged how join l k
  | Remain _ -> answer q

(* {1 One line}  from its numbers, if all its words are whole numbers. *)

let (quick_reply @ total) (l : t list option) : {r : t list | r === Reading.reply l && (match r with [] -> false | _ -> true)} =
  ghost_ (Reading.reply_def l);
  match l with
  | None -> [ 1Z ]
  | Some l ->
    (match Reading.read l with
     | None -> [ 2Z ]
     | Some q -> let why = refusal q in if why = 0Z then begin let r = quick_answer q in 0Z :: r end else [ why ])
