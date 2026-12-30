(* The code for section 3. The regions, the boxes around them, the watershed of a position and the set of numbers are the code of native/places. *)
open Land_spec
open Handed
open Villages_spec
open In_places

let rec (quick_found @ total) (pick : int) (h : Site_code.held list) (l : Region_spec.region list @ ghost) (fact : {u : unit | Site_code.all_held h l} @ ghost) (p : Area_spec.corner option list) :
    {r : found list | r === all_found pick l p} =
  ghost_ (all_found_def pick l p);
  match p with [] -> [] | c :: s -> let f = found_of (Site_code.feature_of pick h (ghost_ l) (ghost_ ()) (place_of c)) in f :: quick_found pick h (ghost_ l) (ghost_ ()) s
let rec (numbers_seen @ total) (l : found list) : {s : Seen_code.seen | Seen_code.is_seen s && s.Seen_code.list === numbers_found l} =
  ghost_ (numbers_found_def l);
  match l with [] -> Seen_code.none () | f :: r -> let s = numbers_seen r in if Bigint.equal f.state 1Z then Seen_code.with_ s (small f.of_number) else s
let rec (member_same @ total) (v : int) (l : int list) : {u : unit | Refusal_spec.member v l = Region_laws.member v l} = Refusal_spec.member_def v l; Region_laws.member_def v l; match l with [] -> () | _ :: r -> member_same v r
let rec (quick_chosen @ total) (s : {s : Seen_code.seen | Seen_code.is_seen s}) (l : Form_spec.line list) : {r : Form_spec.line list | r === chosen_lines s.Seen_code.list l} =
  ghost_ (chosen_lines_def s.Seen_code.list l);
  match l with [] -> [] | h :: r -> let v = line_number h in ghost_ (member_same v s.Seen_code.list); if Seen_code.has s v then h :: quick_chosen s r else quick_chosen s r
let (quick_villages @ total) (q : village) : {r : Bigint.t option list | r === villages_answer q} =
  ghost_ (villages_answer_def q);
  let pick = small q.pick in let lines = lines_of q.sheds in let regions = Region_code.regions_of lines in let held = Site_code.held_of regions in
  let homes = quick_found pick held (ghost_ regions) (ghost_ ()) q.homes in
  let kept = quick_chosen (numbers_seen homes) lines in let chosen = Region_code.regions_of kept in
  let wells = (if Bigint.equal q.among 0Z then quick_found pick (Site_code.held_of chosen) (ghost_ chosen) (ghost_ ()) q.wells else quick_found pick held (ghost_ regions) (ghost_ ()) q.wells) in
  found_out homes (Some (Land_spec.many chosen) :: regions_out chosen (centre_out (all_lands kept) (found_out wells [])))
