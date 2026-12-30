(* The two statements of section 3 say the same, and no second answer is right. *)
open Land_spec
open Handed
open Villages_spec
open Villages_plain
open In_places

(* {1 Lines of native/places}  What its laws ask of a list: every number is above 0, and the list is not longer than 10^12. *)

let[@def] rec from_1 (l : Form_spec.line list) : bool = match l with [] -> true | h :: r -> (match h.Form_spec.number with None -> false | Some v -> 1 <= v) && from_1 r
let[@def] fine (l : Form_spec.line list) : bool = from_1 l && Bigint.( <= ) (Region_laws.long l) 1_000_000_000_000Z
let rec (positive @ total) (l : {l : Form_spec.line list | from_1 l}) (v : {v : int | v <= 0}) : {u : unit | not (Region_spec.has_number v l)} =
  from_1_def l; Region_spec.has_number_def v l; match l with [] -> () | h :: r -> Region_spec.is_numbered_def v h; positive r v

(* {1 The watershed of a position} *)

let[@def] given (pick : int) (l : Form_spec.line list) (f : Form_spec.place) : found = found_of (Site_spec.feature pick (Region_spec.regions l) f)
let (machine_is @ total) (v : Bigint.t) : {u : unit | machine (Some v) === Site_plain.number_in (Shape_spec.N v) && machine (Some v) === small v} = machine_def (Some v); small_def v; Site_plain.number_in_def (Shape_spec.N v)
let (big_is @ total) (v : int) : {u : unit | Shapes_plain.big v === Bigint.of_int v && small (Bigint.of_int v) === v} = Shapes_plain.big_def v; small_def (Bigint.of_int v)
let (says_is @ total) (v : Bigint.t) (w : Bigint.t) : {u : unit | Shapes_plain.says (Shape_spec.N v) w === is_value (Some v) w && is_value (Some v) w === (v === w)} = Shapes_plain.says_def (Shape_spec.N v) w; is_value_def (Some v) w
(* The four values that native/places gives say the two that are given out. *)
let (given_right @ total) (pick : int) (l : {l : Form_spec.line list | fine l}) (f : Form_spec.place) :
    {u : unit | let g = given pick l f in is_found pick l f (Some g.state) (Some g.of_number) && (not (Bigint.equal g.state 1Z) || g.of_number === Bigint.of_int (small g.of_number))} =
  fine_def l; given_def pick l f; let r = Site_spec.feature pick (Region_spec.regions l) f in Site_laws.row_told pick l (fun v -> positive l v) f r; Site_plain.row_says_def pick l f r; found_of_def r;
  match r with
  | Shape_spec.N s :: Shape_spec.N n :: share :: others :: [] ->
    value_def (Shape_spec.N s); value_def (Shape_spec.N n); is_found_def pick l f (Some s) (Some n); machine_is n; big_is (machine (Some n)); says_is s 3Z; says_is s 2Z; says_is s 1Z; says_is n 0Z; says_is n (Shapes_plain.big (machine (Some n)))
  | s :: n :: _ :: _ :: [] -> Shapes_plain.says_def s 3Z; Shapes_plain.says_def s 2Z; Shapes_plain.says_def s 1Z; Shapes_plain.says_def n 0Z; Shapes_plain.says_def n (Shapes_plain.big (Site_plain.number_in n))
  | _ -> ()
(* No other two are right. *)
let (given_one @ total) (pick : int) (l : {l : Form_spec.line list | fine l}) (f : Form_spec.place) (s : Bigint.t option) (n : {n : Bigint.t option | is_found pick l f s n}) :
    {u : unit | let g = given pick l f in s === Some g.state && n === Some g.of_number} =
  fine_def l; given_def pick l f; is_found_def pick l f s n; is_value_def s 3Z; is_value_def s 2Z; is_value_def s 1Z; is_value_def n 0Z; let v = machine n in is_value_def n (Bigint.of_int v);
  match s, n with
  | Some a, Some b ->
    let much = Site_plain.lies f l v in let own = Site_plain.all_of f in Site_laws.met_told pick f l v; Site_laws.own_told f;
    let share = (if Bigint.equal a 1Z then Shape_spec.share much own else Shape_spec.M) in let others = Shape_spec.N (if Bigint.equal a 1Z then Site_plain.besides f l v 0 else 0Z) in
    let r = [ Shape_spec.N a; Shape_spec.N b; share; others ] in
    Plain_shapes.share_told share much own; Site_laws.row_told pick l (fun v -> positive l v) f r; Site_plain.row_says_def pick l f r; found_of_def r; value_def (Shape_spec.N a); value_def (Shape_spec.N b);
    machine_is b; big_is v; says_is a 3Z; says_is a 2Z; says_is a 1Z; says_is b 0Z; says_is b (Shapes_plain.big v); Shapes_plain.is_missing_def share; Shapes_plain.says_def others 0Z; Shapes_plain.says_def others (Site_plain.besides f l v 0)
  | _ -> ()
let (found_is @ total) (pick : int) (l : {l : Form_spec.line list | fine l}) (f : Form_spec.place) (s : Bigint.t option) (n : Bigint.t option) :
    {u : unit | is_found pick l f s n === (let g = given pick l f in s === Some g.state && n === Some g.of_number)} =
  given_right pick l f; if is_found pick l f s n then given_one pick l f s n else ()

(* {1 The chosen lines} *)

(* The number of each found watershed is one of the machine. *)
let[@def] rec all_machine (l : found list) : bool = match l with [] -> true | f :: r -> (not (Bigint.equal f.state 1Z) || Bigint.equal f.of_number (Bigint.of_int (small f.of_number))) && all_machine r
let (pair_is @ total) (f : found) (v : int) : {u : unit | not (Bigint.equal f.state 1Z && f.of_number === Bigint.of_int (small f.of_number)) || is_value (Some f.of_number) (Bigint.of_int v) === (small f.of_number === v)} =
  is_value_def (Some f.of_number) (Bigint.of_int v); big_is v; big_is (small f.of_number)
let rec (chosen_is @ total) (v : int) (l : {l : found list | all_machine l}) (rest : Bigint.t option list) : {u : unit | is_chosen v (many l) (found_out l rest) === Region_laws.member v (numbers_found l)} =
  let a = found_out l rest in all_machine_def l; many_def l; found_out_def l rest; is_chosen_def v (many l) a; numbers_found_def l; Region_laws.member_def v (numbers_found l); Land_laws.many_up l;
  match l with [] -> () | f :: r -> Land_laws.many_up r; chosen_is v r rest; is_value_def (Some f.state) 1Z; pair_is f v; Region_laws.member_def v (numbers_found r)
let rec (kept_is @ total) (h : {h : found list | all_machine h}) (rest : Bigint.t option list) (l : {l : Form_spec.line list | from_1 l}) :
    {u : unit | lines_kept (many h) (found_out h rest) l === chosen_lines (numbers_found h) l} =
  from_1_def l; lines_kept_def (many h) (found_out h rest) l; chosen_lines_def (numbers_found h) l;
  match l with [] -> () | k :: r -> line_number_def k; (match k.Form_spec.number with None -> () | Some v -> chosen_is v h rest); kept_is h rest r
(* A line that is kept is a line of the list. *)
let rec (kept_from_1 @ total) (h : Bigint.t) (a : Bigint.t option list) (l : {l : Form_spec.line list | from_1 l}) : {u : unit | from_1 (lines_kept h a l) && Bigint.( <= ) (Region_laws.long (lines_kept h a l)) (Region_laws.long l)} =
  let k = lines_kept h a l in from_1_def l; lines_kept_def h a l; from_1_def k; Region_laws.long_def l; Region_laws.long_def k; match l with [] -> () | _ :: r -> kept_from_1 h a r
let (kept_fine @ total) (h : Bigint.t) (a : Bigint.t option list) (l : {l : Form_spec.line list | fine l}) : {u : unit | fine (lines_kept h a l)} = fine_def l; fine_def (lines_kept h a l); kept_from_1 h a l
let rec (together_is @ total) (l : Form_spec.line list) : {u : unit | lands_together l === all_lands l} =
  lands_together_def l; all_lands_def l; match l with [] -> () | k :: r -> together_is r; Plain_regions.parts_told k; Plain_regions.onto_told (Shapes_plain.parts_of k) (all_lands r)

(* {1 The parts of an answer} *)

let rec (all_machine_is @ total) (pick : int) (l : {l : Form_spec.line list | fine l}) (p : Area_spec.corner option list) : {u : unit | all_machine (all_found pick (Region_spec.regions l) p)} =
  let g = all_found pick (Region_spec.regions l) p in all_found_def pick (Region_spec.regions l) p; all_machine_def g; match p with [] -> () | c :: r -> all_machine_is pick l r; given_right pick l (place_of c); given_def pick l (place_of c)
let rec (wells_are @ total) (pick : int) (l : {l : Form_spec.line list | fine l}) (p : Area_spec.corner option list) (a : Bigint.t option list) :
    {u : unit | wells_told pick l p a === (a === found_out (all_found pick (Region_spec.regions l) p) [])} =
  let g = all_found pick (Region_spec.regions l) p in wells_told_def pick l p a; all_found_def pick (Region_spec.regions l) p; found_out_def g [];
  match p with
  | [] -> ()
  | c :: r -> given_def pick l (place_of c); (match a with s :: n :: b -> found_is pick l (place_of c) s n; wells_are pick l r b | _ -> ())
let[@def] behind (pick : int) (every : bool) (l : Form_spec.line list) (kept : Form_spec.line list) (wells : Area_spec.corner option list) : Bigint.t option list =
  centre_out (all_lands kept) (found_out (all_found pick (Region_spec.regions (if every then l else kept)) wells) [])
let (village_is @ total) (pick : int) (every : bool) (l : {l : Form_spec.line list | fine l}) (kept : {k : Form_spec.line list | fine k}) (wells : Area_spec.corner option list) (a : Bigint.t option list) :
    {u : unit | village_told pick every l kept wells a === (a === behind pick every l kept wells)} =
  village_told_def pick every l kept wells a; behind_def pick every l kept wells; together_is kept; let m = (if every then l else kept) in let w = found_out (all_found pick (Region_spec.regions m) wells) [] in
  let o = all_lands kept in centre_out_def o w;
  match a with e :: n :: b -> wells_are pick m wells b; Centre_laws.centre_is o e n w; Centre_laws.centre_is o e n b; centre_out_def o b | _ -> ()
let rec (chosen_are @ total) (pick : int) (every : bool) (l : {l : Form_spec.line list | fine l}) (kept : {k : Form_spec.line list | fine k}) (wells : Area_spec.corner option list) (low : int) (k : Bigint.t)
    (s : {s : int list | Region_laws.grows low s}) (a : Bigint.t option list) (fact : ((w : {w : int | low < w}) -> {u : unit | Region_laws.member w s === Region_spec.has_number w kept})) :
    {u : unit | chosen_told pick every l kept wells low k a === (let r = Region_spec.regions_for s kept in k === many r && a === regions_out r (behind pick every l kept wells))} =
  let r = Region_spec.regions_for s kept in let rest = behind pick every l kept wells in
  chosen_told_def pick every l kept wells low k a; Region_spec.regions_for_def s kept; many_def r; regions_out_def r rest; Region_laws.grows_def low s; Plain_regions.head_told low kept s (fun w -> fact w);
  match s with
  | [] -> village_is pick every l kept wells a
  | v :: more ->
    let o = Region_spec.all_parts v kept in Plain_regions.land_told v kept; let later = Region_spec.regions_for more kept in Land_laws.many_up later;
    (match a with
     | n :: e :: m :: b ->
       is_value_def n (Bigint.of_int v); Centre_laws.centre_is o e m b; Centre_laws.centre_is o e m (regions_out later rest); centre_out_def o b; centre_out_def o (regions_out later rest);
       chosen_are pick every l kept wells v (Bigint.sub k 1Z) more b (fun w -> fact w; Plain_regions.rest_told v more w)
     | _ -> centre_out_def o (regions_out later rest))
let rec (places_counted @ total) (l : Area_spec.corner option list) : {u : unit | how_many_places l = many l} = how_many_places_def l; many_def l; match l with [] -> () | _ :: r -> places_counted r
let rec (homes_are @ total) (q : village) (pick : int) (l : {l : Form_spec.line list | fine l}) (p : Area_spec.corner option list) (all : Bigint.t option list) (a : Bigint.t option list) :
    {u : unit | let kept = lines_kept (how_many_places q.homes) all l in
      homes_told q pick l p all a === (let r = Region_spec.regions kept in a === found_out (all_found pick (Region_spec.regions l) p) (Some (many r) :: regions_out r (behind pick (Bigint.equal q.among 1Z) l kept q.wells)))} =
  places_counted q.homes; let kept = lines_kept (how_many_places q.homes) all l in let g = all_found pick (Region_spec.regions l) p in let r = Region_spec.regions kept in let every = Bigint.equal q.among 1Z in let rest = Some (many r) :: regions_out r (behind pick every l kept q.wells) in
  homes_told_def q pick l p all a; all_found_def pick (Region_spec.regions l) p; found_out_def g rest;
  kept_fine (how_many_places q.homes) all l;
  match p with
  | [] ->
    (match a with
     | Some k :: b ->
       fine_def kept; let s = Region_spec.numbers_of kept in Region_spec.regions_def kept; Plain_regions.all_told 0 kept (fun v -> positive kept v); chosen_are pick every l kept q.wells 0 k s b (fun w -> Region_laws.numbers_told kept w)
     | _ -> ())
  | c :: m -> given_def pick l (place_of c); (match a with s :: n :: b -> found_is pick l (place_of c) s n; homes_are q pick l m all b | _ -> ())

(* {1 The whole answer} *)

let rec (as_long @ total) (pick : int) (r : Region_spec.region list) (p : Area_spec.corner option list) : {u : unit | many (all_found pick r p) = many p} = all_found_def pick r p; many_def p; many_def (all_found pick r p); match p with [] -> () | _ :: s -> as_long pick r s
let[@def] tail_of (q : village) (pick : int) (l : Form_spec.line list) (kept : Form_spec.line list) : Bigint.t option list =
  let r = Region_spec.regions kept in Some (many r) :: regions_out r (behind pick (Bigint.equal q.among 1Z) l kept q.wells)
let (villages_are @ total) (q : {q : village | fine (lines_of q.sheds) && Bigint.( <= ) 0Z q.pick && Bigint.( <= ) q.pick 1Z && Bigint.( <= ) 0Z q.among && Bigint.( <= ) q.among 1Z}) (a : Bigint.t option list) :
    {u : unit | villages_told q a === (a === villages_answer q)} =
  let pick = small q.pick in small_def q.pick; let l = lines_of q.sheds in villages_told_def q a; villages_answer_def q; let homes = all_found pick (Region_spec.regions l) q.homes in as_long pick (Region_spec.regions l) q.homes; all_machine_is pick l q.homes;
  places_counted q.homes; let mine = lines_kept (how_many_places q.homes) a l in homes_are q pick l q.homes a a; fine_def l; let kept = chosen_lines (numbers_found homes) l in behind_def pick (Bigint.equal q.among 1Z) l kept q.wells;
  tail_of_def q pick l kept; tail_of_def q pick l mine;
  kept_is homes (tail_of q pick l mine) l; kept_is homes (tail_of q pick l kept) l

(* {1 Refusals} *)

let rec (sheds_counted @ total) (l : shed list) : {u : unit | how_many_sheds l = many l} = how_many_sheds_def l; many_def l; match l with [] -> () | _ :: r -> sheds_counted r
let rec (sheds_are @ total) (l : shed list) : {u : unit | Bigint.equal (things_of_sheds l) (sheds_size l) && shed_outside l === not (sheds_in l) && (shed_outside l || from_1 (lines_of l)) && Bigint.equal (Region_laws.long (lines_of l)) (many l)} =
  things_of_sheds_def l; sheds_size_def l; shed_outside_def l; sheds_in_def l; lines_of_def l; from_1_def (lines_of l); Region_laws.long_def (lines_of l); many_def l;
  match l with [] -> () | w :: r -> sheds_are r; Land_laws.land_things w.land_; Land_laws.land_is w.land_; Land_laws.range_is 1Z w.number 1_000_000_000Z; in__def 1Z w.number 1_000_000_000Z; small_def w.number
let rec (places_are @ total) (l : Area_spec.corner option list) : {u : unit | place_outside l === not (places_in l)} =
  place_outside_def l; places_in_def l; match l with [] -> () | p :: r -> places_are r; (match p with None -> () | Some c -> Land_laws.far_is c)
let (refusal_is @ total) (q : village) :
    {u : unit | villages_refusal q === (if no_words q then 11Z else if much q then 12Z else if out_of_reach q then 13Z else 0Z)
      && (not (Bigint.equal (villages_refusal q) 0Z) || (fine (lines_of q.sheds) && Bigint.( <= ) 0Z q.pick && Bigint.( <= ) q.pick 1Z && Bigint.( <= ) 0Z q.among && Bigint.( <= ) q.among 1Z))} =
  villages_refusal_def q; no_words_def q; much_def q; out_of_reach_def q; Land_laws.range_is 0Z q.pick 1Z; Land_laws.range_is 0Z q.among 1Z; in__def 0Z q.pick 1Z; in__def 0Z q.among 1Z; sheds_counted q.sheds; places_counted q.homes; places_counted q.wells; sheds_are q.sheds; places_are q.homes; places_are q.wells;
  fine_def (lines_of q.sheds)
(* Where a number is in range the number of the machine is the same. *)
let (same_corner @ total) (c : {c : Area_spec.corner | not (Land_plain.is_far c)}) : {u : unit | let d = corner_of c in Bigint.of_int d.Form_spec.x === c.Area_spec.x && Bigint.of_int d.Form_spec.y === c.Area_spec.y} =
  Land_plain.is_far_def c; corner_of_def c; small_def c.Area_spec.x; small_def c.Area_spec.y
let (same_number @ total) (v : {v : Bigint.t | Bigint.( <= ) 1Z v && Bigint.( <= ) v 1_000_000_000Z}) : {u : unit | Bigint.of_int (small v) === v} = small_def v
