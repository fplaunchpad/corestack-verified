(* Section 6: the rows of the definition, which are gathered, sorted and written once each, are those that plain.ml asks for. *)
open Bigint
open Cell_spec
open Rule_spec
open Question_spec
open Plain
open Place_laws
open Row_laws

(* {1 Lists of pairs} *)

let[@def] rec in_pairs (v : t) (g : t) (l : pair list) : bool = match l with [] -> false | p :: rest -> (p.village = v && p.gp = g) || in_pairs v g rest
let rec (ours_told @ total) (ours : t list) (l : pair list) (v : t) (g : t) : {u : unit | in_pairs v g (ours_of ours l) === (in_pairs v g l && is_in v ours)} =
  ours_of_def ours l; in_pairs_def v g l; in_pairs_def v g (ours_of ours l); match l with [] -> () | _ :: r -> ours_told ours r v g
let rec (ours_villages @ total) (ours : t list) (l : pair list) (v : t) : {u : unit | is_in v (villages_in (ours_of ours l)) === (is_in v (villages_in l) && is_in v ours)} =
  ours_of_def ours l; villages_in_def l; villages_in_def (ours_of ours l); is_in_def v (villages_in l); is_in_def v (villages_in (ours_of ours l)); match l with [] -> () | _ :: r -> ours_villages ours r v
let rec (ours_gps @ total) (ours : t list) (l : pair list) (v : {v : t | is_in v ours}) : {u : unit | gps_of v (ours_of ours l) === gps_of v l} =
  ours_of_def ours l; gps_of_def v l; gps_of_def v (ours_of ours l); match l with [] -> () | _ :: r -> ours_gps ours r v
let rec (added_told @ total) (ours : t list) (gps : t list) (l : pair list) (v : t) (g : t) : {u : unit | in_pairs v g (added ours gps l) === (in_pairs v g l && not (is_in v ours) && is_in g gps)} =
  added_def ours gps l; in_pairs_def v g l; in_pairs_def v g (added ours gps l); match l with [] -> () | _ :: r -> added_told ours gps r v g
let rec (left_told @ total) (covered : t list) (ours : t list) (v : t) (g : t) : {u : unit | in_pairs v g (left_out covered ours) === (g = m () && is_in v ours && not (is_in v covered))} =
  left_out_def covered ours; is_in_def v ours; in_pairs_def v g (left_out covered ours); match ours with [] -> () | _ :: r -> left_told covered r v g

(* {1 The words of the line} *)

let rec (numbered_told @ total) (e : t list) (v : t) : {u : unit | is_in v (numbered e) === (1Z <= v && is_in v e)} = numbered_def e; is_in_def v e; is_in_def v (numbered e); match e with [] -> () | _ :: r -> numbered_told r v
let (is_ours_told @ total) (l : word list) (e : {e : t list | nums l 2Z e && length e = number_at l 1Z}) (v : t) : {u : unit | is_ours l v === is_in v (numbered e)} = is_ours_def l v; ours_end_def l; Village_laws.again_is l v 2Z e; numbered_told e v

(* The lines from place [i] on are [xs], and behind them the line of the input ends. *)
let[@def] to_the_end (l : word list) (i : t) (xs : line list) : bool @ ghost = ghost_ (0Z <= i && lines_stand l i 1Z xs && behind_lines l i 1Z (how_many xs) = amount l)
let (one_line @ total) (l : word list) (i : t) (xs : {xs : line list | to_the_end l i xs}) :
    {u : unit | match xs with
      | [] -> i = amount l && pairs xs === []
      | x :: r ->
        let v = number_at l i in let g = number_at l (i + 1Z) in
        i + 1Z < amount l && to_the_end l (i + 2Z) r && (if 1Z <= v && 1Z <= g then (match pairs xs with p :: more -> p.village = v && p.gp = g && more === pairs r | [] -> false) else pairs xs === pairs r)} =
  to_the_end_def l i xs; lines_stand_def l i 1Z xs; how_many_def xs; behind_lines_def l i 1Z (how_many xs); behind_line_def l i 1Z; pairs_def xs;
  match xs with
  | [] -> ()
  | x :: r -> Refusal_laws.how_many_up r; line_stands_def l i 1Z x; Cell_laws.field_is l (i + 1Z) x.fields 0Z; to_the_end_def l (i + 2Z) r

let rec (has_line_told @ total) (l : word list) (i : t) (xs : {xs : line list | to_the_end l i xs}) (v : {v : t | 1Z <= v}) (g : {g : t | 1Z <= g}) : {u : unit | has_line l i v g === in_pairs v g (pairs xs)} =
  one_line l i xs; has_line_def l i v g; in_pairs_def v g (pairs xs); match xs with [] -> () | _ :: r -> has_line_told l (i + 2Z) r v g
let rec (has_gp_told @ total) (l : word list) (i : t) (xs : {xs : line list | to_the_end l i xs}) (v : {v : t | 1Z <= v}) : {u : unit | has_gp l i v === is_in v (villages_in (pairs xs))} =
  one_line l i xs; has_gp_def l i v; villages_in_def (pairs xs); is_in_def v (villages_in (pairs xs)); match xs with [] -> () | _ :: r -> has_gp_told l (i + 2Z) r v
let rec (our_gp_told @ total) (l : word list) (e : {e : t list | nums l 2Z e && length e = number_at l 1Z}) (i : t) (xs : {xs : line list | to_the_end l i xs}) (g : {g : t | 1Z <= g}) :
    {u : unit | is_our_gp l i g === is_in g (gps_in (ours_of (numbered e) (pairs xs)))} =
  let ours = numbered e in one_line l i xs; is_our_gp_def l i g; let one = ours_of ours (pairs xs) in ours_of_def ours (pairs xs); gps_in_def one; is_in_def g (gps_in one); is_ours_told l e (number_at l i); is_ours_def l (number_at l i);
  match xs with [] -> () | _ :: r -> our_gp_told l e (i + 2Z) r g

(* {1 The rows of the definition} *)

let rec (known_pairs @ total) (xs : line list) (v : t) (g : t) : {u : unit | not (in_pairs v g (pairs xs)) || (1Z <= v && 1Z <= g)} = pairs_def xs; in_pairs_def v g (pairs xs); match xs with [] -> () | _ :: r -> known_pairs r v g
let[@def transparent] row_of (k : t) (v : t) (g : t) : row = { kind = k; at = { village = v; gp = g } }
let rec (rows_told @ total) (kind : t) (l : pair list) (rest : row list) (k : t) (v : t) (g : t) : {u : unit | Sort.has (row_of k v g) (rows kind l rest) === ((k = kind && in_pairs v g l) || Sort.has (row_of k v g) rest)} =
  rows_def kind l rest; Sort.has_def (row_of k v g) (rows kind l rest); in_pairs_def v g l; match l with [] -> () | p :: r -> same_row_def (row_of k v g) { kind; at = p }; rows_told kind r rest k v g
(* What plain.ml asks of a row. *)
let (asked_told @ total) (l : word list) (s : {s : section_6 | stands l (Panchayats s)}) (k : t) (v : t) (g : t) :
    {u : unit | Sort.has (row_of k v g) (all_rows (numbered s.ours) (pairs s.source)) === row_right l { k; v; g } && to_the_end l (source_from l) s.source && nums l 2Z s.ours && length s.ours = number_at l 1Z} =
  stands_def l (Panchayats s); source_from_def l; to_the_end_def l (source_from l) s.source;
  let ours = numbered s.ours in let source = pairs s.source in let one = ours_of ours source in let i = source_from l in
  all_rows_def ours source; row_right_def l { k; v; g }; is_ours_told l s.ours v; is_ours_def l v; numbered_told s.ours v;
  let left = left_out (villages_in one) ours in let more = added ours (gps_in one) source in
  rows_told 1Z one (rows 2Z more (rows 3Z left [])) k v g; rows_told 2Z more (rows 3Z left []) k v g; rows_told 3Z left [] k v g; Sort.has_def (row_of k v g) [];
  ours_told ours source v g; added_told ours (gps_in one) source v g; left_told (villages_in one) ours v g; ours_villages ours source v; known_pairs s.source v g;
  (if 1Z <= v then has_gp_told l i s.source v else ()); if 1Z <= v && 1Z <= g then begin has_line_told l i s.source v g; our_gp_told l s.ours i s.source g end else ()

(* {1 The rows as numbers} *)

let[@def] rec as_triples (l : row list) : triple list = match l with [] -> [] | r :: rest -> { k = r.kind; v = r.at.village; g = r.at.gp } :: as_triples rest
let rec (told_is @ total) (l : row list) : {u : unit | triples (told l) === as_triples l && in_threes (told l)} = told_def l; triples_def (told l); in_threes_def (told l); as_triples_def l; match l with [] -> () | _ :: r -> told_is r
let rec (same_has @ total) (l : row list) (k : t) (v : t) (g : t) : {u : unit | has_row (as_triples l) k v g === Sort.has (row_of k v g) l} =
  as_triples_def l; has_row_def (as_triples l) k v g; Sort.has_def (row_of k v g) l; match l with [] -> () | r :: rest -> same_row_def (row_of k v g) r; same_has rest k v g
let rec (same_order @ total) (l : row list) : {u : unit | in_order (as_triples l) === Sort.rising l} =
  as_triples_def l; in_order_def (as_triples l); Sort.rising_def l;
  match l with
  | [] -> ()
  | r :: rest -> same_order rest; as_triples_def rest; (match rest with [] -> () | s :: _ -> before_def r s; comes_before_def { k = r.kind; v = r.at.village; g = r.at.gp } { k = s.kind; v = s.at.village; g = s.at.gp })
let rec (all_right @ total) (l : word list) (rows : row list) (right : (r : {r : row | Sort.has r rows}) -> {u : unit | row_right l { k = r.kind; v = r.at.village; g = r.at.gp }}) : {u : unit | rows_right l (as_triples rows)} =
  as_triples_def rows; rows_right_def l (as_triples rows);
  match rows with [] -> () | r :: rest -> Sort.has_def r rows; Sort.same_is r r; right r; all_right l rest (fun s -> Sort.has_def s rows; right s)
let rec (source_told @ total) (l : word list) (i : t) (xs : {xs : line list | to_the_end l i xs}) (rows : triple list)
    (asked : (k : t) -> (v : t) -> (g : t) -> {u : unit | has_row rows k v g === row_right l { k; v; g }}) (inside : (v : {v : t | 1Z <= v}) -> (g : {g : t | 1Z <= g}) -> {u : unit | not (has_line l i v g) || has_line l (source_from l) v g}) :
    {u : unit | source_is_in l i rows} =
  one_line l i xs; source_is_in_def l i rows; let v = number_at l i in let g = number_at l (i + 1Z) in
  match xs with
  | [] -> ()
  | _ :: r ->
    (if 1Z <= v && 1Z <= g then begin has_line_def l i v g; inside v g; asked 1Z v g; asked 2Z v g; row_right_def l { k = 1Z; v; g }; row_right_def l { k = 2Z; v; g } end else ());
    source_told l (i + 2Z) r rows (fun k v g -> asked k v g) (fun v g -> has_line_def l i v g; inside v g)
let rec (ours_in @ total) (l : word list) (i : {i : t | 2Z <= i}) (e : {e : t list | nums l i e && i + length e = ours_end l}) (rows : triple list)
    (asked : (k : t) -> (v : t) -> (g : t) -> {u : unit | has_row rows k v g === row_right l { k; v; g }}) (inside : (v : t) -> {u : unit | not (comes_again l v i (ours_end l)) || comes_again l v 2Z (ours_end l)}) : {u : unit | ours_are_in l i rows} =
  nums_def l i e; length_def e; Refusal_laws.length_up e; ours_are_in_def l i rows; let v = number_at l i in
  match e with
  | [] -> ()
  | _ :: r ->
    Refusal_laws.length_up r; comes_again_def l v i (ours_end l); inside v; is_ours_def l v; asked 3Z v (gone ()); row_right_def l { k = 3Z; v; g = gone () };
    ours_in l (i + 1Z) r rows (fun k v g -> asked k v g) (fun v -> comes_again_def l v i (ours_end l); inside v)

(* {1 The two numbers in front} *)

let rec (missing_told @ total) (l : word list) (i : t) (e : {e : t list | nums l i e && i + length e = ours_end l}) : {u : unit | no_numbers l i = unnumbered e} =
  nums_def l i e; length_def e; Refusal_laws.length_up e; no_numbers_def l i; unnumbered_def e; one_if_def true; one_if_def false; match e with [] -> () | _ :: r -> Refusal_laws.length_up r; missing_told l (i + 1Z) r
let rec (other_told @ total) (l : word list) (i : t) (xs : {xs : line list | to_the_end l i xs}) (v : {v : t | 1Z <= v}) (g : t) : {u : unit | has_other l i v g === some_unlike g (gps_of v (pairs xs))} =
  one_line l i xs; has_other_def l i v g; gps_of_def v (pairs xs); some_unlike_def g (gps_of v (pairs xs)); match xs with [] -> () | _ :: r -> other_told l (i + 2Z) r v g
(* When two of a list differ, some differs from any given number. *)
let rec (two_apart @ total) (g : t) (h : t) (l : {l : t list | some_unlike h l}) : {u : unit | g = h || some_unlike g (h :: l)} = some_unlike_def h l; some_unlike_def g (h :: l); match l with [] -> () | _ :: _ -> ()
let (two_differ @ total) (g : t) (l : {l : t list | has_two l}) : {u : unit | some_unlike g l} = has_two_def l; match l with [] -> () | h :: r -> some_unlike_def g l; if g = h then () else two_apart g h r
let rec (two_told @ total) (l : word list) (i : t) (xs : {xs : line list | to_the_end l i xs}) (v : {v : t | 1Z <= v}) : {u : unit | has_two_gps l i v === has_two (gps_of v (pairs xs))} =
  one_line l i xs; has_two_gps_def l i v; gps_of_def v (pairs xs); has_two_def (gps_of v (pairs xs));
  match xs with [] -> () | _ :: r -> two_told l (i + 2Z) r v; let g = number_at l (i + 1Z) in other_told l (i + 2Z) r v g; if has_two (gps_of v (pairs r)) then two_differ g (gps_of v (pairs r)) else ()
let rec (with_two_told @ total) (l : word list) (xs : {xs : line list | to_the_end l (source_from l) xs}) (all : t list) (i : t) (e : {e : t list | nums l i e && i + length e = ours_end l})
    (inside : (v : t) -> {u : unit | not (is_in v (numbered e)) || is_in v all}) : {u : unit | in_two l i = with_two (ours_of all (pairs xs)) (numbered e)} =
  let source = pairs xs in let one = ours_of all source in
  nums_def l i e; length_def e; Refusal_laws.length_up e; in_two_def l i; numbered_def e; with_two_def one (numbered e); one_if_def true; one_if_def false;
  match e with
  | [] -> ()
  | v :: r ->
    Refusal_laws.length_up r; with_two_told l xs all (i + 1Z) r (fun w -> is_in_def w (numbered e); inside w);
    if 1Z <= v then begin
      is_in_def v (numbered e); inside v; Village_laws.again_is l v (i + 1Z) r; numbered_told r v; ours_gps all source v; two_told l (source_from l) xs v; one_if_def (not (is_in v (numbered r)) && has_two (gps_of v one)) end else ()

(* {1 The answer} *)

let (panchayats_told @ total) (l : word list) (s : {s : section_6 | stands l (Panchayats s)}) : {u : unit | panchayats_say l (0Z :: panchayats s.ours s.source)} =
  let e = s.ours in let ours = numbered e in let source = pairs s.source in let all = all_rows ours source in let rows = sorted all in let i = source_from l in
  let a = 0Z :: panchayats e s.source in panchayats_def e s.source; panchayats_say_def l a; asked_told l s 1Z 1Z 1Z; ours_end_def l; stands_def l (Panchayats s);
  missing_told l 2Z e; with_two_told l s.source ours 2Z e (fun v -> ignore (v : t)); told_is rows; Sort.sorted_rises all; same_order rows;
  let asked (k : t) (v : t) (g : t) : {u : unit | has_row (as_triples rows) k v g === row_right l { k; v; g }} = same_has rows k v g; Sort.sorted_told all (row_of k v g); asked_told l s k v g in
  all_right l rows (fun r -> Sort.sorted_told all r; asked_told l s r.kind r.at.village r.at.gp);
  source_told l i s.source (as_triples rows) (fun k v g -> asked k v g) (fun v g -> ignore (v : t); ignore (g : t));
  ours_in l 2Z e (as_triples rows) (fun k v g -> asked k v g) (fun v -> ignore (v : t))
