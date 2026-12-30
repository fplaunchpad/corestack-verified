(* Laws of the answers of section 4 as they are given out: when a total is low, what two lists of works give together, what one more region changes, what [unknown] moves,
   what the totals add up to, and that the order of the works changes nothing. *)
open Bigint
open Land_spec
open In_places
open Works_spec
open Answer_plain

(* {1 Where a value stands} *)

let rec (behind_both @ total) (m : {m : t | 0Z <= m}) (n : {n : t | 0Z <= n}) (a : t option list) : {u : unit | behind (m + n) a === behind n (behind m a)} =
  behind_def (m + n) a; behind_def m a; match a with [] -> behind_def n [] | _ :: r -> if m <= 0Z then () else behind_both (m - 1Z) n r
[@@decreases m]
let rec (kinds_at @ total) (n : int) (y : t) (k : t) (j : {j : t | k <= j && j <= 8Z}) (l : settled list) (rest : t option list) : {u : unit | behind (j - k) (kinds_out n y k l rest) === kinds_out n y j l rest} =
  kinds_out_def n y k l rest; behind_def (j - k) (kinds_out n y k l rest); if k = j then () else kinds_at n y (k + 1Z) j l rest
[@@decreases if j < k then 0Z else j - k]
let (year_past @ total) (n : int) (y : t) (l : settled list) (rest : t option list) : {u : unit | behind 8Z (kinds_out n y 0Z l rest) === rest} = kinds_at n y 0Z 8Z l rest; kinds_out_def n y 8Z l rest
let rec (years_at @ total) (n : int) (from : t) (upto : t) (y : {y : t | from <= y && y <= upto + 1Z}) (l : settled list) (rest : t option list) :
    {u : unit | behind (8Z * (y - from)) (years_out n from upto l rest) === years_out n y upto l rest} =
  let a = years_out n from upto l rest in behind_def (8Z * (y - from)) a;
  if y = from then () else begin
    years_out_def n from upto l rest; let more = years_out n (from + 1Z) upto l rest in years_at n (from + 1Z) upto y l rest; year_past n from l more; behind_both 8Z (8Z * (y - (from + 1Z))) a end
[@@decreases if y < from then 0Z else y - from]
let (count_at @ total) (n : int) (from : t) (upto : t) (y : {y : t | from <= y && y <= upto}) (k : {k : t | 0Z <= k && k <= 7Z}) (l : settled list) (rest : t option list) :
    {u : unit | value_at (8Z * (y - from) + k) (years_out n from upto l rest) === Some (count n y k l)} =
  let a = years_out n from upto l rest in value_at_def (8Z * (y - from) + k) a; behind_both (8Z * (y - from)) k a; years_at n from upto y l rest; years_out_def n y upto l rest; let more = years_out n (y + 1Z) upto l rest in
  kinds_at n y 0Z k l more; kinds_out_def n y k l more
let (years_past @ total) (n : int) (from : t) (upto : {u : t | from <= u}) (l : settled list) (rest : t option list) : {u : unit | behind (8Z * (upto - from + 1Z)) (years_out n from upto l rest) === rest} =
  years_at n from upto (upto + 1Z) l rest; years_out_def n (upto + 1Z) upto l rest
(* The two values behind the counts, and what is behind these. *)
let (ends_at @ total) (w : {w : t | 0Z <= w}) (a : t option list) (x : t option) (y : t option) (rest : {r : t option list | behind w a === x :: y :: r}) :
    {u : unit | value_at w a === x && value_at (w + 1Z) a === y && behind (w + 2Z) a === rest} =
  value_at_def w a; value_at_def (w + 1Z) a; behind_both w 1Z a; behind_both w 2Z a; behind_def 1Z (x :: y :: rest); behind_def 2Z (x :: y :: rest); behind_def 0Z (y :: rest); behind_def 1Z (y :: rest); behind_def 0Z rest

let[@def] rec known (v : int) (r : Region_spec.region list) : bool = match r with [] -> false | g :: s -> of_int g.Region_spec.number = of_int v || known v s
let rec (many_up @ total) (r : Region_spec.region list) : {u : unit | 0Z <= many r} = many_def r; match r with [] -> () | _ :: s -> many_up s
let (one_row @ total) (q : {q : jobs | q.from <= q.upto}) (v : int) (l : settled list) (y : {y : t | q.from <= y && y <= q.upto}) (k : {k : t | 0Z <= k && k <= 7Z}) (rest : t option list) :
    {u : unit | let total = years_sum v q.from q.upto l in let b = years_out v q.from q.upto l (Some total :: Some (low total q.enough) :: rest) in value_at (8Z * (y - q.from) + k) b === Some (count v y k l) && value_at (width q) b === Some (years_sum v q.from q.upto l) && value_at (width q + 1Z) b === Some (low (years_sum v q.from q.upto l) q.enough)
      && behind (width q + 2Z) b === rest} =
  let total = years_sum v q.from q.upto l in let x = Some total in let z = Some (low total q.enough) in let b = years_out v q.from q.upto l (x :: z :: rest) in
  width_def q; count_at v q.from q.upto y k l (x :: z :: rest); years_past v q.from q.upto l (x :: z :: rest); ends_at (width q) b x z rest
let rec (row_told @ total) (q : {q : jobs | q.from <= q.upto}) (v : int) (r : Region_spec.region list) (l : settled list) (y : {y : t | q.from <= y && y <= q.upto}) (k : {k : t | 0Z <= k && k <= 7Z}) (rest : t option list) :
    {u : unit | match row_of (width q) (many r) v (areas_out q r l rest) with None -> not (known v r) | Some b -> known v r && value_at (8Z * (y - q.from) + k) b === Some (count v y k l) && value_at (width q) b === Some (years_sum v q.from q.upto l) && value_at (width q + 1Z) b === Some (low (years_sum v q.from q.upto l) q.enough)} =
  let a = areas_out q r l rest in areas_out_def q r l rest; many_def r; known_def v r; row_of_def (width q) (many r) v a;
  match r with
  | [] -> ()
  | g :: s ->
    many_up s; let n = g.Region_spec.number in let more = areas_out q s l rest in one_row q n l y k more; if of_int n = of_int v then () else row_told q v s l y k rest
let rec (rows_past @ total) (q : {q : jobs | q.from <= q.upto}) (r : Region_spec.region list) (l : settled list) (rest : t option list) : {u : unit | 0Z <= (width q + 3Z) * many r && behind ((width q + 3Z) * many r) (areas_out q r l rest) === rest} =
  let a = areas_out q r l rest in areas_out_def q r l rest; many_def r; width_def q; let w = width q + 3Z in behind_def (w * many r) a;
  match r with
  | [] -> ()
  | g :: s ->
    many_up s; let more = areas_out q s l rest in rows_past q s l rest; let n = g.Region_spec.number in one_row q n l q.from 0Z more; let _ : {u : unit | w * (1Z + many s) = w + w * many s} = () in behind_both w (w * many s) a;
    behind_def w a

(* {1 The figures of an answer} *)

let[@def] regions_of (q : jobs) : Region_spec.region list = Region_spec.regions (Handed.lines_of q.areas)
let[@def] all_settled (q : jobs) : settled list = settle_all q (regions_of q) q.works
let[@def] is_fine (q : jobs) : bool = works_refusal q = 0Z
let (fine_is @ total) (q : {q : jobs | is_fine q}) : {u : unit | q.from <= q.upto && Works_laws.good q (Handed.lines_of q.areas) && q.shared <= 1Z && 0Z <= q.shared} = is_fine_def q; Works_laws.refusal_is q; works_refusal_def q; in__def 0Z q.shared 1Z
let (figures @ total) (q : {q : jobs | is_fine q}) (v : int) (y : {y : t | q.from <= y && y <= q.upto}) (k : {k : t | 0Z <= k && k <= 7Z}) :
    {u : unit | let a = works_answer q in let l = all_settled q in
      if known v (regions_of q) then is_there q v a && count_said q v y k a === Some (count v y k l) && total_said q v a === Some (years_sum v q.from q.upto l) && low_said q v a === Some (low (years_sum v q.from q.upto l) q.enough)
      else not (is_there q v a) && count_said q v y k a === None && total_said q v a === None && low_said q v a === None} =
  fine_is q; let a = works_answer q in let r = regions_of q in let l = all_settled q in works_answer_def q; regions_of_def q; all_settled_def q;
  let rest = [ Some (with_fate 0Z l); Some (with_fate 1Z l); Some (with_fate 2Z l); Some (with_fate 3Z l); Some (with_fate 4Z l); Some (unplaced q.works) ] in row_told q v r l y k rest; row_def q v a;
  is_there_def q v a; count_said_def q v y k a; total_said_def q v a; low_said_def q v a; in_row_def q v (8Z * (y - q.from) + k) a; in_row_def q v (width q) a; in_row_def q v (width q + 1Z) a
let[@def] sixth (i : t) (l : settled list) (m : work list) : t = if i = 5Z then unplaced m else with_fate i l
let (six @ total) (q : {q : jobs | is_fine q}) (i : {i : t | 0Z <= i && i <= 5Z}) : {u : unit | works_said q i (works_answer q) === Some (sixth i (all_settled q) q.works)} =
  fine_is q; let r = regions_of q in let l = all_settled q in works_answer_def q; regions_of_def q; all_settled_def q; works_said_def q i (works_answer q); sixth_def i l q.works;
  let f = Some (unplaced q.works) :: [] in let e = Some (with_fate 4Z l) :: f in let d = Some (with_fate 3Z l) :: e in let c = Some (with_fate 2Z l) :: d in let b = Some (with_fate 1Z l) :: c in let rest = Some (with_fate 0Z l) :: b in
  let n = (width q + 3Z) * many r in rows_past q r l rest; let a = areas_out q r l rest in value_at_def (n + i) a; behind_both n i a;
  behind_def i rest; behind_def (i - 1Z) b; behind_def (i - 2Z) c; behind_def (i - 3Z) d; behind_def (i - 4Z) e; behind_def (i - 5Z) f

(* {1 Low}  A total is low exactly where it is below [enough]. *)

let (low_is @ total) (q : {q : jobs | is_fine q}) (v : int) :
    {u : unit | let a = works_answer q in match total_said q v a, low_said q v a with Some t, Some w -> is_there q v a && w = (if t < q.enough then 1Z else 0Z) | None, None -> not (is_there q v a) | _ -> false} =
  fine_is q; figures q v q.from 0Z; low_def (years_sum v q.from q.upto (all_settled q)) q.enough

(* {1 Two lists of works}  Each count, each total and each of the six numbers for both together is the sum of those for each. *)

let[@def] rec chained (a : settled list) (b : settled list) : settled list = match a with [] -> b | s :: r -> s :: chained r b
let rec (settled_both @ total) (q : jobs) (r : Region_spec.region list) (a : work list) (b : work list) : {u : unit | settle_all q r (both a b) === chained (settle_all q r a) (settle_all q r b) && unplaced (both a b) = unplaced a + unplaced b} =
  both_def a b; settle_all_def q r a; settle_all_def q r (both a b); chained_def (settle_all q r a) (settle_all q r b); unplaced_def a; unplaced_def (both a b); match a with [] -> () | _ :: s -> settled_both q r s b
let rec (count_both @ total) (n : int) (y : t) (k : t) (a : settled list) (b : settled list) : {u : unit | count n y k (chained a b) = count n y k a + count n y k b} =
  chained_def a b; count_def n y k a; count_def n y k (chained a b); match a with [] -> () | _ :: r -> count_both n y k r b
let rec (reach_both @ total) (n : int) (a : settled list) (b : settled list) : {u : unit | Sum_laws.reach n (chained a b) = Sum_laws.reach n a + Sum_laws.reach n b} =
  chained_def a b; Sum_laws.reach_def n a; Sum_laws.reach_def n (chained a b); match a with [] -> () | _ :: r -> reach_both n r b
let rec (fate_both @ total) (f : t) (a : settled list) (b : settled list) : {u : unit | with_fate f (chained a b) = with_fate f a + with_fate f b} =
  chained_def a b; with_fate_def f a; with_fate_def f (chained a b); match a with [] -> () | _ :: r -> fate_both f r b
(* The settled works of a question do not depend on its list of works. *)
let (settle_alike @ total) (q : jobs) (p : {p : jobs | p.from = q.from && p.upto = q.upto && p.unknown = q.unknown && p.shared = q.shared}) (r : Region_spec.region list) (w : work) : {u : unit | settle p r w === settle q r w} = settle_def p r w; settle_def q r w
let rec (all_alike @ total) (q : jobs) (p : {p : jobs | p.from = q.from && p.upto = q.upto && p.unknown = q.unknown && p.shared = q.shared}) (r : Region_spec.region list) (m : work list) : {u : unit | settle_all p r m === settle_all q r m} =
  settle_all_def p r m; settle_all_def q r m; match m with [] -> () | w :: s -> settle_alike q p r w; all_alike q p r s
let (settled_with @ total) (q : jobs) (m : work list) : {u : unit | let p = with_works q m in all_settled p === settle_all q (regions_of q) m && regions_of p === regions_of q} =
  let p = with_works q m in with_works_def q m; all_settled_def p; regions_of_def p; regions_of_def q; all_alike q p (regions_of q) m
let (sums @ total) (q : jobs) (a : {a : work list | is_fine (with_works q a)}) (b : {b : work list | is_fine (with_works q b) && is_fine (with_works q (both a b))}) (v : int) (y : {y : t | q.from <= y && y <= q.upto}) (k : {k : t | 0Z <= k && k <= 7Z}) (i : {i : t | 0Z <= i && i <= 5Z}) :
    {u : unit | let p = with_works q a in let o = with_works q b in let c = with_works q (both a b) in let x = works_answer p in let z = works_answer o in let s = works_answer c in
      count_said c v y k s === sum_of (count_said p v y k x) (count_said o v y k z) && total_said c v s === sum_of (total_said p v x) (total_said o v z) && works_said c i s === sum_of (works_said p i x) (works_said o i z)} =
  let c = both a b in with_works_def q a; with_works_def q b; with_works_def q c; settled_with q a; settled_with q b; settled_with q c; let r = regions_of q in settled_both q r a b; let l = settle_all q r a in let m = settle_all q r b in
  let p = with_works q a in let o = with_works q b in let s = with_works q c in figures p v y k; figures o v y k; figures s v y k; six p i; six o i; six s i; count_both v y k l m; reach_both v l m; fate_both i l m;
  Sum_laws.total_is q r v a; Sum_laws.total_is q r v b; Sum_laws.total_is q r v c; sixth_def i l a; sixth_def i m b; sixth_def i (settle_all q r c) c;
  sum_of_def (count_said p v y k (works_answer p)) (count_said o v y k (works_answer o)); sum_of_def (total_said p v (works_answer p)) (total_said o v (works_answer o)); sum_of_def (works_said p i (works_answer p)) (works_said o i (works_answer o))

(* {1 One more region}  With [shared] 1 the row of each other region stays. *)

let rec (known_for @ total) (v : int) (s : int list) (l : Form_spec.line list) : {u : unit | known v (Region_spec.regions_for s l) === Region_laws.member v s} =
  let r = Region_spec.regions_for s l in Region_spec.regions_for_def s l; known_def v r; Region_laws.member_def v s; match s with [] -> () | _ :: m -> known_for v m l
let (known_is @ total) (v : int) (l : Form_spec.line list) : {u : unit | known v (Region_spec.regions l) === Region_spec.has_number v l} =
  Region_spec.regions_def l; known_for v (Region_spec.numbers_of l) l; Region_laws.numbers_told l v
let rec (lines_with @ total) (i : t) (h : shed) (l : shed list) (v : {v : int | of_int (Handed.small h.number) <> of_int v}) (p : Form_spec.corner) :
    {u : unit | let m = Handed.lines_of (with_line i h l) in Region_spec.has_number v m === Region_spec.has_number v (Handed.lines_of l) && Works_plain.holds p v m === Works_plain.holds p v (Handed.lines_of l)} =
  let m = with_line i h l in with_line_def i h l; Handed.lines_of_def m; Handed.lines_of_def l; let e = Handed.lines_of m in let f = Handed.lines_of l in Region_spec.has_number_def v e; Region_spec.has_number_def v f; Works_plain.holds_def p v e; Works_plain.holds_def p v f;
  (match e with [] -> () | x :: _ -> Region_spec.is_numbered_def v x; Shapes_plain.has_def v x);
  if i <= 0Z then () else match l with [] -> () | _ :: r -> lines_with (i - 1Z) h r v p
[@@decreases if i < 0Z then 0Z else i]
let (origin @ total) (u : unit) : Form_spec.corner = Handed.corner_of { Area_spec.x = 0Z; y = 0Z }
let rec (works_with @ total) (q : {q : jobs | q.shared = 1Z}) (i : t) (h : shed) (v : {v : int | of_int (Handed.small h.number) <> of_int v}) (y : t) (k : t) (m : work list) :
    {u : unit | let p = with_areas q (with_line i h q.areas) in Works_plain.works_of p (Handed.lines_of p.areas) v y k m = Works_plain.works_of q (Handed.lines_of q.areas) v y k m} =
  let p = with_areas q (with_line i h q.areas) in with_areas_def q (with_line i h q.areas); let e = Handed.lines_of p.areas in let f = Handed.lines_of q.areas in Works_plain.works_of_def p e v y k m; Works_plain.works_of_def q f v y k m;
  match m with [] -> () | w :: r -> works_with q i h v y k r; Works_plain.is_for_def p.shared e v w; Works_plain.is_for_def q.shared f v w; (match w.where with None -> () | Some c -> lines_with i h q.areas v (Handed.corner_of c))
let (count_with @ total) (q : jobs) (i : t) (h : shed) (p : {p : jobs | q.shared = 1Z && p === with_areas q (with_line i h q.areas) && is_fine q && is_fine p}) (v : {v : int | of_int (Handed.small h.number) <> of_int v}) (y : {y : t | q.from <= y && y <= q.upto}) (k : {k : t | 0Z <= k && k <= 7Z}) :
    {u : unit | count v y k (all_settled p) = count v y k (all_settled q)} =
  with_areas_def q (with_line i h q.areas); fine_is p; fine_is q; all_settled_def p; all_settled_def q; regions_of_def p; regions_of_def q; works_with q i h v y k q.works;
  Works_laws.counts_are p (Handed.lines_of p.areas) v y k q.works; Works_laws.counts_are q (Handed.lines_of q.areas) v y k q.works
let rec (kinds_with @ total) (q : jobs) (i : t) (h : shed) (p : {p : jobs | q.shared = 1Z && p === with_areas q (with_line i h q.areas) && is_fine q && is_fine p}) (v : {v : int | of_int (Handed.small h.number) <> of_int v}) (y : {y : t | q.from <= y && y <= q.upto}) (k : {k : t | 0Z <= k}) :
    {u : unit | kinds_sum v y k (all_settled p) = kinds_sum v y k (all_settled q)} =
  kinds_sum_def v y k (all_settled p); kinds_sum_def v y k (all_settled q); if 7Z < k then () else begin count_with q i h p v y k; kinds_with q i h p v y (k + 1Z) end
[@@decreases if 7Z < k then 0Z else 8Z - k]
let rec (years_with @ total) (q : jobs) (i : t) (h : shed) (p : {p : jobs | q.shared = 1Z && p === with_areas q (with_line i h q.areas) && is_fine q && is_fine p}) (v : {v : int | of_int (Handed.small h.number) <> of_int v}) (y : {y : t | q.from <= y}) :
    {u : unit | years_sum v y q.upto (all_settled p) = years_sum v y q.upto (all_settled q)} =
  years_sum_def v y q.upto (all_settled p); years_sum_def v y q.upto (all_settled q); if q.upto < y then () else begin kinds_with q i h p v y 0Z; years_with q i h p v (y + 1Z) end
[@@decreases if q.upto < y then 0Z else q.upto + 1Z - y]
let (others_stay @ total) (q : jobs) (i : t) (h : shed) (p : {p : jobs | q.shared = 1Z && p === with_areas q (with_line i h q.areas) && is_fine q && is_fine p}) (v : {v : int | of_int (Handed.small h.number) <> of_int v}) (y : {y : t | q.from <= y && y <= q.upto}) (k : {k : t | 0Z <= k && k <= 7Z}) :
    {u : unit | let a = works_answer q in let b = works_answer p in is_there p v b === is_there q v a && count_said p v y k b === count_said q v y k a && total_said p v b === total_said q v a && low_said p v b === low_said q v a} =
  with_areas_def q (with_line i h q.areas); figures q v y k; figures p v y k; count_with q i h p v y k; years_with q i h p v q.from; regions_of_def p; regions_of_def q; known_is v (Handed.lines_of p.areas); known_is v (Handed.lines_of q.areas); lines_with i h q.areas v (origin ())

(* {1 What [unknown] moves}  From the counts with [unknown] 0: those of the kinds 1 to 6 stay, those of the kind 0 go to 7 or are left out. *)

let rec (moved @ total) (q : {q : jobs | q.unknown = 0Z}) (u : {u : t | 0Z <= u && u <= 2Z}) (r : Region_spec.region list) (n : int) (y : t) (k : {k : t | 0Z <= k && k <= 7Z}) (m : work list) :
    {w : unit | let p = with_unknown q u in let l = settle_all q r m in let s = settle_all p r m in
      count n y k s = (if k = 0Z then (if u = 0Z then count n y 0Z l else 0Z) else if k = 7Z && u = 1Z then count n y 7Z l + count n y 0Z l else count n y k l)
      && with_fate 0Z s = with_fate 0Z l && with_fate 1Z s = with_fate 1Z l} =
  let p = with_unknown q u in with_unknown_def q u; let l = settle_all q r m in let s = settle_all p r m in settle_all_def q r m; settle_all_def p r m; count_def n y k s; count_def n y k l; count_def n y 0Z l; count_def n y 7Z l;
  with_fate_def 0Z l; with_fate_def 0Z s; with_fate_def 1Z l; with_fate_def 1Z s;
  match m with
  | [] -> ()
  | w :: o ->
    moved q u r n y k o; settle_def q r w; settle_def p r w; let homes = homes_of q.shared r w.where in let kind = In_texts.Words_spec.kind_of w.sort in let placed = (match homes with [] -> false | _ :: _ -> true) in
    fate_def q.from q.upto 0Z (year_in w.stamp) kind placed; fate_def q.from q.upto u (year_in w.stamp) kind placed; column_def 0Z kind; column_def u kind; times_def n []
let (unknown_moves @ total) (q : {q : jobs | q.unknown = 0Z && is_fine q}) (u : {u : t | 0Z <= u && u <= 2Z && is_fine (with_unknown q u)}) (v : int) (y : {y : t | q.from <= y && y <= q.upto}) (k : {k : t | 0Z <= k && k <= 7Z}) :
    {w : unit | let p = with_unknown q u in let a = works_answer q in let b = works_answer p in let none = if is_there q v a then Some 0Z else None in
      is_there p v b === is_there q v a && works_said p 0Z b === works_said q 0Z a && works_said p 1Z b === works_said q 1Z a && works_said p 5Z b === works_said q 5Z a
      && count_said p v y k b === (if k = 0Z then (if u = 0Z then count_said q v y 0Z a else none) else if k = 7Z && u = 1Z then sum_of (count_said q v y 7Z a) (count_said q v y 0Z a) else count_said q v y k a)} =
  let p = with_unknown q u in with_unknown_def q u; let a = works_answer q in figures q v y k; figures q v y 0Z; figures q v y 7Z; figures p v y k; six q 0Z; six q 1Z; six q 5Z; six p 0Z; six p 1Z; six p 5Z; regions_of_def q; regions_of_def p; all_settled_def q; all_settled_def p;
  moved q u (regions_of q) v y k q.works; let l = all_settled q in let s = all_settled p in sixth_def 0Z l q.works; sixth_def 1Z l q.works; sixth_def 5Z l q.works; sixth_def 0Z s q.works; sixth_def 1Z s q.works; sixth_def 5Z s q.works;
  sum_of_def (count_said q v y 7Z a) (count_said q v y 0Z a)

(* {1 What the totals add up to}  With [shared] 0 to the counted works, and with 1 to these or more, as a work counts for each of its regions. *)

let[@def] rec reach_all (r : Region_spec.region list) (l : settled list) : t = match r with [] -> 0Z | g :: s -> Sum_laws.reach g.Region_spec.number l + reach_all s l
let[@def] rec times_all (r : Region_spec.region list) (h : int list) : t = match r with [] -> 0Z | g :: s -> times g.Region_spec.number h + times_all s h
let[@def] rec rises (low : int) (r : Region_spec.region list) : bool = match r with [] -> true | g :: s -> of_int low < of_int g.Region_spec.number && rises g.Region_spec.number s
let[@def] rec all_known (h : int list) (r : Region_spec.region list) : bool = match h with [] -> true | v :: s -> known v r && all_known s r
let rec (rises_is @ total) (low : int) (s : {s : int list | Region_laws.grows low s}) (l : Form_spec.line list) : {u : unit | rises low (Region_spec.regions_for s l)} =
  Region_spec.regions_for_def s l; rises_def low (Region_spec.regions_for s l); Region_laws.grows_def low s; match s with [] -> () | v :: m -> rises_is v m l
let rec (none_below @ total) (low : int) (r : {r : Region_spec.region list | rises low r}) (v : {v : int | of_int v <= of_int low}) : {u : unit | not (known v r)} = rises_def low r; known_def v r; match r with [] -> () | g :: s -> none_below g.Region_spec.number s v
let rec (one_of @ total) (low : int) (r : {r : Region_spec.region list | rises low r}) (v : int) : {u : unit | times_all r [ v ] = (if known v r then 1Z else 0Z)} =
  rises_def low r; known_def v r; times_all_def r [ v ]; match r with [] -> () | g :: s -> let n = g.Region_spec.number in one_of n s v; times_def n [ v ]; times_def n []; if of_int v = of_int n then none_below n s v else ()
let rec (times_first @ total) (r : Region_spec.region list) (v : int) (h : int list) : {u : unit | times_all r (v :: h) = times_all r [ v ] + times_all r h} =
  times_all_def r (v :: h); times_all_def r [ v ]; times_all_def r h; match r with [] -> () | g :: s -> let n = g.Region_spec.number in times_first s v h; times_def n (v :: h); times_def n [ v ]; times_def n []
let rec (no_times @ total) (r : Region_spec.region list) : {u : unit | times_all r [] = 0Z} = times_all_def r []; match r with [] -> () | g :: s -> times_def g.Region_spec.number []; no_times s
let[@def] rec long (h : int list) : t = match h with [] -> 0Z | _ :: r -> 1Z + long r
let rec (times_are @ total) (low : int) (r : {r : Region_spec.region list | rises low r}) (h : {h : int list | all_known h r}) : {u : unit | times_all r h = long h && 0Z <= long h} =
  long_def h; all_known_def h r; match h with [] -> no_times r | v :: s -> times_first r v s; one_of low r v; times_are low r s
let rec (known_more @ total) (h : int list) (g : Region_spec.region) (r : {r : Region_spec.region list | all_known h r}) : {u : unit | all_known h (g :: r)} = all_known_def h r; all_known_def h (g :: r); match h with [] -> () | v :: s -> known_def v (g :: r); known_more s g r
let rec (holding_known @ total) (c : Form_spec.corner) (r : Region_spec.region list) : {u : unit | all_known (holding c r) r} =
  holding_def c r; all_known_def (holding c r) r; match r with [] -> () | g :: s -> holding_known c s; known_more (holding c s) g s; known_def g.Region_spec.number r
let (homes_long @ total) (low : int) (r : {r : Region_spec.region list | rises low r}) (shared : t) (p : Area_spec.corner option) :
    {u : unit | let h = homes_of shared r p in let n = times_all r h in match h with [] -> n = 0Z | _ :: _ -> 1Z <= n && (shared <> 0Z || n = 1Z)} =
  homes_of_def shared r p; no_times r; match p with None -> () | Some c -> let d = Handed.corner_of c in let h = holding d r in holding_known d r; all_known_def h r; lowest_def h; times_are low r h; long_def h;
    match h with [] -> () | v :: s -> times_are low r s; let one = [ v ] in all_known_def one r; all_known_def [] r; times_are low r one; long_def one; long_def []
let rec (reach_one @ total) (r : Region_spec.region list) (s : settled) (l : settled list) : {u : unit | reach_all r (s :: l) = (if s.fate_ = 4Z then times_all r s.homes else 0Z) + reach_all r l} =
  reach_all_def r (s :: l); reach_all_def r l; times_all_def r s.homes; match r with [] -> () | g :: m -> Sum_laws.reach_def g.Region_spec.number (s :: l); reach_one m s l
let rec (reach_none @ total) (r : Region_spec.region list) : {u : unit | reach_all r [] = 0Z} = reach_all_def r []; match r with [] -> () | g :: s -> Sum_laws.reach_def g.Region_spec.number []; reach_none s
let rec (reached @ total) (q : jobs) (low : int) (r : {r : Region_spec.region list | rises low r}) (m : work list) :
    {u : unit | let l = settle_all q r m in with_fate 4Z l <= reach_all r l && (q.shared <> 0Z || with_fate 4Z l = reach_all r l)} =
  let l = settle_all q r m in settle_all_def q r m; with_fate_def 4Z l;
  match m with
  | [] -> reach_none r
  | w :: s ->
    reached q low r s; reach_one r (settle q r w) (settle_all q r s); settle_def q r w; homes_long low r q.shared w.where; let homes = homes_of q.shared r w.where in
    fate_def q.from q.upto q.unknown (year_in w.stamp) (In_texts.Words_spec.kind_of w.sort) (match homes with [] -> false | _ :: _ -> true)
let rec (totals_told @ total) (q : {q : jobs | q.from <= q.upto}) (o : Region_spec.region list) (m : work list) (r : Region_spec.region list) (rest : t option list) :
    {u : unit | let l = settle_all q o m in totals_of (width q) (many r) (areas_out q r l rest) = reach_all r l} =
  let l = settle_all q o m in let a = areas_out q r l rest in areas_out_def q r l rest; many_def r; reach_all_def r l; totals_of_def (width q) (many r) a;
  match r with
  | [] -> ()
  | g :: s -> many_up s; let more = areas_out q s l rest in let n = g.Region_spec.number in one_row q n l q.from 0Z more;
    Sum_laws.total_is q o n m; totals_told q o m s rest
let (totals_are @ total) (q : {q : jobs | is_fine q}) : {u : unit | let a = works_answer q in match works_said q 4Z a with None -> false | Some n -> n <= totals q a && (q.shared <> 0Z || totals q a = n)} =
  fine_is q; six q 4Z; let r = regions_of q in let l = all_settled q in works_answer_def q; regions_of_def q; all_settled_def q; sixth_def 4Z l q.works; totals_def q (works_answer q);
  let rest = [ Some (with_fate 0Z l); Some (with_fate 1Z l); Some (with_fate 2Z l); Some (with_fate 3Z l); Some (with_fate 4Z l); Some (unplaced q.works) ] in
  totals_told q r q.works r rest; let e = Handed.lines_of q.areas in Region_spec.regions_def e; Works_laws.good_def q e; Villages_laws.fine_def e; Plain_regions.all_told 0 e (fun v -> Villages_laws.positive e v); rises_is 0 (Region_spec.numbers_of e) e; reached q 0 r q.works

(* {1 The order of the works}  Two neighbours change places, and the answer stays. Each other order comes from such changes. *)

let[@def] rec turned (i : t) (l : settled list) : settled list = match l with [] -> [] | a :: r -> if i <= 0Z then (match r with [] -> l | b :: s -> b :: a :: s) else a :: turned (i - 1Z) r
let rec (settled_turned @ total) (q : jobs) (r : Region_spec.region list) (i : t) (m : work list) :
    {u : unit | let o = swapped i m in settle_all q r o === turned i (settle_all q r m) && unplaced o = unplaced m && many o = many m && all_short o === all_short m && works_in o === works_in m} =
  let o = swapped i m in swapped_def i m; settle_all_def q r m; settle_all_def q r o; turned_def i (settle_all q r m); unplaced_def m; unplaced_def o; many_def m; many_def o; all_short_def m; all_short_def o; works_in_def m; works_in_def o;
  match m with
  | [] -> ()
  | a :: s ->
    settle_all_def q r s; if i <= 0Z then (match s with [] -> () | b :: t -> let k = a :: t in settle_all_def q r k; unplaced_def s; unplaced_def k; many_def s; many_def k; all_short_def s; all_short_def k; works_in_def s; works_in_def k) else settled_turned q r (i - 1Z) s
let rec (count_turned @ total) (n : int) (y : t) (k : t) (i : t) (l : settled list) : {u : unit | count n y k (turned i l) = count n y k l} =
  let o = turned i l in turned_def i l; count_def n y k l; count_def n y k o; match l with [] -> () | a :: s -> if i <= 0Z then (match s with [] -> () | b :: t -> count_def n y k s; count_def n y k (a :: t)) else count_turned n y k (i - 1Z) s
let rec (fate_turned @ total) (f : t) (i : t) (l : settled list) : {u : unit | with_fate f (turned i l) = with_fate f l} =
  let o = turned i l in turned_def i l; with_fate_def f l; with_fate_def f o; match l with [] -> () | a :: s -> if i <= 0Z then (match s with [] -> () | b :: t -> with_fate_def f s; with_fate_def f (a :: t)) else fate_turned f (i - 1Z) s
let rec (kinds_turned @ total) (n : int) (y : t) (k : t) (i : t) (l : settled list) (rest : t option list) : {u : unit | kinds_out n y k (turned i l) rest === kinds_out n y k l rest && kinds_sum n y k (turned i l) = kinds_sum n y k l} =
  let o = turned i l in kinds_out_def n y k o rest; kinds_out_def n y k l rest; kinds_sum_def n y k o; kinds_sum_def n y k l; if 7Z < k then () else begin count_turned n y k i l; kinds_turned n y (k + 1Z) i l rest end
[@@decreases if 7Z < k then 0Z else 8Z - k]
let rec (years_turned @ total) (n : int) (y : t) (upto : t) (i : t) (l : settled list) (rest : t option list) : {u : unit | years_out n y upto (turned i l) rest === years_out n y upto l rest && years_sum n y upto (turned i l) = years_sum n y upto l} =
  let o = turned i l in years_out_def n y upto o rest; years_out_def n y upto l rest; years_sum_def n y upto o; years_sum_def n y upto l; if upto < y then () else begin years_turned n (y + 1Z) upto i l rest; kinds_turned n y 0Z i l (years_out n (y + 1Z) upto l rest) end
[@@decreases if upto < y then 0Z else upto + 1Z - y]
let rec (areas_turned @ total) (q : jobs) (p : {p : jobs | p.from = q.from && p.upto = q.upto && p.enough = q.enough}) (r : Region_spec.region list) (i : t) (l : settled list) (rest : t option list) : {u : unit | areas_out p r (turned i l) rest === areas_out q r l rest} =
  let o = turned i l in areas_out_def p r o rest; areas_out_def q r l rest;
  match r with [] -> () | g :: s -> areas_turned q p s i l rest; let n = g.Region_spec.number in let total = years_sum n q.from q.upto l in years_turned n q.from q.upto i l (Some total :: Some (low total q.enough) :: areas_out q s l rest)
let (order_is_free @ total) (q : jobs) (i : t) : {u : unit | let p = with_works q (swapped i q.works) in works_answer p === works_answer q && works_refusal p = works_refusal q} =
  let m = swapped i q.works in let p = with_works q m in with_works_def q m; works_answer_def p; works_answer_def q; works_refusal_def p; works_refusal_def q; let r = regions_of q in regions_of_def q; settled_turned q r i q.works; all_alike q p r m;
  let l = settle_all q r q.works in fate_turned 0Z i l; fate_turned 1Z i l; fate_turned 2Z i l; fate_turned 3Z i l; fate_turned 4Z i l;
  areas_turned q p r i l [ Some (with_fate 0Z l); Some (with_fate 1Z l); Some (with_fate 2Z l); Some (with_fate 3Z l); Some (with_fate 4Z l); Some (unplaced q.works) ]

(* {1 The answer to a line}  That of a question whose texts can be written is a reason, or 0 and the figures above. *)

let[@def] can_be_said (q : jobs) : bool = Asked_form.is_said (Asked_form.Works q)
let (reply_is @ total) (q : {q : jobs | can_be_said q}) :
    {u : unit | match Question_spec.reply (Asked_form.asked (Asked_form.Works q)) with Some z :: a -> (z = 0Z) === is_fine q && (z <> 0Z || a === works_answer q) | _ -> false} =
  let w = Asked_form.Works q in can_be_said_def q; Reading.question_back w; Question_spec.reply_def (Asked_form.asked w); Question_spec.answered_def w; Question_spec.answer_def w; Question_spec.refusal_def w; Cell_spec.refuse_def (works_refusal q); is_fine_def q
let rec (texts_both @ total) (a : {a : work list | Asked_form.are_texts a}) (b : {b : work list | Asked_form.are_texts b}) : {u : unit | Asked_form.are_texts (both a b)} =
  both_def a b; Asked_form.are_texts_def a; Asked_form.are_texts_def (both a b); match a with [] -> () | _ :: r -> texts_both r b
let rec (texts_swapped @ total) (i : t) (m : {m : work list | Asked_form.are_texts m}) : {u : unit | Asked_form.are_texts (swapped i m)} =
  let o = swapped i m in swapped_def i m; Asked_form.are_texts_def m; Asked_form.are_texts_def o;
  match m with [] -> () | a :: s -> Asked_form.are_texts_def s; if i <= 0Z then (match s with [] -> () | b :: t -> Asked_form.are_texts_def (a :: t)) else texts_swapped (i - 1Z) s
let (said_is @ total) (q : jobs) : {u : unit | can_be_said q === Asked_form.are_texts q.works} = can_be_said_def q; Asked_form.is_said_def (Asked_form.Works q)
let (free_in_all @ total) (q : {q : jobs | Asked_form.are_texts q.works}) (i : t) :
    {u : unit | Question_spec.reply (Asked_form.asked (Asked_form.Works (with_works q (swapped i q.works)))) === Question_spec.reply (Asked_form.asked (Asked_form.Works q))} =
  let m = swapped i q.works in let p = with_works q m in with_works_def q m; texts_swapped i q.works; order_is_free q i; let x = Asked_form.Works q in let y = Asked_form.Works p in Asked_form.is_said_def x; Asked_form.is_said_def y; Reading.question_back x; Reading.question_back y;
  Question_spec.reply_def (Asked_form.asked x); Question_spec.reply_def (Asked_form.asked y); Question_spec.answered_def x; Question_spec.answered_def y; Question_spec.answer_def x; Question_spec.answer_def y; Question_spec.refusal_def x; Question_spec.refusal_def y
