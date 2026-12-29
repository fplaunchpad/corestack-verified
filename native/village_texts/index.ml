(* The answer to a question without a search of a whole table for each village, watershed and record: each is answered from its own lines, which a tree gives. *)
open Bigint
open Cell_spec
open Rule_spec
open Question_spec
open Tree

(* {1 What a layer has for one number} *)

type indexed = Without | Kept of index
let[@def] indexed (layer : layer) : indexed = match layer with Absent -> Without | Lines l -> Kept (index l)
(* The lines of one key alone, as a layer. *)
let[@def] own_lines (i : indexed) (k : t) : layer = match i with Without -> Absent | Kept i -> Lines (lines_at i k)
let rec (found_told @ total) (k : t) (j : t) (l : line list) : {u : unit | found k j (those k l) === found k j l && bags_found k (those k l) === bags_found k l} =
  those_def k l; found_def k j l; found_def k j (those k l); bags_found_def k l; bags_found_def k (those k l); match l with [] -> () | _ :: rest -> found_told k j rest
let (own_told @ total) (layer : layer) (k : t) (j : t) : {u : unit | let own = own_lines (indexed layer) k in cell own k j === cell layer k j && bag_cell own k === bag_cell layer k} =
  let own = own_lines (indexed layer) k in indexed_def layer; own_lines_def (indexed layer) k; cell_def layer k j; cell_def own k j; bag_cell_def layer k; bag_cell_def own k; match layer with Absent -> () | Lines l -> index_told l k; found_told k j l

(* {1 Sets of numbers} *)

let[@def] bare_line (v : t) : line = { nums = [ v ]; one = Blank; two = Blank; odd = false }
let[@def] rec bare_lines (l : t list) : line list = match l with [] -> [] | v :: rest -> bare_line v :: bare_lines rest
(* The number has a line. *)
let[@def] member (i : index) (v : t) : bool = match lines_at i v with [] -> false | _ -> true
let (bare_key @ total) (v : t) : {u : unit | key (bare_line v) = v} = bare_line_def v; key_def (bare_line v); field_def [ v ] 0Z
let rec (those_in @ total) (l : t list) (v : t) : {u : unit | is_in v l === (match those v (bare_lines l) with [] -> false | _ -> true)} =
  bare_lines_def l; is_in_def v l; those_def v (bare_lines l); match l with [] -> () | w :: rest -> bare_key w; those_in rest v
let (member_told @ total) (l : t list) (v : t) : {u : unit | member (index (bare_lines l)) v === is_in v l} = member_def (index (bare_lines l)) v; index_told (bare_lines l) v; those_in l v
let[@def transparent] is_set (i : index) (l : t list) : bool @ ghost = ghost_ (i === index (bare_lines l))
let (set_of_none @ total) (u : unit) : {i : index | is_set i []} = ghost_ (bare_lines_def []); index []
let (one_more @ total) (v : t) (l : t list @ ghost) (i : {i : index | is_set i l}) : {r : index | is_set r (v :: l)} = ghost_ (bare_lines_def (v :: l); index_def (bare_lines (v :: l))); keep (bare_line v) i

(* {1 Section 5} *)

let rec (once_quick @ total) (seen : t list @ ghost) (i : {i : index | is_set i seen}) (l : t list) : {r : t list | r === once seen l} =
  ghost_ (once_def seen l);
  match l with
  | [] -> []
  | v :: rest -> ghost_ (member_told seen v); if v < 1Z || member i v then once_quick (ghost_ seen) i rest else let more = once_quick (ghost_ (v :: seen)) (one_more v (ghost_ seen) i) rest in v :: more
let rec (villages_quick @ total) (la : t) (lb : t) (census : layer @ ghost) (i : {i : indexed | i === indexed census}) (l : t list) : {r : village list | r === villages la lb census l} =
  ghost_ (villages_def la lb census l);
  match l with
  | [] -> []
  | k :: rest ->
    let own = own_lines i k in ghost_ (own_told census k 1Z; own_told census k 2Z; own_told census k 3Z; village_def la lb census k; village_def la lb own k);
    let x = village la lb own k in let more = villages_quick la lb (ghost_ census) i rest in x :: more

(* {1 Section 6}  The lists turned round: for each watershed and each village of its list a line with the village as key, the mark, and the watershed. *)

let[@def] turned (v : t) (f : figure) (w : t) : line = { nums = [ v; f.v; f.why; w ]; one = Blank; two = Blank; odd = false }
let[@def] rec turned_list (l : t list) (f : figure) (w : t) (rest : line list) : line list = match l with [] -> rest | v :: l -> turned v f w :: turned_list l f w rest
let[@def] rec turned_all (lists : layer) (marks : layer) (w : t) (last : t) : line list =
  if w <= last then (match bag_cell lists w with Full l -> turned_list l (cell marks w 1Z) w (turned_all lists marks (w + 1Z) last) | Blank -> turned_all lists marks (w + 1Z) last) else []
[@@decreases if w <= last then last - w + 1Z else 0Z]
(* The marks of these lines, without those that have the watershed of the one before. *)
let[@def] rec marks_from (before : t) (l : line list) : figure list =
  match l with [] -> [] | x :: rest -> let w = field x.nums 3Z in if w = before then marks_from before rest else { v = field x.nums 1Z; why = field x.nums 2Z } :: marks_from w rest
let (turned_is @ total) (v : t) (f : figure) (w : t) : {u : unit | let x = turned v f w in key x = v && field x.nums 1Z = f.v && field x.nums 2Z = f.why && field x.nums 3Z = w} =
  let x = turned v f w in turned_def v f w; key_def x; let c = [ w ] in let b = f.why :: c in let a = f.v :: b in
  field_def (v :: a) 0Z; field_def (v :: a) 1Z; field_def (v :: a) 2Z; field_def (v :: a) 3Z; field_def a 0Z; field_def a 1Z; field_def a 2Z; field_def b 0Z; field_def b 1Z; field_def c 0Z
let rec (list_turned @ total) (x : t) (before : t) (l : t list) (f : figure) (w : t) (rest : line list) :
    {u : unit | marks_from before (those x (turned_list l f w rest)) === (if is_in x l && before <> w then f :: marks_from w (those x rest) else marks_from before (those x rest))} =
  turned_list_def l f w rest; is_in_def x l; those_def x (turned_list l f w rest);
  match l with [] -> () | v :: r -> turned_is v f w; list_turned x before r f w rest; if v = x then begin marks_from_def before (those x (turned_list l f w rest)); list_turned x w r f w rest end else ()
let rec (all_turned @ total) (lists : layer) (marks : layer) (x : t) (before : t) (w : {w : t | before < w}) (last : t) : {u : unit | marks_from before (those x (turned_all lists marks w last)) === marks_of lists marks x w last} =
  turned_all_def lists marks w last; marks_of_def lists marks x w last;
  if w <= last then begin
    all_turned lists marks x before (w + 1Z) last; all_turned lists marks x w (w + 1Z) last;
    match bag_cell lists w with Full l -> list_turned x before l (cell marks w 1Z) w (turned_all lists marks (w + 1Z) last) | Blank -> () end
  else begin those_def x []; marks_from_def before [] end
[@@decreases if w <= last then last - w + 1Z else 0Z]

let rec (turned_quick @ total) (lists : layer @ ghost) (marks : layer @ ghost) (a : {i : indexed | i === indexed lists}) (b : {i : indexed | i === indexed marks}) (w : t) (last : t) : {r : line list | r === turned_all lists marks w last} =
  ghost_ (turned_all_def lists marks w last);
  if w <= last then begin
    ghost_ (own_told lists w 1Z; own_told marks w 1Z);
    match bag_cell (own_lines a w) w with
    | Full l -> let rest = turned_quick (ghost_ lists) (ghost_ marks) a b (w + 1Z) last in turned_list l (cell (own_lines b w) w 1Z) w rest
    | Blank -> turned_quick (ghost_ lists) (ghost_ marks) a b (w + 1Z) last end
  else []
[@@decreases if w <= last then last - w + 1Z else 0Z]
let rec (marks_quick @ total) (gaps : t) (lists : layer @ ghost) (marks : layer @ ghost) (last : t @ ghost) (i : {i : index | i === index (turned_all lists marks 1Z last)}) (l : t list) : {r : mark list | r === all_marks gaps lists marks last l} =
  ghost_ (all_marks_def gaps lists marks last l);
  match l with
  | [] -> []
  | v :: rest ->
    ghost_ (index_told (turned_all lists marks 1Z last) v; all_turned lists marks v 0Z 1Z last);
    let x = mark gaps (marks_from 0Z (lines_at i v)) in let more = marks_quick gaps (ghost_ lists) (ghost_ marks) (ghost_ last) i rest in x :: more
let rec (unlisted_quick @ total) (lists : layer @ ghost) (a : {i : indexed | i === indexed lists}) (w : t) (last : t) : {r : t | r = without_list lists w last} =
  ghost_ (without_list_def lists w last);
  if w <= last then begin ghost_ (own_told lists w 1Z); let more = unlisted_quick (ghost_ lists) a (w + 1Z) last in one_if (match bag_cell (own_lines a w) w with Blank -> true | Full _ -> false) + more end else 0Z
[@@decreases if w <= last then last - w + 1Z else 0Z]

(* No number comes twice. The set is that of the numbers behind. *)
type once_only = { fine : bool; set : index }
let rec (different_quick @ total) (l : t list) : {r : once_only | r.fine === all_different l && is_set r.set l} =
  ghost_ (all_different_def l); match l with [] -> { fine = true; set = set_of_none () } | v :: rest -> let r = different_quick rest in ghost_ (member_told rest v); { fine = r.fine && not (member r.set v); set = one_more v (ghost_ rest) r.set }

(* {1 Section 10} *)

let rec (numbers_quick @ total) (groups : t list list @ ghost) (tree : {s : Rank_laws.search | Rank_laws.is_built s && Rank_laws.flat s [] === groups && Sort.rising groups}) (l : t list list) (rest : t list) : {r : t list | r === ranks_in groups l rest} =
  ghost_ (ranks_in_def groups l rest); match l with [] -> rest | k :: l -> ghost_ (Rank_laws.find_told k 1Z tree); let n = Rank_laws.find k 1Z tree in let more = numbers_quick (ghost_ groups) tree l rest in n :: more
(* Two keys at one place of a list are the same. *)
let rec (one_place @ total) (a : t list) (b : t list) (i : {i : t | 1Z <= i}) (l : t list list) : {u : unit | not (Sort.has a l) || (place_in a i l = place_in b i l) === (Words_spec.order a b = 0Z)} =
  place_in_def a i l; place_in_def b i l; Sort.has_def a l; match l with [] -> () | x :: r -> Sort.one_of a x; Sort.one_of b x; Sort.one_of a b; Rank_laws.no_place a (i + 1Z) r; Rank_laws.no_place b (i + 1Z) r; one_place a b (i + 1Z) r
(* The records with the numbers of their groups as keys, from record [i] on. *)
let[@def] numbered_line (n : t) (i : t) : line = { nums = [ n; i ]; one = Blank; two = Blank; odd = false }
let[@def] rec numbered (i : t) (l : t list) : line list = match l with [] -> [] | n :: rest -> numbered_line n i :: numbered (i + 1Z) rest
let[@def] first_of (l : line list) : t = match l with [] -> 0Z | x :: _ -> field x.nums 1Z
let (numbered_is @ total) (n : t) (i : t) : {u : unit | let x = numbered_line n i in key x = n && field x.nums 1Z = i} = let x = numbered_line n i in numbered_line_def n i; key_def x; field_def [ n; i ] 0Z; field_def [ n; i ] 1Z; field_def [ i ] 0Z
let[@def transparent] is_some_of (part : t list list) (all : t list list) (k : t list) : bool = not (Sort.has k part) || Sort.has k all
let rec (first_told @ total) (groups : t list list) (g : {g : t list | Sort.has g groups}) (i : t) (l : t list list) (know : (k : t list) -> {u : unit | is_some_of l groups k}) :
    {u : unit | first_of (those (place_in g 1Z groups) (numbered i (ranks_in groups l []))) = place_in g i l} =
  let n = place_in g 1Z groups in let s = ranks_in groups l [] in ranks_in_def groups l []; numbered_def i s; those_def n (numbered i s); place_in_def g i l; first_of_def (those n (numbered i s));
  match l with
  | [] -> ()
  | k :: r -> know k; Sort.has_def k l; Sort.one_of k k; numbered_is (place_in k 1Z groups) i; one_place g k 1Z groups; first_told groups g (i + 1Z) r (fun h -> know h; Sort.has_def h l)
let[@def] rec all_in (part : t list list) (all : t list list) : bool = match part with [] -> true | k :: rest -> Sort.has k all && all_in rest all
let rec (more_in @ total) (part : t list list) (k : t list) (all : {a : t list list | all_in part a}) : {u : unit | all_in part (k :: all)} =
  all_in_def part all; all_in_def part (k :: all); match part with [] -> () | x :: r -> Sort.has_def x (k :: all); more_in r k all
let rec (in_itself @ total) (l : t list list) : {u : unit | all_in l l} = all_in_def l l; match l with [] -> () | k :: r -> in_itself r; more_in r k r; Sort.has_def k l; Sort.one_of k k
let rec (firsts_quick @ total) (all : t list list @ ghost) (tree : {s : Rank_laws.search | Rank_laws.is_built s && Rank_laws.flat s [] === sorted all})
    (i : {i : index | i === index (numbered 1Z (ranks_in (sorted all) all []))}) (part : {part : t list list | all_in part (sorted all)}) : {r : t list | r === ranks_in all part []} =
  ghost_ (ranks_in_def all part []; all_in_def part (sorted all));
  match part with
  | [] -> []
  | g :: rest ->
    ghost_ (let groups = sorted all in Sort.sorted_rises all; Rank_laws.find_told g 1Z tree; index_told (numbered 1Z (ranks_in groups all [])) (place_in g 1Z groups); first_told groups g 1Z all (fun k -> Sort.sorted_told all k));
    let n = first_of (lines_at i (Rank_laws.find g 1Z tree)) in let more = firsts_quick (ghost_ all) tree i rest in n :: more
let[@def] rec numbers_then (a : t list) (b : t list) : t list = match a with [] -> b | v :: r -> v :: numbers_then r b
let rec (numbers_behind @ total) (groups : t list list) (l : t list list) (rest : t list) : {u : unit | ranks_in groups l rest === numbers_then (ranks_in groups l []) rest} =
  ranks_in_def groups l rest; ranks_in_def groups l []; numbers_then_def (ranks_in groups l []) rest; match l with [] -> () | _ :: r -> numbers_behind groups r rest
let (settlements_quick @ total) (ks : t list list) : {r : t list | r === settlements ks (sorted ks)} =
  let gs = Sort.quick ks in let tree = Rank_laws.tree_of gs in ghost_ (settlements_def ks gs; Sort.sorted_rises ks; in_itself gs);
  let ns = numbers_quick (ghost_ gs) tree ks [] in
  let firsts = firsts_quick (ghost_ ks) tree (index (numbered 1Z ns)) gs in
  ghost_ (numbers_behind gs ks firsts); tally gs :: numbers_then ns firsts

(* {1 Section 12}  The patterns turned round: for each stress and each watershed of its list a line with the watershed as key and the number of the stress. *)

let[@def] rec listed (l : t list) (n : t) (rest : line list) : line list = match l with [] -> rest | w :: l -> numbered_line w n :: listed l n rest
let[@def] rec all_listed (l : line list) : line list = match l with [] -> [] | x :: rest -> if is_stress x then listed (entries x) (key x) (all_listed rest) else all_listed rest
let[@def] rec seconds (l : line list) : t list = match l with [] -> [] | x :: rest -> field x.nums 1Z :: seconds rest
(* A stress that lists a watershed twice gives two lines, which count once. *)
let rec (list_counts @ total) (w : t) (l : t list) (n : t) (rest : line list) (v : t) :
    {u : unit | let s = seconds (those w (listed l n rest)) in let r = seconds (those w rest) in is_in v s === ((is_in w l && v = n) || is_in v r) && different s = different r + (if is_in w l && not (is_in n r) then 1Z else 0Z)} =
  let s = those w (listed l n rest) in listed_def l n rest; is_in_def w l; those_def w (listed l n rest); seconds_def s;
  match l with
  | [] -> ()
  | x :: l -> numbered_is x n; list_counts w l n rest v; list_counts w l n rest n; is_in_def v (seconds s); different_def (seconds s); one_if_def (not (is_in n (seconds (those w (listed l n rest)))))
let rec (all_counts @ total) (w : t) (l : line list) (v : t) : {u : unit | let s = seconds (those w (all_listed l)) in is_in v s === is_in v (stresses_in w l) && different s = different (stresses_in w l)} =
  all_listed_def l; stresses_in_def w l; different_def (stresses_in w l); is_in_def v (stresses_in w l);
  match l with
  | [] -> those_def w []; seconds_def []
  | x :: r -> all_counts w r v; all_counts w r (key x); one_if_def (not (is_in (key x) (stresses_in w r))); if is_stress x then list_counts w (entries x) (key x) (all_listed r) v else ()
type counted_set = { n : t; seen_ : index }
let rec (count_different @ total) (l : t list) : {r : counted_set | r.n = different l && is_set r.seen_ l} =
  ghost_ (different_def l); match l with [] -> { n = 0Z; seen_ = set_of_none () } | v :: rest -> let r = count_different rest in ghost_ (member_told rest v); { n = one_if (not (member r.seen_ v)) + r.n; seen_ = one_more v (ghost_ rest) r.seen_ }
let rec (watersheds_quick @ total) (l : line list @ ghost) (i : {i : index | i === index (all_listed l)}) (w : t) (last : t) : {r : t list | r === each_watershed (Lines l) w last} =
  ghost_ (each_watershed_def (Lines l) w last);
  if w <= last then begin
    ghost_ (index_told (all_listed l) w; all_counts w l 0Z); let f = known (count_different (seconds (lines_at i w))).n in let more = watersheds_quick (ghost_ l) i (w + 1Z) last in put f more end
  else []
[@@decreases if w <= last then last - w + 1Z else 0Z]
let (patterns_quick @ total) (patterns : layer) (last : t) : {r : t list | r === patterns_answer patterns last} =
  ghost_ (patterns_answer_def patterns last);
  match patterns with
  | Absent -> patterns_answer patterns last
  | Lines l -> let all = known (count_different (stresses l)).n in let more = watersheds_quick (ghost_ l) (index (all_listed l)) 1Z last in put all more

(* {1 The answer} *)

let (quick_answer @ total) (q : question) : {r : t list | r === answer q} =
  ghost_ (answer_def q);
  let k = q.kind in let l = lines_in q.table1 in
  if k = 5Z then (let rows = keys_of l in groups_answer q.c q.d rows (villages_quick q.a q.b (ghost_ q.table2) (indexed q.table2) (once_quick (ghost_ []) (set_of_none ()) rows)))
  else if k = 6Z then begin
    let a = indexed q.table2 in let b = indexed q.table3 in let i = index (turned_quick (ghost_ q.table2) (ghost_ q.table3) a b 1Z q.a) in
    marks_answer (unlisted_quick (ghost_ q.table2) a 1Z q.a) (marks_quick q.b (ghost_ q.table2) (ghost_ q.table3) (ghost_ q.a) i (keys_of l)) end
  else if k = 10Z then settlements_quick (record_keys l)
  else if k = 12Z then patterns_quick q.table1 q.a
  else answer q
let (quick_sizes @ total) (q : question) : {r : bool | r === sizes_right q} =
  ghost_ (sizes_right_def q); let k = q.kind in let l1 = lines_in q.table1 in let l2 = lines_in q.table2 in
  how_many l1 <= most_lines k && how_many l2 <= 10_000_000Z && how_many (lines_in q.table3) <= 10_000_000Z
  && all_short (most_in_bag k) l1 && all_short (most_in_bag k) l2 && (k <> 6Z || (different_quick (asked l1)).fine)
let (quick_refusal @ total) (q : question) : {r : t | r = refusal q} = ghost_ (refusal_def q); if not (arguments_right q) then 11Z else if not (quick_sizes q) then 12Z else if not (ranges_right q) then 13Z else 0Z
let (quick_reply @ total) (l : word list) : {r : t list | r === reply l} =
  ghost_ (reply_def l);
  match read l with None -> [ 2Z ] | Some q -> let why = quick_refusal q in if why <> 0Z then [ why ] else 0Z :: quick_answer q
