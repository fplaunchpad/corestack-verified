(* Section 7 without a search of all records for each group: the records get the numbers of their groups as keys, and a tree gives those of one group. The
   groups, their tree and the numbers are those of native/village_texts. *)
open Bigint
open Cell_spec
open Question_spec
open Ask_spec
open Homes_spec
open Tree
open Index

let rec (count_0 @ total) (l : figure list) : {u : unit | 0Z <= count l} = count_def l; match l with [] -> () | _ :: r -> count_0 r
let rec (many_0 @ total) (l : line list) : {u : unit | 0Z <= how_many l} = how_many_def l; match l with [] -> () | _ :: r -> many_0 r
(* Records as lines: the number of the group, which record it is, and the cell of its households. *)
let[@def] home_line (n : t) (i : t) (c : figure) : line = { nums = [ n; i; c.v; c.why ]; one = Blank; two = Blank; odd = false }
let[@def] rec home_lines (i : t) (ns : t list) (cells : figure list) : line list = match ns, cells with n :: ns, c :: cells -> home_line n i c :: home_lines (i + 1Z) ns cells | _ -> []
let[@def] rec cells_in (l : line list) : figure list = match l with [] -> [] | x :: rest -> { v = field x.nums 2Z; why = field x.nums 3Z } :: cells_in rest
let (home_line_is @ total) (n : t) (i : t) (c : figure) : {u : unit | let x = home_line n i c in key x = n && field x.nums 1Z = i && field x.nums 2Z = c.v && field x.nums 3Z = c.why} =
  let x = home_line n i c in home_line_def n i c; key_def x; let d = [ c.why ] in let e = c.v :: d in let f = i :: e in field_def (n :: f) 0Z; field_def (n :: f) 1Z; field_def (n :: f) 2Z; field_def (n :: f) 3Z;
  field_def f 0Z; field_def f 1Z; field_def f 2Z; field_def e 0Z; field_def e 1Z; field_def d 0Z
let rec (group_is @ total) (groups : Sort.keys) (g : {g : t list | Sort.has g groups}) (i : t) (l : Sort.keys) (cells : {c : figure list | count c = Rule_spec.tally l}) (know : (k : t list) -> {u : unit | is_some_of l groups k}) :
    {u : unit | let own = those (Rule_spec.place_in g 1Z groups) (home_lines i (Rule_spec.ranks_in groups l []) cells) in Index.first_of own = Rule_spec.place_in g i l && cells_in own === members g l cells} =
  let n = Rule_spec.place_in g 1Z groups in let ns = Rule_spec.ranks_in groups l [] in Rule_spec.ranks_in_def groups l []; home_lines_def i ns cells; those_def n (home_lines i ns cells); Rule_spec.place_in_def g i l; members_def g l cells; count_def cells;
  Rule_spec.tally_def l; Index.first_of_def (those n (home_lines i ns cells)); cells_in_def (those n (home_lines i ns cells));
  match l, cells with
  | k :: r, c :: cs -> know k; Sort.has_def k l; Sort.one_of k k; Sort.one_of k g; Sort.one_of g k; home_line_is (Rule_spec.place_in k 1Z groups) i c; one_place g k 1Z groups; group_is groups g (i + 1Z) r cs (fun h -> know h; Sort.has_def h l)
  | [], c :: cs -> count_0 cs
  | _ :: r, [] -> Sort.size_up r
  | [], [] -> ()

let rec (groups_quick @ total) (gaps : t) (all : Sort.keys @ ghost) (cells : {c : figure list | count c = Rule_spec.tally all} @ ghost) (tree : {s : Rank_laws.search | Rank_laws.is_built s && Rank_laws.flat s [] === Rule_spec.sorted all})
    (i : {i : index | i === index (home_lines 1Z (Rule_spec.ranks_in (Rule_spec.sorted all) all []) cells)}) (part : {part : Sort.keys | all_in part (Rule_spec.sorted all)}) : {r : t list | r === all_answers gaps all cells part} =
  ghost_ (all_answers_def gaps all cells part; all_in_def part (Rule_spec.sorted all));
  match part with
  | [] -> []
  | g :: rest ->
    ghost_ (let groups = Rule_spec.sorted all in Sort.sorted_rises all; Rank_laws.find_told g 1Z tree; index_told (home_lines 1Z (Rule_spec.ranks_in groups all []) cells) (Rule_spec.place_in g 1Z groups); group_is groups g 1Z all cells (fun k -> Sort.sorted_told all k));
    let own = lines_at i (Rank_laws.find g 1Z tree) in let first = Index.first_of own in let mine = cells_in own in let more = groups_quick gaps (ghost_ all) (ghost_ cells) tree i rest in group_answer gaps first mine more
let (settlements_fast @ total) (gaps : t) (ks : Sort.keys) (cells : {c : figure list | count c = Rule_spec.tally ks}) : {r : t list | r === settlements_of gaps ks cells} =
  let gs = Sort.quick ks in let tree = Rank_laws.tree_of gs in ghost_ (settlements_of_def gaps ks cells; Sort.sorted_rises ks; in_itself gs);
  let ns = numbers_quick (ghost_ gs) tree ks [] in groups_quick gaps (ghost_ ks) (ghost_ cells) tree (index (home_lines 1Z ns cells)) gs

let rec (as_many @ total) (xs : line list) (ys : {ys : line list | how_many xs = how_many ys}) : {u : unit | count (households ys) = Rule_spec.tally (Rule_spec.record_keys xs)} =
  how_many_def xs; how_many_def ys; households_def ys; Rule_spec.record_keys_def xs; count_def (households ys); Rule_spec.tally_def (Rule_spec.record_keys xs);
  match xs, ys with _ :: xs, _ :: ys -> as_many xs ys | [], _ :: ys -> many_0 ys | _ :: xs, [] -> many_0 xs | [], [] -> ()
let (homes_quick @ total) (l : word list) : {r : t list | r === homes_reply l} =
  ghost_ (homes_reply_def l);
  match tables_behind 6Z [ { g = 0Z; h = 2Z }; { g = 2Z; h = 0Z } ] l with
  | Tables [ Lines xs; Lines ys ] when homes_formed l xs ys ->
    let why = reason (homes_arguments l) (homes_sizes xs) (homes_ranges ys) in
    if why <> 0Z then [ why ] else begin ghost_ (homes_formed_def l xs ys; as_many xs ys); 0Z :: settlements_fast (arg l 2Z) (Rule_spec.record_keys xs) (households ys) end
  | _ -> [ 2Z ]
