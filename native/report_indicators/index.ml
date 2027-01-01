(* The answer to a question without a search of the whole layer for each watershed: each is answered from its own lines, which a tree gives. *)
open Bigint
open Cell_spec
open Question_spec
open Tree

(* A cell looks at the lines of its key only. *)
let rec (found_told @ total) (key : t) (j : t) (l : line list) : {u : unit | found key j (with_key key l) === found key j l} =
  with_key_def key l; found_def key j l; found_def key j (with_key key l); match l with [] -> () | _ :: rest -> found_told key j rest
let rec (row_told @ total) (key : t) (l : line list) (j : t) (n : t) : {u : unit | row (Lines (with_key key l)) key j n === row (Lines l) key j n} =
  let few = Lines (with_key key l) in row_def few key j n; row_def (Lines l) key j n; cell_def few key j; cell_def (Lines l) key j; found_told key j l;
  if j < n then row_told key l (j + 1Z) n else ()
[@@decreases if j < n then n - j else 0Z]

type indexed = Without | Kept of tree
let[@def] index (w : {w : int | is_wide w}) (layer : layer) : indexed = match layer with Absent -> Without | Lines l -> Kept (grow w l)
let (row_in @ total) (w : {w : int | is_wide w}) (layer : layer @ ghost) (i : {i : indexed | i === index w layer}) (key : {k : t | 1Z <= k && k <= of_int w}) (n : t) : {r : cell list | r === row layer key 0Z n} =
  ghost_ (index_def w layer; match layer with Absent -> () | Lines l -> grow_told w l key; row_told key l 0Z n);
  match i with Without -> row Absent key 0Z n | Kept tree -> row (Lines (get tree 1 w (place_of key))) key 0Z n

(* {1 The answer} *)

let rec (figures_quick @ total) (s : section) (w : {w : {w : int | is_wide w} | of_int w = s.w}) (ys : {ys : t list | ys === numbers s.ys}) (one : {i : indexed | i === index w s.one}) (two : {i : indexed | i === index w s.two})
    (l : {l : t list | all_from_to 1Z s.w l}) : {r : t list | r === all_figures s l} =
  ghost_ (all_figures_def s l; all_from_to_def 1Z s.w l);
  match l with
  | [] -> []
  | key :: rest ->
    ghost_ (from_to_def 1Z key s.w; figures_of_def s key);
    let f = Rule_spec.figures s.kind s.a s.b ys key (row_in w (ghost_ s.one) one key (cells_of_first s.kind s.n)) (row_in w (ghost_ s.two) two key (cells_of_second s.kind)) in
    join f (figures_quick s w ys one two rest)

let (quick_answer @ total) (q : {q : question | refusal q = 0Z}) : {r : t list | r === answer q} =
  ghost_ (answer_def q; refusal_def q);
  match q with
  | Section s -> let w = place_of s.w in ghost_ (place_of_def s.w); if of_int w = s.w then figures_quick s w (numbers s.ys) (index w s.one) (index w s.two) s.asked else answer q
  | _ -> answer q
let (quick_reply @ total) (l : word list) : {r : t list | r === reply l} =
  ghost_ (reply_def l);
  match read l with None -> [ 2Z ] | Some q -> let why = refusal q in if why <> 0Z then [ why ] else 0Z :: quick_answer q
