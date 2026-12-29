(* Section 4 with the lines of each table in a tree, so that those with a key are found without going through all. Proved to give what the definition gives. *)
open Bigint
open Basic_spec
open Join_spec

(* {1 A tree of keys}  A node has a key, its lines in their order and how many these are. Another key is to the left when its mark is smaller and else to
   the right. The mark is a number made from the characters, so keys in alphabetical order make no deep tree. Nothing about marks is used in the proof. *)

let[@def] rec mark_from (m : t) (n : letters) : t = match n with [] -> m | c :: rest -> mark_from ((m * 1_000_003Z + c + 7Z) mod 2_305_843_009_213_693_951Z) rest
let[@def] mark (n : letters) : t = mark_from 5_381Z n
type tree = Leaf | Node of letters * t * table_line list * t * tree * tree [@@inductive]
let[@def] rec put_line (n : letters) (m : t) (x : table_line) (tree : tree) : tree =
  match tree with
  | Leaf -> Node (n, m, [ x ], 1Z, Leaf, Leaf)
  | Node (k, p, found, many, a, b) ->
    if m = p && same_text n k then Node (k, p, x :: found, many + 1Z, a, b) else if m < p then Node (k, p, found, many, put_line n m x a, b) else Node (k, p, found, many, a, put_line n m x b)
let[@def] rec look (n : letters) (m : t) (tree : tree) : table_line list =
  match tree with Leaf -> [] | Node (k, p, found, _, a, b) -> if m = p && same_text n k then found else if m < p then look n m a else look n m b
let[@def] rec how_many (n : letters) (m : t) (tree : tree) : t = match tree with Leaf -> 0Z | Node (k, p, _, many, a, b) -> if m = p && same_text n k then many else if m < p then how_many n m a else how_many n m b
let[@def] rec tree_of (l : table_line list) : tree = match l with [] -> Leaf | x :: rest -> let tree = tree_of rest in (match x.key with None -> tree | Some n -> put_line n (mark n) x tree)

let rec (put_found @ total) (n : letters) (m : t) (x : table_line) (tree : tree) (k : letters) (p : {p : t | not (same_text k n) || p = m}) :
    {u : unit | let new_ = put_line n m x tree in look k p new_ === (if same_text k n then x :: look k p tree else look k p tree) && how_many k p new_ = how_many k p tree + (if same_text k n then 1Z else 0Z)} =
  put_line_def n m x tree; let new_ = put_line n m x tree in look_def k p tree; look_def k p new_; how_many_def k p tree; how_many_def k p new_; look_def k p Leaf; how_many_def k p Leaf;
  Join_laws.same_text_is k n; match tree with Leaf -> () | Node (d, _, _, _, a, b) -> Join_laws.same_text_is n d; Join_laws.same_text_is k d; put_found n m x a k p; put_found n m x b k p
let rec (tree_told @ total) (l : table_line list) (k : letters) : {u : unit | look k (mark k) (tree_of l) === with_key (Some k) l && how_many k (mark k) (tree_of l) = long_ (with_key (Some k) l)} =
  tree_of_def l; with_key_def (Some k) l; long__def (with_key (Some k) l); look_def k (mark k) Leaf; how_many_def k (mark k) Leaf;
  match l with [] -> () | x :: rest -> tree_told rest k; same_key_def (Some k) x.key; (match x.key with None -> () | Some n -> Join_laws.same_text_is k n; put_found n (mark n) x (tree_of rest) k (mark k))

(* {1 Tables with their trees} *)

type planted = { columns_ : letters list; lines_ : table_line list; tree : tree }
let[@def] rec plant (l : table option list) : planted option list =
  match l with [] -> [] | None :: rest -> None :: plant rest | Some x :: rest -> Some { columns_ = x.columns; lines_ = x.lines; tree = tree_of x.lines } :: plant rest

let rec (repeated @ total) (tree : tree) (all : {l : table_line list | tree === tree_of l} @ ghost) (l : table_line list) : {b : bool | b === Plain_join.one_repeated all l} =
  ghost_ (Plain_join.one_repeated_def all l);
  match l with
  | [] -> false
  | x :: rest ->
    ghost_ (Join_laws.lines_are x.key all; Plain_laws.amount_is (with_key x.key all));
    (match x.key with
     | None -> ghost_ (Twice_laws.no_key all; Plain.amount_def ([] : table_line list)); repeated tree all rest
     | Some n -> ghost_ (tree_told all n); if 2Z <= how_many n (mark n) tree then true else repeated tree all rest)
let rec (quick_twice @ total) (i : t) (l : table option list @ ghost) (p : {p : planted option list | p === plant l}) : {r : t | r = first_twice i l} =
  ghost_ (plant_def l; first_twice_def i l);
  match p with
  | [] -> 0Z
  | None :: rest -> quick_twice (i + 1Z) (ghost_ (match l with [] -> [] | _ :: more -> more)) rest
  | Some x :: rest ->
    let b = repeated x.tree (ghost_ x.lines_) x.lines_ in ghost_ (Twice_laws.repeated_is x.lines_);
    if b then i else quick_twice (i + 1Z) (ghost_ (match l with [] -> [] | _ :: more -> more)) rest

(* {1 Counting} *)

(* The number of lines from each line of the first table, with the mark of its key. *)
type growing_ = { key_of : letters option; mark_of : t; times_ : t }
let[@def] key_mark (key : letters option) : t = match key with None -> 0Z | Some n -> mark n
let[@def] rec unmarked (l : growing_ list) : grown list = match l with [] -> [] | g :: rest -> { from_key = g.key_of; so_far = g.times_ } :: unmarked rest
let[@def] rec marked (l : growing_ list) : bool = match l with [] -> true | g :: rest -> g.mark_of = key_mark g.key_of && marked rest
let[@def] met (outer : bool) (key : letters option) (m : t) (tree : tree) : t = let k = match key with None -> 0Z | Some n -> how_many n m tree in if k = 0Z && outer then 1Z else k
let (met_is @ total) (outer : bool) (key : letters option) (l : table_line list) : {u : unit | met outer key (key_mark key) (tree_of l) = times_met outer key l} =
  met_def outer key (key_mark key) (tree_of l); times_met_def outer key l; key_mark_def key; match key with None -> Twice_laws.no_key l; long__def ([] : table_line list) | Some n -> tree_told l n
let rec (begin_ @ total) (l : table_line list) : {r : growing_ list | unmarked r === beginnings l && marked r} =
  ghost_ (beginnings_def l; unmarked_def []; marked_def []);
  match l with [] -> [] | x :: rest -> let later = begin_ rest in let r = { key_of = x.key; mark_of = key_mark x.key; times_ = 1Z } :: later in ghost_ (unmarked_def r; marked_def r); r
let rec (quick_grow @ total) (outer : bool) (l : table_line list @ ghost) (tree : {tree : tree | tree === tree_of l}) (s : {s : growing_ list | marked s}) : {r : growing_ list | unmarked r === grow outer l (unmarked s) && marked r} =
  ghost_ (marked_def s; unmarked_def s; grow_def outer l (unmarked s));
  match s with [] -> [] | g :: rest ->
    let later = quick_grow outer l tree rest in ghost_ (met_is outer g.key_of l); let r = { g with times_ = g.times_ * met outer g.key_of g.mark_of tree } :: later in ghost_ (unmarked_def r; marked_def r); r
let rec (quick_sum @ total) (s : growing_ list) : {r : t | r = grown_sum (unmarked s)} = ghost_ (unmarked_def s; grown_sum_def (unmarked s)); match s with [] -> 0Z | g :: rest -> g.times_ + quick_sum rest
let rec (quick_many @ total) (outer : bool) (s : {s : growing_ list | marked s}) (l : table option list @ ghost) (p : {p : planted option list | p === plant l}) : {b : bool | b === too_many outer (unmarked s) l} =
  ghost_ (plant_def l; too_many_def outer (unmarked s) l);
  match p with
  | [] -> false
  | None :: rest -> quick_many outer s (ghost_ (match l with [] -> [] | _ :: more -> more)) rest
  | Some x :: rest -> let s = quick_grow outer (ghost_ x.lines_) x.tree s in if 10_000_000Z < quick_sum s then true else quick_many outer s (ghost_ (match l with [] -> [] | _ :: more -> more)) rest

(* {1 Joining} *)

let[@def] lines_found (key : letters option) (m : t) (tree : tree) : table_line list = match key with None -> [] | Some n -> look n m tree
let (found_is @ total) (key : letters option) (l : table_line list) : {u : unit | lines_found key (key_mark key) (tree_of l) === with_key key l} =
  lines_found_def key (key_mark key) (tree_of l); key_mark_def key; match key with None -> Twice_laws.no_key l | Some n -> tree_told l n
let rec (quick_ways @ total) (outer : bool) (key : letters option) (m : {m : t | m = key_mark key}) (l : table option list @ ghost) (p : {p : planted option list | p === plant l}) : {r : gift list list | r === ways outer key l} =
  ghost_ (plant_def l; ways_def outer key l);
  match p with
  | [] -> [ [] ]
  | None :: rest -> quick_ways outer key m (ghost_ (match l with [] -> [] | _ :: more -> more)) rest
  | Some x :: rest ->
    ghost_ (found_is key x.lines_);
    (match lines_found key m x.tree with
     | [] -> if outer then quick_ways outer key m (ghost_ (match l with [] -> [] | _ :: more -> more)) rest else []
     | y :: more -> each_before x.columns_ (y :: more) (quick_ways outer key m (ghost_ (match l with [] -> [] | _ :: more -> more)) rest))
let rec (quick_rows @ total) (outer : bool) (columns : letters list) (first : table_line list) (l : table option list @ ghost) (p : {p : planted option list | p === plant l}) : {r : row list | r === all_rows outer columns first l} =
  ghost_ (all_rows_def outer columns first l);
  match first with [] -> [] | x :: rest -> rows_with x.key { names = columns; given = x.values } (quick_ways outer x.key (key_mark x.key) l p) (quick_rows outer columns rest l p)
