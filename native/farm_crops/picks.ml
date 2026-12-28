(* The items of a list by their keys, in a tree, so that no list is looked through for each key. *)
open Bigint
open Crop_spec

(* Keys below the first number of a branch are on its first side. *)
type tree = Empty | Leaf of entry | Branch of t * tree * tree [@@inductive]
let[@def] rec find (k : t) (t : tree) : entry option =
  match t with Empty -> None | Leaf e -> if e.best.key = k then Some e else None | Branch (m, a, b) -> if k < m then find k a else find k b
(* All keys are from [low] up to and without [high]. *)
let[@def] rec within (low : t) (high : t) (t : tree) : bool =
  match t with
  | Empty -> true
  | Leaf e -> low <= e.best.key && e.best.key < high
  | Branch (m, a, b) -> low < m && m < high && within low m a && within m high b

let[@def] rec put (i : t) (a : item) (low : t) (high : t) (t : tree) : tree =
  let k = a.key in
  match t with
  | Empty -> Leaf (with_item i a None)
  | Leaf e ->
    if e.best.key = k then Leaf (with_item i a (Some e))
    else if high - low <= 1Z then t
    else begin
      let m = Division.by (low + high) 2 in let old_first = e.best.key < m in
      if k < m then Branch (m, put i a low m (if old_first then t else Empty), if old_first then Empty else t)
      else Branch (m, (if old_first then t else Empty), put i a m high (if old_first then Empty else t))
    end
  | Branch (m, b, c) -> if low < m && m < high then (if k < m then Branch (m, put i a low m b, c) else Branch (m, b, put i a m high c)) else t
[@@decreases if low < high then high - low else 0Z]

let rec (put_is @ total) (k : t) (i : t) (a : item) (low : t) (high : t) (t : {t_ : tree | within low high t_ && low <= a.key && a.key < high}) :
    {o : unit | let r = put i a low high t in within low high r && find k r === (if k = a.key then Some (with_item i a (find k t)) else find k t)} =
  let r = put i a low high t in
  put_def i a low high t; within_def low high t; within_def low high r; find_def k t; find_def k r; with_item_def i a None; find_def a.key t; within_def low high Empty; find_def k Empty;
  match t with
  | Empty -> ()
  | Leaf e ->
    with_item_def i a (Some e);
    if e.best.key = a.key || high - low <= 1Z then ()
    else begin
      let m = Division.by (low + high) 2 in let old_first = e.best.key < m in
      within_def low m t; within_def m high t; within_def low m Empty; within_def m high Empty;
      if a.key < m then put_is k i a low m (if old_first then t else Empty) else put_is k i a m high (if old_first then Empty else t)
    end
  | Branch (m, b, c) -> if a.key < m then put_is k i a low m b else put_is k i a m high c
[@@decreases if low < high then high - low else 0Z]

(* {1 All items} *)

let[@def transparent] fits (k : t) : bool = 0Z <= k && k < no_key ()
let[@def] rec all_fit (l : item option list) : bool = match l with [] -> true | None :: rest -> all_fit rest | Some a :: rest -> fits a.key && all_fit rest
let[@def] rec fill (l : item option list) (i : t) : tree = match l with [] -> Empty | None :: rest -> fill rest (i + 1Z) | Some a :: rest -> let t = fill rest (i + 1Z) in put i a 0Z (no_key ()) t
let rec (fill_is @ total) (k : t) (l : {l : item option list | all_fit l}) (i : t) : {o : unit | within 0Z (no_key ()) (fill l i) && find k (fill l i) === entry_of k l i} =
  all_fit_def l; fill_def l i; entry_of_def k l i; find_def k Empty; within_def 0Z (no_key ()) Empty;
  match l with [] -> () | None :: rest -> fill_is k rest (i + 1Z) | Some a :: rest -> fill_is k rest (i + 1Z); put_is k i a 0Z (no_key ()) (fill rest (i + 1Z))

(* {1 Marks} *)

(* How many items have a key does not depend on where the places begin. *)
let rec (many_same @ total) (k : t) (l : item option list) (i : t) (j : t) :
    {o : unit | match entry_of k l i, entry_of k l j with None, None -> true | Some e, Some f -> e.many = f.many && e.best === f.best && e.place - i = f.place - j | _ -> false} =
  entry_of_def k l i; entry_of_def k l j;
  match l with [] -> () | None :: rest -> many_same k rest (i + 1Z) (j + 1Z) | Some a :: rest -> many_same k rest (i + 1Z) (j + 1Z); with_item_def i a (entry_of k rest (i + 1Z)); with_item_def j a (entry_of k rest (j + 1Z))

(* The tree of all items from [i] on, and how many keys come more than once. *)
type filled = { tree : tree; twice : t }
let rec (fill_all @ total) (l : {l : item option list | all_fit l}) (i : t) : {r : filled | r.tree === fill l i && r.twice = with_more l} =
  ghost_ (all_fit_def l; fill_def l i; with_more_def l);
  match l with
  | [] -> { tree = Empty; twice = 0Z }
  | None :: rest -> fill_all rest (i + 1Z)
  | Some a :: rest ->
    let r = fill_all rest (i + 1Z) in
    ghost_ (fill_is a.key rest (i + 1Z); many_same a.key rest (i + 1Z) 1Z);
    { tree = put i a 0Z (no_key ()) r.tree; twice = r.twice + (match find a.key r.tree with None -> 0Z | Some e -> if e.many = 1Z then 1Z else 0Z) }
let rec (all_marks @ total) (whole : {l : item option list | all_fit l}) (t : {t_ : tree | t_ === fill whole 1Z}) (l : item option list) (i : t) (more : t list) : {r : t list | r === before (marks whole l i) more} =
  ghost_ (marks_def whole l i; before_def (marks whole l i) more);
  match l with
  | [] -> more
  | None :: rest -> let r = all_marks whole t rest (i + 1Z) more in 0Z :: r
  | Some a :: rest -> ghost_ (fill_is a.key whole 1Z); let r = all_marks whole t rest (i + 1Z) more in (match find a.key t with None -> 0Z | Some e -> if e.place = i then 1Z else 0Z) :: r

(* {1 Lines in the order of their keys} *)

let (quick_line @ total) (k : t) (e : entry) (later : t list) : {r : t list | r === line k e later} =
  ghost_ (line_def k e later); let more = before e.best.says (e.many :: later) in Division.by k 10_000 :: Division.rest_by k 10_000 :: e.place :: more
let[@def] rec in_order (t : tree) (later : t list) : t list = match t with Empty -> later | Leaf e -> line e.best.key e later | Branch (_, a, b) -> in_order a (in_order b later)
let rec (lines_join @ total) (l : item option list) (k : t) (m : {m : t | k <= m}) (stop : {s : t | m <= s}) (later : t list) : {o : unit | lines l k stop later === lines l k m (lines l m stop later)} =
  lines_def l k stop later; lines_def l k m (lines l m stop later); if k < m then lines_join l (k + 1Z) m stop later else ()
[@@decreases m - k]
let rec (no_lines @ total) (l : item option list) (k : t) (stop : t) (later : t list) (none : ((j : {j : t | k <= j && j < stop}) -> {o : unit | entry_of j l 1Z === None}) @ total) : {o : unit | lines l k stop later === later} =
  lines_def l k stop later; if k < stop then begin none k; no_lines l (k + 1Z) stop later (fun j -> none j) end else ()
[@@decreases if k < stop then stop - k else 0Z]
let rec (in_order_is @ total) (l : item option list) (low : t) (high : {h : t | low <= h}) (t : {t_ : tree | within low high t_}) (later : t list)
    (same : ((j : {j : t | low <= j && j < high}) -> {o : unit | entry_of j l 1Z === find j t}) @ total) : {o : unit | in_order t later === lines l low high later} =
  within_def low high t; in_order_def t later;
  match t with
  | Empty -> no_lines l low high later (fun j -> same j; find_def j t)
  | Leaf e ->
    let k = e.best.key in lines_join l low k high later; lines_def l k high later; same k; find_def k t;
    no_lines l (k + 1Z) high later (fun j -> same j; find_def j t); no_lines l low k (lines l k high later) (fun j -> same j; find_def j t)
  | Branch (m, a, b) ->
    in_order_is l m high b later (fun j -> same j; find_def j t); in_order_is l low m a (in_order b later) (fun j -> same j; find_def j t); lines_join l low m high later
let rec (quick_order @ total) (t : tree) (later : t list) : {r : t list | r === in_order t later} =
  ghost_ (in_order_def t later); match t with Empty -> later | Leaf e -> quick_line e.best.key e later | Branch (_, a, b) -> let more = quick_order b later in quick_order a more
let (all_lines @ total) (l : {l : item option list | all_fit l}) : {r : t list | r === lines l 0Z (no_key ()) []} =
  let t = fill l 1Z in ghost_ (no_key_def (); fill_is 0Z l 1Z; in_order_is l 0Z (no_key ()) t [] (fun j -> fill_is j l 1Z)); quick_order t []
