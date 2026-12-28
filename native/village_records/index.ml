(* The answer to a question without a search of a whole table for each village, watershed and group: each is answered from its own lines, which a tree gives. *)
open Bigint
open Cell_spec
open Rule_spec
open Question_spec
open Tree

(* {1 What a layer has for one number} *)

type indexed = Without | Kept of index
let[@def] indexed (layer : layer) : indexed = match layer with Absent -> Without | Lines l -> Kept (index l)
(* The lines of one key alone, as a layer. *)
let[@def] own_lines (i : indexed) (key : t) : layer = match i with Without -> Absent | Kept i -> Lines (lines_at i key)
let rec (found_told @ total) (key : t) (j : t) (l : line list) : {u : unit | found key j (those key l) === found key j l} =
  those_def key l; found_def key j l; found_def key j (those key l); match l with [] -> () | _ :: rest -> found_told key j rest
let (cell_told @ total) (layer : layer) (key : t) (j : t) : {u : unit | cell (own_lines (indexed layer) key) key j === cell layer key j} =
  indexed_def layer; own_lines_def (indexed layer) key; cell_def layer key j; cell_def (own_lines (indexed layer) key) key j; match layer with Absent -> () | Lines l -> index_told l key; found_told key j l
let rec (has_told @ total) (key : t) (l : line list) : {u : unit | has_line key (those key l) === has_line key l && has_line key l === (match those key l with [] -> false | _ -> true)} =
  those_def key l; has_line_def key l; has_line_def key (those key l); match l with [] -> () | _ :: rest -> has_told key rest

(* {1 The cells of a number}  The lines of a number are read once, field by field: what is left of each line stands in a list. *)

let[@def] rec from_field (l : t list) (j : t) : t list = if j <= 0Z then l else match l with [] -> [] | _ :: rest -> from_field rest (j - 1Z)
let rec (field_from @ total) (l : t list) (j : {j : t | 0Z <= j}) :
    {u : unit | match from_field l j with [] -> field l j = m () && from_field l (j + 1Z) === [] | v :: rest -> field l j = v && from_field l (j + 1Z) === rest} =
  from_field_def l j; from_field_def l (j + 1Z); field_def l j; match l with [] -> () | _ :: rest -> if j = 0Z then from_field_def rest 0Z else field_from rest (j - 1Z)
(* What the lines with the key have from field [j] on; its first field; and the rest. *)
let[@def] rec left_of (key : t) (j : t) (l : line list) : t list list = match l with [] -> [] | x :: rest -> if x.key = key then from_field x.fields j :: left_of key j rest else left_of key j rest
let[@def] rec heads (c : t list list) : t list = match c with [] -> [] | l :: rest -> (match l with [] -> m () | v :: _ -> v) :: heads rest
let[@def] rec tails (c : t list list) : t list list = match c with [] -> [] | l :: rest -> (match l with [] -> [] | _ :: r -> r) :: tails rest
let rec (left_told @ total) (key : t) (j : {j : t | 0Z <= j}) (l : line list) : {u : unit | heads (left_of key j l) === found key j l && tails (left_of key j l) === left_of key (j + 1Z) l} =
  left_of_def key j l; left_of_def key (j + 1Z) l; found_def key j l; heads_def (left_of key j l); tails_def (left_of key j l);
  match l with [] -> () | x :: rest -> field_from x.fields j; left_told key j rest
let rec (cells_quick @ total) (l : line list @ ghost) (key : {k : t | 1Z <= k} @ ghost) (j : {j : t | 0Z <= j}) (n : t) (c : {c : t list list | c === left_of key j l}) : {r : figure list | r === row (Lines l) key j n} =
  ghost_ (row_def (Lines l) key j n; left_told key j l; cell_def (Lines l) key j);
  if j < n then begin
    let more = cells_quick (ghost_ l) (ghost_ key) (j + 1Z) n (tails c) in
    (match heads c with [] -> missing 2Z | v :: rest -> if not (all_same v rest) then missing 3Z else if v = m () then missing 4Z else known v) :: more end
  else []
[@@decreases if j < n then n - j else 0Z]

(* {1 Two lines for each number}  Many rows can have one number, and it many lines. Its lines are compared once: the first stays, and a second has in each
   field the first value that differs from it, or the same value when none does. So the two have the cells of all. *)

let[@def] rec odd_one (v : t) (l : t list) : t = match l with [] -> v | w :: rest -> if w = v then odd_one v rest else w
let rec (odd_told @ total) (v : t) (l : t list) : {u : unit | all_same v l === (odd_one v l = v)} = all_same_def v l; odd_one_def v l; match l with [] -> () | _ :: rest -> odd_told v rest
let[@def] differing (l : t list) : t = match l with [] -> m () | v :: rest -> odd_one v rest
let[@def] rec seconds (c : t list list) (n : t) : t list = if n <= 0Z then [] else differing (heads c) :: seconds (tails c) (n - 1Z)
[@@decreases if n < 0Z then 0Z else n]
let rec (seconds_told @ total) (key : t) (l : line list) (j : {j : t | 0Z <= j}) (n : t) (i : {i : t | 0Z <= i && i < n}) : {u : unit | field (seconds (left_of key j l) n) i = differing (found key (j + i) l)} =
  seconds_def (left_of key j l) n; left_told key j l; field_def (seconds (left_of key j l) n) i; if i = 0Z then () else seconds_told key l (j + 1Z) (n - 1Z) (i - 1Z)
[@@decreases i]
let[@def] squeeze (n : t) (key : t) (l : line list) : line list = match l with x :: _ :: _ -> [ x; { key; fields = seconds (left_of key 0Z l) n; odd = false } ] | _ -> l
let[@def] rec all_key (key : t) (l : line list) : bool = match l with [] -> true | x :: rest -> x.key = key && all_key key rest
let rec (those_key @ total) (key : t) (l : line list) : {u : unit | all_key key (those key l)} = those_def key l; all_key_def key (those key l); match l with [] -> () | _ :: rest -> those_key key rest
let (squeeze_key @ total) (n : t) (key : t) (l : {l : line list | all_key key l}) : {u : unit | all_key key (squeeze n key l) && has_line key (squeeze n key l) === has_line key l} =
  squeeze_def n key l; all_key_def key l; all_key_def key (squeeze n key l); has_line_def key l; has_line_def key (squeeze n key l);
  match l with x :: _ :: _ -> let y = { key; fields = seconds (left_of key 0Z l) n; odd = false } in all_key_def key [ y ]; all_key_def key [] | _ -> ()
let (squeeze_cell @ total) (n : t) (key : t) (l : {l : line list | all_key key l}) (j : {j : t | 0Z <= j && j < n}) : {u : unit | cell (Lines (squeeze n key l)) key j === cell (Lines l) key j} =
  squeeze_def n key l; all_key_def key l;
  match l with
  | x :: _ :: _ ->
    let y = { key; fields = seconds (left_of key 0Z l) n; odd = false } in let v = field x.fields j in let w = field y.fields j in
    cell_def (Lines l) key j; cell_def (Lines [ x; y ]) key j; seconds_told key l 0Z n j; found_def key j l; found_def key j [ x; y ]; found_def key j [ y ]; found_def key j [];
    differing_def (found key j l); (match found key j l with [] -> () | _ :: rest -> odd_told v rest); all_same_def v [ w ]; all_same_def v []
  | _ -> ()

(* The number has a line. *)
let[@def] member (i : index) (v : t) : bool = match lines_at i v with [] -> false | _ -> true
let[@def] rec keep_all (l : line list) (i : index) : index = match l with [] -> i | x :: rest -> keep x (keep_all rest i)
(* [i] has all lines of the layer. Each number of [l] gets its two lines, or one, when it is met first. *)
let[@def] rec squeezed (n : t) (i : index) (l : line list) : index =
  match l with [] -> index [] | x :: rest -> let r = squeezed n i rest in if member r x.key then r else keep_all (squeeze n x.key (lines_at i x.key)) r
let (keep_told @ total) (x : line) (i : index) (key : t) : {u : unit | lines_at (keep x i) key === (if x.key = key then x :: lines_at i key else lines_at i key)} =
  keep_def x i; lines_at_def i key; lines_at_def (keep x i) key; places x.key key; places key x.key; places key key; places x.key x.key; those_def key (x :: i.large);
  let n = place_of x.key in let k = place_of key in if Stdlib.(n = 0 || k = 0) then () else grow_told i.small n x k
let rec (keep_all_told @ total) (k : t) (l : {l : line list | all_key k l}) (i : index) (key : t) :
    {u : unit | if key = k then (match lines_at i key with [] -> lines_at (keep_all l i) key === l | _ -> true) else lines_at (keep_all l i) key === lines_at i key} =
  all_key_def k l; keep_all_def l i; match l with [] -> () | x :: rest -> keep_all_told k rest i key; keep_told x (keep_all rest i) key
let rec (squeezed_told @ total) (n : t) (all : line list) (l : line list) (key : t) :
    {u : unit | lines_at (squeezed n (index all) l) key === (if has_line key l then squeeze n key (those key all) else [])} =
  squeezed_def n (index all) l; has_line_def key l;
  match l with
  | [] -> index_told [] key; those_def key []
  | x :: rest ->
    let k = x.key in let r = squeezed n (index all) rest in
    squeezed_told n all rest key; squeezed_told n all rest k; member_def r k; index_told all k; those_key k all; squeeze_key n k (those k all); keep_all_told k (squeeze n k (those k all)) r key
let[@def] compact (n : t) (layer : layer) : indexed = match layer with Absent -> Without | Lines l -> Kept (squeezed n (index l) l)
let (compact_told @ total) (n : t) (layer : layer) (key : t) (j : {j : t | 0Z <= j && j < n}) : {u : unit | cell (own_lines (compact n layer) key) key j === cell layer key j} =
  compact_def n layer; own_lines_def (compact n layer) key; cell_told layer key j; indexed_def layer; own_lines_def (indexed layer) key;
  match layer with
  | Absent -> ()
  | Lines l -> squeezed_told n l l key; index_told l key; has_told key l; those_key key l; squeeze_cell n key (those key l) j; squeeze_def n key []
let (compact_state @ total) (n : t) (layer : layer) (key : t) : {u : unit | state (own_lines (compact n layer) key) key = state layer key} =
  compact_def n layer; own_lines_def (compact n layer) key; state_def layer key; state_def (own_lines (compact n layer) key) key;
  match layer with Absent -> () | Lines l -> squeezed_told n l l key; has_told key l; those_key key l; squeeze_key n key (those key l); has_line_def key []
let rec (compact_row @ total) (all : t) (layer : layer) (key : t) (j : {j : t | 0Z <= j}) (n : {n : t | n <= all}) : {u : unit | row (own_lines (compact all layer) key) key j n === row layer key j n} =
  row_def layer key j n; row_def (own_lines (compact all layer) key) key j n; if j < n then begin compact_told all layer key j; compact_row all layer key (j + 1Z) n end else ()
[@@decreases if j < n then n - j else 0Z]

let (look_quick @ total) (n : t) (layer : layer @ ghost) (i : {i : indexed | i === compact n layer}) (key : t) : {r : look | r === look layer n key} =
  let own = own_lines i key in
  ghost_ (look_def layer n key; compact_state n layer key; compact_row n layer key 0Z n);
  let cells = (match own with Lines l when 1Z <= key -> cells_quick (ghost_ l) (ghost_ key) 0Z n (left_of key 0Z l) | _ -> row own key 0Z n) in
  { key_ = key; state_ = state own key; cells }
let rec (looks_quick @ total) (n : t) (layer : layer @ ghost) (i : {i : indexed | i === compact n layer}) (keys : t list) : {r : look list | r === looks layer n keys} =
  ghost_ (looks_def layer n keys); match keys with [] -> [] | key :: rest -> let x = look_quick n (ghost_ layer) i key in let more = looks_quick n (ghost_ layer) i rest in x :: more

(* {1 Sets of numbers} *)

let[@def] bare_line (v : t) : line = { key = v; fields = []; odd = false }
let[@def] rec bare_lines (l : t list) : line list = match l with [] -> [] | v :: rest -> bare_line v :: bare_lines rest
let rec (those_in @ total) (l : t list) (v : t) : {u : unit | is_in v l === (match those v (bare_lines l) with [] -> false | _ -> true)} =
  bare_lines_def l; is_in_def v l; those_def v (bare_lines l); match l with [] -> () | w :: rest -> bare_line_def w; those_in rest v
let (member_told @ total) (l : t list) (v : t) : {u : unit | member (index (bare_lines l)) v === is_in v l} = member_def (index (bare_lines l)) v; index_told (bare_lines l) v; those_in l v

(* {1 Section 3} *)

let[@def] rec numbers_in (l : look list) : t list = match l with [] -> [] | x :: rest -> x.key_ :: numbers_in rest
let rec (comes_told @ total) (v : t) (l : look list) : {u : unit | comes v l === is_in v (numbers_in l)} = comes_def v l; numbers_in_def l; is_in_def v (numbers_in l); match l with [] -> () | _ :: rest -> comes_told v rest
type counted = { n : t; set : index }
let rec (villages_quick @ total) (only : bool) (l : look list) : {r : counted | r.n = villages only l && r.set === index (bare_lines (numbers_in l))} =
  ghost_ (villages_def only l; numbers_in_def l; bare_lines_def (numbers_in l); index_def (bare_lines (numbers_in l)));
  match l with
  | [] -> { n = 0Z; set = index [] }
  | x :: rest ->
    let r = villages_quick only rest in ghost_ (comes_told x.key_ rest; member_told (numbers_in rest) x.key_);
    { n = one_if (1Z <= x.key_ && (not only || x.state_ = 0Z) && not (member r.set x.key_)) + r.n; set = keep (bare_line x.key_) r.set }
let rec (unused_quick @ total) (rows : look list @ ghost) (i : {i : index | i === index (bare_lines (numbers_in rows))}) (l : line list) : {r : counted | r.n = unused rows l && r.set === index l} =
  ghost_ (unused_def rows l; index_def l);
  match l with
  | [] -> { n = 0Z; set = index [] }
  | x :: rest ->
    let r = unused_quick (ghost_ rows) i rest in ghost_ (index_told rest x.key; has_told x.key rest; member_def r.set x.key; comes_told x.key rows; member_told (numbers_in rows) x.key);
    { n = one_if (not (member r.set x.key) && not (member i x.key)) + r.n; set = keep x r.set }
let (matching_quick @ total) (records : layer) (l : look list) : {r : t list | r === matching records l} =
  ghost_ (matching_def records l);
  let there = (match records with Absent -> false | Lines _ -> true) in
  let all = villages_quick false l in let some = villages_quick true l in let m = matched l in let n = rows l in
  let more = unused_quick (ghost_ l) all.set (match records with Absent -> [] | Lines r -> r) in ghost_ (unused_def l []);
  n :: unnumbered l :: m :: put (coverage there m n) (all.n :: some.n :: put (coverage there some.n all.n) (more.n :: row_values l))

(* {1 Section 6} *)

(* The rows once more, with the group as the key. *)
let[@def] turned (x : line) : line = { key = group_of x; fields = [ x.key ]; odd = false }
let[@def] rec by_group (l : line list) : line list = match l with [] -> [] | x :: rest -> turned x :: by_group rest
let[@def] rec first_fields (l : line list) : t list = match l with [] -> [] | x :: rest -> field x.fields 0Z :: first_fields rest
let rec (villages_told @ total) (g : t) (l : line list) : {u : unit | villages_of g l === first_fields (those g (by_group l))} =
  villages_of_def g l; by_group_def l; those_def g (by_group l); first_fields_def (those g (by_group l)); match l with [] -> () | x :: rest -> turned_def x; field_def [ x.key ] 0Z; villages_told g rest
let rec (places_quick @ total) (each : t) (seen : t list @ ghost) (i : {i : index | i === index (bare_lines seen)}) (l : t list) : {r : t list | r === places_of each seen l} =
  ghost_ (places_of_def each seen l);
  match l with
  | [] -> []
  | v :: rest ->
    ghost_ (member_told seen v; bare_lines_def (v :: seen); index_def (bare_lines (v :: seen)));
    if each <> 1Z && 1Z <= v && member i v then places_quick each (ghost_ seen) i rest
    else let more = places_quick each (ghost_ (v :: seen)) (keep (bare_line v) i) rest in v :: more
let rec (groups_quick @ total) (each : t) (gaps : t) (weigh : t) (lines : line list @ ghost) (rows : {i : index | i === index (by_group lines)}) (records : layer @ ghost) (i : {i : indexed | i === compact 4Z records}) (l : t list) :
    {r : t list | r === groups each gaps weigh lines records l} =
  ghost_ (groups_def each gaps weigh lines records l);
  match l with
  | [] -> []
  | g :: rest ->
    let more = groups_quick each gaps weigh (ghost_ lines) rows (ghost_ records) i rest in
    ghost_ (group_def each gaps weigh lines records g more; villages_told g lines; index_told (by_group lines) g; bare_lines_def []);
    let v = first_fields (lines_at rows g) in
    group_numbers gaps weigh g (length v) (looks_quick 4Z (ghost_ records) i (places_quick each (ghost_ []) (index []) v)) more

(* {1 Section 7} *)

let rec (sheds_quick @ total) (areas : layer @ ghost) (terrain : layer @ ghost) (a : {i : indexed | i === indexed areas}) (b : {i : indexed | i === indexed terrain}) (w : t) (last : t) : {r : shed list | r === sheds areas terrain w last} =
  ghost_ (sheds_def areas terrain w last);
  if w <= last then begin
    let x = own_lines a w in let y = own_lines b w in ghost_ (cell_told areas w 0Z; cell_told areas w 1Z; cell_told terrain w 0Z);
    let more = sheds_quick (ghost_ areas) (ghost_ terrain) a b (w + 1Z) last in { own = cell x w 0Z; shape = cell x w 1Z; label = cell y w 0Z } :: more end
  else []
[@@decreases if w <= last then last - w + 1Z else 0Z]

(* {1 The answer} *)

let (quick_answer @ total) (q : question) : {r : t list | r === answer q} =
  ghost_ (answer_def q);
  let k = q.kind in let one = lines_in q.one in
  if k = 3Z then matching_quick q.two (looks_quick q.a (ghost_ q.two) (compact q.a q.two) (keys_of one))
  else if k = 4Z then herds q.a (looks_quick 10Z (ghost_ q.two) (compact 10Z q.two) (keys_of one))
  else if k = 6Z then groups_quick q.a q.b q.c (ghost_ one) (index (by_group one)) (ghost_ q.two) (compact 4Z q.two) (Sort.quick (groups_in one))
  else if k = 7Z then (let l = sheds_quick (ghost_ q.one) (ghost_ q.two) (indexed q.one) (indexed q.two) 1Z q.a in labelled q.b q.c (some_own l) l)
  else answer q
let (quick_reply @ total) (l : word list) : {r : t list | r === reply l} =
  ghost_ (reply_def l);
  match read l with None -> [ 2Z ] | Some q -> let why = refusal q in if why <> 0Z then [ why ] else 0Z :: quick_answer q
