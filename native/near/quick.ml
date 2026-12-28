(* The two parts of an answer that look up numbers of a map, without walking to each of them from the beginning of its list. *)
open Bigint
open Shape_spec
open Rule_spec
open Question_spec

(* {1 A list as a tree}  To find number [i] of it in as many steps as its length has binary digits. *)

type tree = Leaf | One of t | Two of t * tree * tree   (* how many are on the left, and both halves *)
[@@inductive]

let[@def] rec joined (l : t list) (m : t list) : t list = match l with [] -> m | v :: rest -> v :: joined rest m
let[@def] rec flat_tree (r : tree) : t list @ ghost = ghost_ (match r with Leaf -> [] | One v -> [ v ] | Two (_, a, b) -> joined (flat_tree a) (flat_tree b))
let[@def] rec is_tree (r : tree) : bool @ ghost = ghost_ (match r with Leaf | One _ -> true | Two (n, a, b) -> n = length (flat_tree a) && is_tree a && is_tree b)

let rec (joined_more @ total) (a : t list) (b : t list) (c : t list) : {u : unit | joined (joined a b) c === joined a (joined b c)} =
  joined_def a b; joined_def a (joined b c); joined_def (joined a b) c; match a with [] -> () | _ :: rest -> joined_more rest b c
let rec (length_up @ total) (l : t list) : {u : unit | 0Z <= length l} = length_def l; match l with [] -> () | _ :: rest -> length_up rest
let rec (length_joined @ total) (a : t list) (b : t list) : {u : unit | length (joined a b) = length a + length b} =
  joined_def a b; length_def (joined a b); length_def a; match a with [] -> () | _ :: rest -> length_joined rest b
let rec (nth_joined @ total) (a : t list) (b : t list) (i : t) : {u : unit | nth (joined a b) i === (if 0Z <= i && i < length a then nth a i else if i < 0Z then nth (joined a b) 0Z else nth b (i - length a))} =
  joined_def a b; nth_def (joined a b) i; nth_def (joined a b) 0Z; nth_def a i; length_def a; length_up a;
  match a with [] -> () | _ :: rest -> length_up rest; if i <= 0Z then () else nth_joined rest b (i - 1Z)
let rec (nth_outside @ total) (l : t list) (i : {i : t | length l <= i}) : {u : unit | nth l i === None} =
  nth_def l i; length_def l; match l with [] -> () | _ :: rest -> length_up rest; nth_outside rest (i - 1Z)

let rec (find @ total) (r : {r : tree | is_tree r}) (i : {i : t | 0Z <= i}) : {v : t option | v === nth (flat_tree r) i} =
  ghost_ (is_tree_def r; flat_tree_def r);
  match r with
  | Leaf -> ghost_ (nth_def [] i); None
  | One v -> ghost_ (nth_def [ v ] i; nth_def [] (i - 1Z)); if i <= 0Z then Some v else None
  | Two (n, a, b) -> ghost_ (nth_joined (flat_tree a) (flat_tree b) i); if i < n then find a i else find b (i - n)

(* The first [n] numbers of [l] as a tree, and those after them. *)
type built = { tree : tree; count : t; after : t list }
let rec (build @ total) (n : t) (l : t list) : {b : built | is_tree b.tree && joined (flat_tree b.tree) b.after === l && b.count = length (flat_tree b.tree) && (n <= b.count || b.after === [])} =
  ghost_ (joined_def [] l; flat_tree_def Leaf; is_tree_def Leaf; length_def []);
  if n <= 0Z then { tree = Leaf; count = 0Z; after = l }
  else if n <= 1Z then
    (match l with
     | [] -> { tree = Leaf; count = 0Z; after = l }
     | v :: rest -> ghost_ (flat_tree_def (One v); is_tree_def (One v); joined_def [ v ] rest; joined_def [] rest; length_def [ v ]); { tree = One v; count = 1Z; after = rest })
  else begin
    let half = n / 2Z in
    let a = build half l in let b = build (n - half) a.after in
    let r = Two (a.count, a.tree, b.tree) in
    ghost_ (flat_tree_def r; is_tree_def r; joined_more (flat_tree a.tree) (flat_tree b.tree) b.after; length_joined (flat_tree a.tree) (flat_tree b.tree); joined_def (flat_tree b.tree) b.after);
    { tree = r; count = a.count + b.count; after = b.after }
  end
[@@decreases if n < 0Z then 0Z else n]

let rec (count @ total) (l : t list) (n : t) : {m : t | m = n + length l} = ghost_ (length_def l); match l with [] -> n | _ :: rest -> count rest (n + 1Z)
let rec (nothing_after @ total) (a : t list) (b : {b : t list | length (joined a b) <= length a}) : {u : unit | joined a b === a} =
  joined_def a b; length_def (joined a b); length_def a; length_def b; match a with [] -> (match b with [] -> () | _ :: rest -> length_up rest) | _ :: rest -> nothing_after rest b
let (tree_of @ total) (l : t list) : {r : tree | is_tree r && flat_tree r === l} =
  let b = build (count l 0Z) l in
  ghost_ (length_joined (flat_tree b.tree) b.after; length_up b.after; length_def []; nothing_after (flat_tree b.tree) b.after); b.tree

(* {1 Section 5 with trees} *)

let (at_tree @ total) (m : map) (r : {r : tree | is_tree r && flat_tree r === m.values}) (p : corner) : {v : t option | v === at_point m p} =
  ghost_ (at_point_def m p; place_of_def m p);
  match place_of m p with None -> None | Some i -> if 0Z <= i then find r i else at_point m p

let rec (fine @ total) (small : grid) (m : map) (r : {r : tree | is_tree r && flat_tree r === m.values}) (l : pixel list) (best : t option) : {v : t option | v === largest_fine small m l best} =
  ghost_ (largest_fine_def small m l best);
  match l with [] -> best | p :: rest -> fine small m r rest (match at_tree m r (middle small p.row p.col) with None -> best | Some v -> larger m v best)

let (largest @ total) (f : fineness) (small : grid) (m : map) (r : {r : tree | is_tree r && flat_tree r === m.values}) (b : body) : {v : t option | v === largest_of f small m b} =
  ghost_ (largest_of_def f small m b);
  match f, b with Fine, Pixels l -> fine small m r l None | _ -> largest_coarse (doubled (drawn small b)) m 0Z 0Z m.values None

let rec (entries @ total) (u : t) (f : fineness) (small : grid) (orders : map) (catchments : map) (r : {r : tree | is_tree r && flat_tree r === orders.values}) (s : {r : tree | is_tree r && flat_tree r === catchments.values})
    (bodies : body list) : {l : t list | l === largest_entries u f small orders catchments bodies} =
  ghost_ (largest_entries_def u f small orders catchments bodies);
  match bodies with
  | [] -> []
  | b :: rest ->
    let onto = entries u f small orders catchments r s rest in
    ghost_ (largest_entry_def u f small orders catchments b onto);
    let w = largest_fault u small f b in
    if w <> 0Z then w :: -1Z :: -1Z :: -1Z :: onto
    else let n = largest f small orders r b in let c = largest f small catchments s b in 0Z :: or_missing n :: or_missing c :: fits n c :: onto

(* {1 Section 8 in one walk over the maps} *)

(* The numbers of all maps from pixel [i] on. *)
let[@def] rec from (l : t list) (i : t) : t list = if i <= 0Z then l else match l with [] -> [] | _ :: rest -> from rest (i - 1Z)
[@@decreases if i < 0Z then 0Z else i]
let[@def] rec all_from (maps : codes list) (i : t) : t list list = match maps with [] -> [] | m :: rest -> from m.codes i :: all_from rest i

let rec (from_nth @ total) (l : t list) (i : {i : t | 0Z <= i}) :
    {u : unit | nth l i === (match from l i with [] -> None | v :: _ -> Some v) && from l (i + 1Z) === (match from l i with [] -> [] | _ :: rest -> rest)} =
  nth_def l i; from_def l i; from_def l (i + 1Z);
  match l with [] -> () | _ :: rest -> from_def rest 0Z; if i <= 0Z then () else from_nth rest (i - 1Z)

(* How many of the lists begin with water, and what is left of the lists. *)
type fronts = { wet_here : t; later : t list list }
let rec (step @ total) (maps : codes list @ ghost) (i : {i : t | 0Z <= i} @ ghost) (l : {l : t list list | l === all_from maps i}) :
    {f : fronts | f.wet_here = wet_maps maps i && f.later === all_from maps (i + 1Z)} =
  ghost_ (wet_maps_def maps i; all_from_def maps i; all_from_def maps (i + 1Z));
  match l with
  | [] -> { wet_here = 0Z; later = [] }
  | m :: rest ->
    let more = ghost_ (match maps with [] -> [] | _ :: more -> more) in
    ghost_ (match maps with [] -> () | c :: _ -> from_nth c.codes i);
    let f = step more i rest in
    (match m with
     | [] -> { wet_here = f.wet_here; later = [] :: f.later }
     | v :: after -> { wet_here = (if is_water v then f.wet_here + 1Z else f.wet_here); later = after :: f.later })

let rec (walk @ total) (k : scales) (g : grid) (u : t) (p : corner) (limit : t) (need : t) (maps : codes list @ ghost) (rows : t) (cols : t) (r : t) (c : t) (l : {l : t list list | r < 0Z || rows <= r || c < 0Z || cols <= c || l === all_from maps (r * cols + c)}) (best : water option) :
    {w : water option | w === water_from k g u p limit need maps rows cols r c best} =
  ghost_ (water_from_def k g u p limit need maps rows cols r c best);
  if r < 0Z || rows <= r || c < 0Z || cols <= c then best
  else begin
    let i = ghost_ (r * cols + c) in
    ghost_ (wet_def need maps i);
    let f = step maps i l in
    let best = if need <= f.wet_here then (let d = to_middle k g p r c in if in_reach limit u d && nearer best d then Some { w_row = r; w_col = c; w_away = d } else best) else best in
    if c + 1Z < cols then walk k g u p limit need maps rows cols r (c + 1Z) f.later best else walk k g u p limit need maps rows cols (r + 1Z) 0Z f.later best
  end
[@@decreases if r < 0Z || rows <= r || c < 0Z || cols <= c then 0Z else (rows - r) * cols - c]

let rec (all_codes @ total) (maps : codes list) : {l : t list list | l === all_from maps 0Z} =
  ghost_ (all_from_def maps 0Z); match maps with [] -> [] | m :: rest -> ghost_ (from_def m.codes 0Z); m.codes :: all_codes rest

let (nearest @ total) (k : scales) (g : grid) (u : t) (p : corner) (limit : t) (need : t) (maps : codes list) : {f : found | f === nearest_water k g u p limit need maps} =
  ghost_ (nearest_water_def k g u p limit need maps);
  let size = size_of maps in let q = own_pixel g p in
  if on_map size q && wet need maps (q.row * size.col + q.col) then Here q
  else match walk k g u p limit need (ghost_ maps) size.row size.col 0Z 0Z (all_codes maps) None with Some w -> Near w | None -> None_near

(* {1 The whole reply} *)

let (answer @ total) (q : question) : {l : t list | l === Question_spec.answer q} =
  ghost_ (Question_spec.answer_def q);
  match q with
  | Largest q -> entries q.l_unit q.fineness q.small q.orders q.catchments (tree_of q.orders.values) (tree_of q.catchments.values) q.l_bodies
  | Water q ->
    let k = scales q.w_unit q.w_point.y in
    water_numbers q.w_unit q.w_grid q.w_point (reaches k q.w_grid q.w_unit q.w_point q.w_limit (size_of q.maps)) k.sure (nearest k q.w_grid q.w_unit q.w_point q.w_limit q.need q.maps)
  | _ -> Question_spec.answer q

let (reply @ total) (l : t list option) : {r : t list | r === Question_spec.reply l} =
  ghost_ (reply_def l);
  match l with None -> [ 1Z ] | Some l -> (match read l with None -> [ 2Z ] | Some q -> let w = fault q in if w <> 0Z then [ w ] else 0Z :: answer q)
