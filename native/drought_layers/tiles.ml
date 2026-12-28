(* A map from tiles in less time: the values of a tile and the mask are kept as trees, the tile of a pixel is looked for once for a run of pixels, and
   for a tile that is not there only its own part of the mask is read. *)
open Bigint
open Geometry_spec
open Map_spec
open Layers

(* {1 A list as a tree}  The last number of a node is how many numbers stand on the left. *)

type tree = Leaf | Node of tree * t * tree * t [@@inductive]
let[@def] rec flat (k : tree) : t list = match k with Leaf -> [] | Node (left, value, right, _) -> append (flat left) (value :: flat right)
let[@def] rec counted (k : tree) : bool = match k with Leaf -> true | Node (left, _, right, before) -> before = length (flat left) && counted left && counted right
let rec (length_0 @ total) (l : t list) : {u : unit | 0Z <= length l} = length_def l; match l with [] -> () | _ :: rest -> length_0 rest
let rec (append_nth @ total) (a : t list) (b : t list) (i : {i : t | 0Z <= i}) : {u : unit | nth (append a b) i = (if i < length a then nth a i else nth b (i - length a)) && length (append a b) = length a + length b} =
  append_def a b; length_def a; length_def (append a b); nth_def a i; nth_def (append a b) i;
  match a with [] -> length_0 b | _ :: rest -> length_0 rest; if i = 0Z then append_nth rest b 0Z else append_nth rest b (i - 1Z)
let rec (append_one @ total) (a : t list) (v : t) (b : t list) (c : t list) : {u : unit | append (append a (v :: b)) c === append a (v :: append b c)} =
  append_def a (v :: b); append_def a (v :: append b c); append_def (append a (v :: b)) c; append_def (v :: b) c; match a with [] -> () | _ :: rest -> append_one rest v b c
let rec (look_in @ total) (k : {k : tree | counted k}) (i : {i : t | 0Z <= i}) : {v : t | v = nth (flat k) i} =
  ghost_ (counted_def k; flat_def k);
  match k with
  | Leaf -> ghost_ (nth_def [] i); 0Z
  | Node (left, value, right, before) ->
    ghost_ (append_nth (flat left) (value :: flat right) i; length_0 (flat left); nth_def (value :: flat right) (i - before));
    if i < before then look_in left i else if i = before then value else look_in right (i - before - 1Z)

type grown = { tree : tree; many : t; more : t list }
let[@def transparent] is_grown (g : grown) (l : t list) : bool @ ghost = ghost_ (counted g.tree && g.many = length (flat g.tree) && append (flat g.tree) g.more === l)
(* A tree of the first [n] numbers, or of fewer when there are not so many. *)
let rec (grow @ total) (n : t) (l : t list) : {g : grown | is_grown g l} =
  if n <= 0Z then begin ghost_ (flat_def Leaf; counted_def Leaf; append_def [] l; length_def []); { tree = Leaf; many = 0Z; more = l } end
  else begin
    let half = n / 2Z in let a = grow half l in
    match a.more with
    | [] -> a
    | v :: rest ->
      let b = grow (n - 1Z - half) rest in let k = Node (a.tree, v, b.tree, a.many) in
      ghost_ (flat_def k; counted_def k; append_one (flat a.tree) v (flat b.tree) b.more; append_nth (flat a.tree) (v :: flat b.tree) 0Z; length_def (v :: flat b.tree)); { tree = k; many = a.many + 1Z + b.many; more = b.more }
  end
[@@decreases if 0Z < n then n else 0Z]
let (look @ total) (l : t list @ ghost) (g : {g : grown | is_grown g l}) (i : {i : t | 0Z <= i}) : {v : t | v = nth l i} =
  ghost_ (append_nth (flat g.tree) g.more i); if i < g.many then look_in g.tree i else begin ghost_ (length_0 (flat g.tree)); nth g.more (i - g.many) end

(* {1 Tiles} *)

type kept = { tile : tile; grown : grown }
let[@def] rec are_kept (l : kept list) (k : tile list) : bool @ ghost = ghost_ (match l, k with [], [] -> true | a :: l, b :: k -> a.tile === b && is_grown a.grown b.values && are_kept l k | _ -> false)
let rec (keep @ total) (l : tile list) : {r : kept list | are_kept r l} =
  match l with [] -> ghost_ (are_kept_def [] l); [] | k :: rest -> let a = { tile = k; grown = grow (length k.values) k.values } in let more = keep rest in ghost_ (are_kept_def (a :: more) l); a :: more
type place = Gone | There of kept
let[@def transparent] is_found (p : place) (f : found) : bool @ ghost = ghost_ (match p, f with Gone, Absent -> true | There a, Present k -> a.tile === k && is_grown a.grown k.values | _ -> false)
let rec (search @ total) (l : kept list) (k : {k : tile list | are_kept l k} @ ghost) (h : t) (v : t) : {p : place | is_found p (find k h v)} =
  ghost_ (are_kept_def l k; find_def k h v);
  match l with
  | [] -> Gone
  | a :: rest ->
    let later = search rest (ghost_ (match k with [] -> [] | _ :: k -> k)) h v in
    if a.tile.h <> h || a.tile.v <> v then later else (match later with Gone -> There a | There m -> if a.tile.made < m.tile.made then later else There a)

(* {1 The values} *)

let[@def] rec without (l : t list) (i : t) : t list = if i <= 0Z then l else match l with [] -> [] | _ :: rest -> without rest (i - 1Z)
let rec (front @ total) (l : t list) (i : {i : t | 0Z <= i}) :
    {u : unit | match without l i with [] -> nth l i = 0Z && without l (i + 1Z) === [] | v :: rest -> nth l i = v && without l (i + 1Z) === rest} =
  without_def l i; without_def l (i + 1Z); nth_def l i; match l with [] -> () | _ :: rest -> without_def rest i; if i = 0Z then without_def rest 0Z else front rest (i - 1Z)
type here = { h_ : t; v_ : t; it : place }
type fair = {p : part_of | 0Z < p.size && 0Z < p.cols_}
let (at_tile @ total) (p : fair) (mask : t list) (k : tile list) (i : {i : t | 0Z <= i}) (it : place) (row : {r : t | r = p.row0 + i / p.cols_}) (col : {c : t | c = p.col0 + i mod p.cols_ && is_found it (find k (c / p.size) (row / p.size)) && nth mask i <> 0Z}) :
    {v : t | v = value_at p mask k i} =
  ghost_ (value_at_def p mask k i; let _ : {u : unit | 0Z <= row mod p.size && 0Z <= col mod p.size} = () in Point_laws.product (row mod p.size) p.size);
  match it with Gone -> p.gap | There a -> look (ghost_ a.tile.values) a.grown ((row mod p.size) * p.size + col mod p.size)
let (next_place @ total) (p : fair) (i : {i : t | 0Z <= i}) :
    {u : unit | let c = i mod p.cols_ in if c + 1Z = p.cols_ then (i + 1Z) / p.cols_ = i / p.cols_ + 1Z && (i + 1Z) mod p.cols_ = 0Z else (i + 1Z) / p.cols_ = i / p.cols_ && (i + 1Z) mod p.cols_ = c + 1Z} = ()
let rec (paint @ total) (p : fair) (mask : t list @ ghost) (k : tile list @ ghost) (l : {l : kept list | are_kept l k}) (cur : {c : here | is_found c.it (find k c.h_ c.v_)}) (stop : {s : t | s = p.rows_ * p.cols_})
    (i : {i : t | 0Z <= i}) (row : {r : t | r = p.row0 + i / p.cols_}) (col : {c : t | c = p.col0 + i mod p.cols_}) (m : {m : t list | m === without mask i}) : {r : t list | r === picture p mask k i} =
  ghost_ (picture_def p mask k i);
  if i < stop then begin
    ghost_ (front mask i; next_place p i; value_at_def p mask k i);
    let c2 = col + 1Z in let turn = c2 = p.col0 + p.cols_ in let row2 = if turn then row + 1Z else row in let col2 = if turn then p.col0 else c2 in
    let bit = match m with [] -> 0Z | b :: _ -> b in let m2 = match m with [] -> [] | _ :: rest -> rest in
    if bit = 0Z then begin let rest = paint p mask k l cur stop (i + 1Z) row2 col2 m2 in p.gap :: rest end
    else begin
      let h = col / p.size in let v = row / p.size in
      let cur = if h = cur.h_ && v = cur.v_ then cur else { h_ = h; v_ = v; it = search l k h v } in
      let value = at_tile p (ghost_ mask) (ghost_ k) i cur.it row col in let rest = paint p mask k l cur stop (i + 1Z) row2 col2 m2 in value :: rest
    end
  end else []
[@@decreases if i < p.rows_ * p.cols_ then p.rows_ * p.cols_ - i else 0Z]

(* {1 The tiles that are missing}  [bits] is the mask as a tree. A tile is wanted when a pixel of the part in its rows and columns has mask 1. *)

let[@def] wants (p : part_of) (mask : t list) (h : t) (v : t) (i : t) : bool = nth mask i <> 0Z && (p.col0 + i mod p.cols_) / p.size = h && (p.row0 + i / p.cols_) / p.size = v
let rec (wanted_so @ total) (p : fair) (mask : t list) (h : t) (v : t) (i : t) (at : {a : t | i <= a && a < p.rows_ * p.cols_ && wants p mask h v a}) : {u : unit | wanted p mask h v i} =
  wanted_def p mask h v i; wants_def p mask h v at; if i = at then () else wanted_so p mask h v (i + 1Z) at
[@@decreases if i < p.rows_ * p.cols_ then p.rows_ * p.cols_ - i else 0Z]
let rec (wanted_at @ total) (p : fair) (mask : t list) (h : t) (v : t) (i : {i : t | wanted p mask h v i}) : {a : t | i <= a && a < p.rows_ * p.cols_ && wants p mask h v a} =
  ghost_ (wanted_def p mask h v i; wants_def p mask h v i); if nth mask i <> 0Z && (p.col0 + i mod p.cols_) / p.size = h && (p.row0 + i / p.cols_) / p.size = v then i else wanted_at p mask h v (i + 1Z)
[@@decreases if i < p.rows_ * p.cols_ then p.rows_ * p.cols_ - i else 0Z]

let[@def] rec all_0 (mask : t list) (from : t) (stop : t) : bool = stop <= from || (nth mask from = 0Z && all_0 mask (from + 1Z) stop)
[@@decreases if from < stop then stop - from else 0Z]
let rec (is_0 @ total) (mask : t list) (from : t) (stop : {s : t | all_0 mask from s}) (at : {a : t | from <= a && a < stop}) : {u : unit | nth mask at = 0Z} = all_0_def mask from stop; if at = from then () else is_0 mask (from + 1Z) stop at
[@@decreases if from < stop then stop - from else 0Z]
type seen = Nowhere | At of t
let rec (see @ total) (mask : t list @ ghost) (g : {g : grown | is_grown g mask}) (from : {i : t | 0Z <= i}) (stop : t) : {s : seen | match s with Nowhere -> all_0 mask from stop | At a -> from <= a && a < stop && nth mask a <> 0Z} =
  ghost_ (all_0_def mask from stop);
  if from < stop then (if look (ghost_ mask) g from <> 0Z then At from else see (ghost_ mask) g (from + 1Z) stop) else Nowhere
[@@decreases if from < stop then stop - from else 0Z]
(* The same in the columns [c] to [d] of the rows [a] to [b] of a mask that is [w] wide. *)
type window = { w : t; c : t; d : t }
let[@def transparent] fits_in (s : window) : bool = 0Z <= s.c && s.d <= s.w && 0Z < s.w
let[@def] rec clear (mask : t list) (s : window) (a : t) (b : t) : bool = b <= a || (all_0 mask (a * s.w + s.c) (a * s.w + s.d) && clear mask s (a + 1Z) b)
[@@decreases if a < b then b - a else 0Z]
let rec (row_clear @ total) (mask : t list) (s : window) (a : t) (b : {b : t | clear mask s a b}) (r : {r : t | a <= r && r < b}) : {u : unit | all_0 mask (r * s.w + s.c) (r * s.w + s.d)} = clear_def mask s a b; if r = a then () else row_clear mask s (a + 1Z) b r
[@@decreases if a < b then b - a else 0Z]
let rec (see_rows @ total) (mask : t list @ ghost) (g : {g : grown | is_grown g mask}) (s : {s : window | fits_in s}) (a : {a : t | 0Z <= a}) (b : t) :
    {r : seen | match r with Nowhere -> clear mask s a b | At p -> a <= p / s.w && p / s.w < b && s.c <= p mod s.w && p mod s.w < s.d && 0Z <= p && nth mask p <> 0Z} =
  ghost_ (clear_def mask s a b);
  if a < b then begin
    ghost_ (Point_laws.product a s.w);
    match see (ghost_ mask) g (a * s.w + s.c) (a * s.w + s.d) with
    | At p -> ghost_ (place_is s.w a (p - a * s.w)); At p
    | Nowhere -> see_rows (ghost_ mask) g s (a + 1Z) b end
  else Nowhere
[@@decreases if a < b then b - a else 0Z]
let (is_wanted @ total) (p : fair) (mask : t list @ ghost) (g : {g : grown | is_grown g mask}) (h : t) (v : t) : {r : bool | r === wanted p mask h v 0Z} =
  ghost_ (most_def 0Z (v * p.size - p.row0); least_def p.rows_ ((v + 1Z) * p.size - p.row0); most_def 0Z (h * p.size - p.col0); least_def p.cols_ ((h + 1Z) * p.size - p.col0));
  let a = most 0Z (v * p.size - p.row0) in let b = least p.rows_ ((v + 1Z) * p.size - p.row0) in
  let c = most 0Z (h * p.size - p.col0) in let d = least p.cols_ ((h + 1Z) * p.size - p.col0) in let s = { w = p.cols_; c; d } in
  match see_rows (ghost_ mask) g s a b with
  | At q -> ghost_ (let r = q / p.cols_ in Point_laws.product (p.rows_ - 1Z - r) p.cols_; wants_def p mask h v q; wanted_so p mask h v 0Z q); true
  | Nowhere ->
    ghost_ (if wanted p mask h v 0Z then begin
      let q = wanted_at p mask h v 0Z in wants_def p mask h v q; let r = q / p.cols_ in
      (if p.rows_ <= r then Point_laws.product (r - p.rows_) p.cols_ else ()); Point_laws.product r p.cols_;
      row_clear mask s a b r; is_0 mask (r * p.cols_ + c) (r * p.cols_ + d) q end else ()); false
let (is_gone @ total) (p : fair) (mask : t list @ ghost) (k : tile list @ ghost) (l : {l : kept list | are_kept l k}) (g : {g : grown | is_grown g mask}) (h : t) (v : t) : {r : bool | r === is_missing p mask k h v} =
  ghost_ (is_missing_def p mask k h v); match search l k h v with Gone -> is_wanted p (ghost_ mask) g h v | There _ -> false
let rec (gone_in @ total) (p : fair) (mask : t list @ ghost) (k : tile list @ ghost) (l : {l : kept list | are_kept l k}) (g : {g : grown | is_grown g mask}) (h : t) (v : t) (last : t) : {r : t list | r === missing_in p mask k h v last} =
  ghost_ (missing_in_def p mask k h v last);
  if v <= last then begin let gone = is_gone p (ghost_ mask) (ghost_ k) l g h v in let rest = gone_in p (ghost_ mask) (ghost_ k) l g h (v + 1Z) last in if gone then h :: v :: rest else rest end else []
[@@decreases if v <= last then last + 1Z - v else 0Z]
let rec (gone_from @ total) (p : fair) (mask : t list @ ghost) (k : tile list @ ghost) (l : {l : kept list | are_kept l k}) (g : {g : grown | is_grown g mask}) (h : t) (last : t) : {r : t list | r === missing_from p mask k h last} =
  ghost_ (missing_from_def p mask k h last);
  if h <= last then begin let one = gone_in p (ghost_ mask) (ghost_ k) l g h (p.row0 / p.size) ((p.row0 + p.rows_ - 1Z) / p.size) in append one (gone_from p (ghost_ mask) (ghost_ k) l g (h + 1Z) last) end else []
[@@decreases if h <= last then last + 1Z - h else 0Z]

(* {1 The answer} *)

let (quick_tiles @ total) (p : fair) (mask : t list) (k : tile list) : {r : t list | r === append (picture p mask k 0Z) (let m = missing p mask k in length m / 2Z :: m)} =
  let l = keep k in let g = grow (length mask) mask in ghost_ (missing_def p mask k; without_def mask 0Z);
  let m = gone_from p (ghost_ mask) (ghost_ k) l g (p.col0 / p.size) ((p.col0 + p.cols_ - 1Z) / p.size) in
  let h = p.col0 / p.size in let v = p.row0 / p.size in
  append (paint p (ghost_ mask) (ghost_ k) l { h_ = h; v_ = v; it = search l k h v } (p.rows_ * p.cols_) 0Z p.row0 p.col0 mask) (length m / 2Z :: m)
