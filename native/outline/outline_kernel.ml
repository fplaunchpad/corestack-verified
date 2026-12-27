(* The code that finds the pixels of an outline: for each row, the columns where the edges
   cross it, sorted, and the spans between them. All of it is total: every outline gets an
   answer. *)
open Outline_spec
open Outline_laws
open Outline_index
open Outline_answer

type near = {n : int | -1_000_000_000_000 <= n && n < 1_000_000_000_000}

(* {1 Edges} *)

(* An edge that crosses the centres of the rows from [top] up to and without [bottom]. *)
type edge = { low : point; high : {p : point | low.y < p.y}; top : int; bottom : int }

let[@def] edge_crossed (g : grid) (e : edge) (r : int) (c : int) =
  let high : point = e.high in
  e.top <= r && r < e.bottom && east_of e.low high (centre_x g c) (centre_y g r)

let[@def] rec odd_edges (g : grid) (es : edge list) (r : int) (c : int) =
  match es with [] -> false | e :: rest -> differ (edge_crossed g e r c) (odd_edges g rest r c)

let[@def] first_row (g : grid) (p : point) : int = clamp (row_of g p.y)

(* The edge between [a] and [b], unless no centre lies between their heights. [i] and [j]
   are the first rows south of [a] and of [b]. *)
let[@def] add_edge (a : point) (i : int) (b : point) (j : int) (es : edge list) : edge list =
  if i = j then es
  else if Bigint.( < ) a.y b.y then { low = a; high = b; top = j; bottom = i } :: es
  else if Bigint.( < ) b.y a.y then { low = b; high = a; top = i; bottom = j } :: es
  else es

let[@def] rec path_edges (g : grid) (from : point) (i : int) (path : point list) (es : edge list) : edge list =
  match path with
  | [] -> es
  | next :: rest -> let j = first_row g next in path_edges g next j rest (add_edge from i next j es)

let[@def] ring_edges (g : grid) (ring : ring) (es : edge list) : edge list =
  match ring with
  | [] -> es
  | first :: rest ->
    let i = first_row g first in let l = last first rest in
    path_edges g first i rest (add_edge l (first_row g l) first i es)

let[@def] rec part_edges (g : grid) (part : part) : edge list =
  match part with [] -> [] | ring :: rest -> ring_edges g ring (part_edges g rest)

let[@def] rec region_edges (g : grid) (region : region) : edge list list =
  match region with [] -> [] | part :: rest -> part_edges g part :: region_edges g rest

let (is_north @ total) (g : grid) (p : point) (r : near) :
    {u : unit | (p.y > centre_y g r) = (r >= first_row g p)} =
  first_row_def g p; row_of_is g p.y r; clamp_is (row_of g p.y) r

let (add_edge_right @ total) (g : grid) (a : point) (b : point) (es : edge list) (r : near) (c : int) :
    {u : unit | odd_edges g (add_edge a (first_row g a) b (first_row g b) es) r c
      = differ (crosses a b (centre_x g c) (centre_y g r)) (odd_edges g es r c)} =
  let i = first_row g a in let j = first_row g b in let new_ = add_edge a i b j es in
  is_north g a r; is_north g b r; crosses_def a b (centre_x g c) (centre_y g r);
  add_edge_def a i b j es; odd_edges_def g new_ r c;
  match new_ with [] -> () | e :: _ -> edge_crossed_def g e r c

let rec (path_edges_right @ total) (g : grid) (from : point) (path : point list) (es : edge list) (r : near) (c : int) :
    {u : unit | odd_edges g (path_edges g from (first_row g from) path es) r c
      = differ (odd_path from path (centre_x g c) (centre_y g r)) (odd_edges g es r c)} =
  let i = first_row g from in
  path_edges_def g from i path es; odd_path_def from path (centre_x g c) (centre_y g r);
  match path with
  | [] -> ()
  | next :: rest ->
    add_edge_right g from next es r c;
    path_edges_right g next rest (add_edge from i next (first_row g next) es) r c

let (ring_edges_right @ total) (g : grid) (ring : ring) (es : edge list) (r : near) (c : int) :
    {u : unit | odd_edges g (ring_edges g ring es) r c
      = differ (in_ring ring (centre_x g c) (centre_y g r)) (odd_edges g es r c)} =
  ring_edges_def g ring es; in_ring_def ring (centre_x g c) (centre_y g r);
  match ring with
  | [] -> ()
  | first :: rest ->
    let l = last first rest in
    add_edge_right g l first es r c;
    path_edges_right g first rest (add_edge l (first_row g l) first (first_row g first) es) r c

let rec (part_edges_right @ total) (g : grid) (part : part) (r : near) (c : int) :
    {u : unit | odd_edges g (part_edges g part) r c = in_part part (centre_x g c) (centre_y g r)} =
  part_edges_def g part; in_part_def part (centre_x g c) (centre_y g r); odd_edges_def g (part_edges g part) r c;
  match part with
  | [] -> ()
  | ring :: rest -> ring_edges_right g ring (part_edges g rest) r c; part_edges_right g rest r c

(* {1 The columns where a row is crossed} *)

(* Whether an odd number of [ks] are east of column [c]. *)
let[@def] rec odd_east (ks : int list) (c : int) =
  match ks with [] -> false | k :: rest -> differ (c < k) (odd_east rest c)

(* The crossings of row [r], whose centres are at the height [y]. *)
let[@def] rec crossings_of (g : grid) (es : edge list) (r : int) (y : number) : int list =
  match es with
  | [] -> []
  | e :: rest ->
    if e.top <= r && r < e.bottom then clamp (crossing g e.low e.high y) :: crossings_of g rest r y
    else crossings_of g rest r y

let rec (crossings_right @ total) (g : grid) (es : edge list) (r : int) (c : near) :
    {u : unit | odd_east (crossings_of g es r (centre_y g r)) c = odd_edges g es r c} =
  let y = centre_y g r in
  crossings_of_def g es r y; odd_edges_def g es r c; odd_east_def (crossings_of g es r y) c;
  match es with
  | [] -> ()
  | e :: rest ->
    crossings_right g rest r c; edge_crossed_def g e r c;
    crossing_is g e.low e.high y c; clamp_is (crossing g e.low e.high y) c

(* {1 Sorting, the largest first} *)

let[@def] rec insert (k : int) (ks : int list) : int list =
  match ks with [] -> [k] | a :: rest -> if a <= k then k :: ks else a :: insert k rest

let[@def] rec sort (ks : int list) : int list =
  match ks with [] -> [] | k :: rest -> insert k (sort rest)

(* No number is larger than [most], or than one before it. *)
let[@def] rec falls (most : int) (ks : int list) =
  match ks with [] -> true | k :: rest -> k <= most && falls k rest

let rec (insert_right @ total) (k : int) (ks : int list) (c : int) (most : {m : int | k <= m && falls m ks}) :
    {u : unit | odd_east (insert k ks) c = differ (c < k) (odd_east ks c) && falls most (insert k ks)} =
  insert_def k ks; odd_east_def ks c; odd_east_def (insert k ks) c; falls_def most ks; falls_def most (insert k ks);
  match ks with
  | [] -> let one = [k] in let nil : int list = [] in odd_east_def one c; odd_east_def nil c; falls_def k nil
  | a :: rest -> if a <= k then falls_def k ks else insert_right k rest c a

let rec (sort_right @ total) (ks : int list) (c : int) :
    {u : unit | odd_east (sort ks) c = odd_east ks c && falls max_int (sort ks)} =
  sort_def ks; odd_east_def ks c; falls_def max_int (sort ks);
  match ks with [] -> () | k :: rest -> sort_right rest c; insert_right k (sort rest) c max_int

(* {1 Spans between the crossings} *)

(* The columns of [p] and of [s]. Spans that overlap or touch become one. *)
let[@def] rec add (p : span) (s : spans) : spans =
  match s with
  | [] -> [p]
  | q :: rest ->
    if p.upto < q.from then q :: add p rest
    else if q.upto < p.from then p :: s
    else add { from = (if p.from < q.from then p.from else q.from); upto = (if p.upto < q.upto then q.upto else p.upto) } rest

let rec (add_right @ total) (p : {p : span | p.from < p.upto}) (s : spans) (lo : near)
    (hi : {n : int | lo - 1 <= n && n <= 1_000_000_000_000}) (c : int) :
    {u : unit | in_order s lo hi = false || p.from < lo
      || (member (add p s) c = ((p.from <= c && c < p.upto) || member s c) && (hi < p.upto || in_order (add p s) lo hi))} =
  let none : spans = [] in
  add_def p s; in_order_def s lo hi; in_order_def (add p s) lo hi; member_def s c; member_def (add p s) c;
  in_order_def none lo (p.from - 1); member_def none c;
  match s with
  | [] -> ()
  | q :: rest ->
    if p.from < lo || q.from < lo || q.upto <= q.from || hi < q.upto then ()
    else if p.upto < q.from then add_right p rest lo (q.from - 1) c
    else if q.upto < p.from then in_order_def s lo (p.from - 1)
    else begin
      in_order_def rest lo (q.from - 1); in_order_def rest lo hi;
      add_right { from = (if p.from < q.from then p.from else q.from); upto = (if p.upto < q.upto then q.upto else p.upto) } rest lo hi c
    end

(* The columns from [from] up to and without [upto] that lie between [lo] and [hi], and those of [s]. *)
let[@def] add_within (lo : int) (hi : int) (from : int) (upto : int) (s : spans) : spans =
  let from = if from < lo then lo else from in let upto = if hi < upto then hi else upto in
  if from < upto then add { from; upto } s else s

let (add_within_right @ total) (lo : near) (hi : {n : int | lo <= n && n <= 1_000_000_000_000}) (from : int) (upto : int)
    (s : {s : spans | in_order s lo hi}) (c : {c : int | lo <= c && c < hi}) :
    {u : unit | member (add_within lo hi from upto s) c = ((from <= c && c < upto) || member s c)
      && in_order (add_within lo hi from upto s) lo hi} =
  add_within_def lo hi from upto s;
  let from = if from < lo then lo else from in let upto = if hi < upto then hi else upto in
  if from < upto then add_right { from; upto } s lo hi c else ()

(* The columns between [lo] and [hi] with an odd number of the crossings to their east. *)
let[@def] rec pairs (lo : int) (hi : int) (ks : int list) : spans =
  match ks with
  | [] -> []
  | [k] -> add_within lo hi lo k []
  | a :: b :: rest -> add_within lo hi b a (pairs lo hi rest)

let rec (none_east @ total) (most : int) (ks : {ks : int list | falls most ks}) (c : {c : int | most <= c}) :
    {u : unit | odd_east ks c = false} =
  falls_def most ks; odd_east_def ks c;
  match ks with [] -> () | k :: rest -> none_east k rest c

let rec (pairs_right @ total) (lo : near) (hi : {n : int | lo <= n && n <= 1_000_000_000_000}) (most : int)
    (ks : {ks : int list | falls most ks}) (c : {c : int | lo <= c && c < hi}) :
    {u : unit | member (pairs lo hi ks) c = odd_east ks c && in_order (pairs lo hi ks) lo hi} =
  let none : spans = [] in
  pairs_def lo hi ks; odd_east_def ks c; falls_def most ks; member_def none c; in_order_def none lo hi;
  match ks with
  | [] -> ()
  | k :: more ->
    odd_east_def more c; falls_def k more;
    match more with
    | [] -> add_within_right lo hi lo k none c
    | b :: rest ->
      pairs_right lo hi b rest c; add_within_right lo hi b k (pairs lo hi rest) c;
      if b <= c then none_east b rest c else ()

let[@def] rec add_all (a : spans) (b : spans) : spans =
  match a with [] -> b | p :: rest -> add p (add_all rest b)

let rec (add_all_right @ total) (lo : near) (hi : {n : int | lo <= n && n <= 1_000_000_000_000}) (upto : {n : int | n <= hi})
    (a : {s : spans | in_order s lo upto}) (b : {s : spans | in_order s lo hi}) (c : int) :
    {u : unit | member (add_all a b) c = (member a c || member b c) && in_order (add_all a b) lo hi} =
  add_all_def a b; member_def a c; in_order_def a lo upto;
  match a with
  | [] -> ()
  | p :: rest -> add_all_right lo hi (p.from - 1) rest b c; add_right p (add_all rest b) lo hi c

(* The spans of row [r] in all parts, between the columns [lo] and [hi]. *)
let[@def] rec row_spans (g : grid) (parts : edge list list) (lo : int) (hi : int) (r : int) (y : number) : spans =
  match parts with
  | [] -> []
  | es :: rest -> add_all (pairs lo hi (sort (crossings_of g es r y))) (row_spans g rest lo hi r y)

let rec (row_spans_right @ total) (g : grid) (region : region) (lo : near) (hi : {n : int | lo <= n && n <= 1_000_000_000_000})
    (r : near) (c : {c : int | lo <= c && c < hi}) :
    {u : unit | member (row_spans g (region_edges g region) lo hi r (centre_y g r)) c
        = in_region region (centre_x g c) (centre_y g r)
      && in_order (row_spans g (region_edges g region) lo hi r (centre_y g r)) lo hi} =
  let y = centre_y g r in let s = row_spans g (region_edges g region) lo hi r y in
  region_edges_def g region; row_spans_def g (region_edges g region) lo hi r y; in_region_def region (centre_x g c) y;
  member_def s c; in_order_def s lo hi;
  match region with
  | [] -> ()
  | part :: rest ->
    let es = part_edges g part in let ks = crossings_of g es r y in
    part_edges_right g part r c; crossings_right g es r c; sort_right ks c; pairs_right lo hi max_int (sort ks) c;
    row_spans_right g rest lo hi r c;
    add_all_right lo hi hi (pairs lo hi (sort ks)) (row_spans g (region_edges g rest) lo hi r y) c

(* {1 The rows of a window} *)

type size = {n : int | 0 <= n && n <= 40_000}

let rec (whole_row @ total) (g : grid) (region : region) (r : near) (col : near)
    (width : {w : size | col + w <= 1_000_000_000_000}) (n : {n : size | n <= width}) :
    {u : unit | row_right g region (row_spans g (region_edges g region) col (col + width) r (centre_y g r)) r col n} =
  row_right_def g region (row_spans g (region_edges g region) col (col + width) r (centre_y g r)) r col n;
  if n = 0 then () else begin
    row_spans_right g region col (col + width) r (col + (n - 1)); belongs_def g region r (col + (n - 1));
    whole_row g region r col width (n - 1)
  end
[@@decreases let n : int = n in n]

let rec (rows_of @ total) (g : grid) (region : region) (parts : {p : edge list list | p === region_edges g region})
    (row : near) (col : near) (height : {n : size | row + n <= 999_999_999_999}) (width : {w : size | col + w <= 1_000_000_000_000}) :
    {rows : spans list | rows_right g region rows row col height width} =
  if height = 0 then begin
    let none : spans list = [] in ghost_ (rows_right_def g region none row col height width); none
  end else begin
    let s : spans = if width = 0 then [] else row_spans g parts col (col + width) row (centre_y g row) in
    let rest = rows_of g region parts (row + 1) col (height - 1) width in
    let rows = s :: rest in
    ghost_ (if width = 0 then begin in_order_def s col (col + width); row_right_def g region s row col 0 end
            else begin whole_row g region row col width width; row_spans_right g region col (col + width) row col end;
            rows_right_def g region rows row col height width);
    rows
  end
[@@decreases let n : int = height in n]

(* {1 The window} *)

(* Corners that lie furthest to the west, east, south and north. *)
type extremes = { w : point; e : point; s : point; n : point }

let[@def] rec between (x : extremes) (ps : point list) =
  match ps with
  | [] -> true
  | p :: rest -> x.w.x <= p.x && p.x <= x.e.x && x.s.y <= p.y && p.y <= x.n.y && between x rest

let rec (still_between @ total) (x : extremes)
    (z : {z : extremes | z.w.x <= x.w.x && x.e.x <= z.e.x && z.s.y <= x.s.y && x.n.y <= z.n.y}) (ps : point list) :
    {u : unit | between z ps || between x ps = false} =
  between_def x ps; between_def z ps;
  match ps with [] -> () | _ :: rest -> still_between x z rest

let[@inline] (farther @ total) (x : extremes) (p : point) :
    {z : extremes | z.w.x <= x.w.x && x.e.x <= z.e.x && z.s.y <= x.s.y && x.n.y <= z.n.y
      && z.w.x <= p.x && p.x <= z.e.x && z.s.y <= p.y && p.y <= z.n.y
      && (z.w === x.w || z.w === p) && (z.e === x.e || z.e === p)
      && (z.s === x.s || z.s === p) && (z.n === x.n || z.n === p)} =
  let w = if Bigint.( < ) p.x x.w.x then p else x.w in
  let e = if Bigint.( < ) x.e.x p.x then p else x.e in
  let s = if Bigint.( < ) p.y x.s.y then p else x.s in
  let n = if Bigint.( < ) x.n.y p.y then p else x.n in
  { w; e; s; n }

let rec (extremes @ total) (first : point) (rest : point list) :
    {x : extremes | between x (first :: rest)
      && is_among x.w (first :: rest) && is_among x.e (first :: rest)
      && is_among x.s (first :: rest) && is_among x.n (first :: rest)} =
  let ps = ghost_ (first :: rest) in
  match rest with
  | [] ->
    let x = { w = first; e = first; s = first; n = first } in
    ghost_ (between_def x ps; between_def x rest; is_among_def first ps);
    x
  | next :: more ->
    let x = extremes next more in
    let z = farther x first in
    ghost_ (still_between x z rest; between_def z ps;
            is_among_def z.w ps; is_among_def z.e ps; is_among_def z.s ps; is_among_def z.n ps);
    z

let (is_far @ total) (g : grid) (p : point) : {b : bool | b = far g p} =
  ghost_ (far_def g p);
  Bigint.( <= ) p.x (centre_x g (-999_999_999_999)) || Bigint.( < ) (centre_x g 999_999_999_999) p.x
  || Bigint.( <= ) p.y (centre_y g 999_999_999_999) || Bigint.( < ) (centre_y g (-999_999_999_999)) p.y

let (first_column @ total) (g : grid) (p : {p : point | far g p = false}) :
    {c : int | centre_x g (c - 1) < p.x && p.x <= centre_x g c && -999_999_999_999 < c && c <= 999_999_999_999} =
  let n = column_of g p.x in let c = clamp n in
  ghost_ (far_def g p; column_of_is g p.x (-999_999_999_999); column_of_is g p.x 999_999_999_999;
          clamp_is n 0; column_of_is g p.x c; column_of_is g p.x (c - 1));
  c

let (row_south @ total) (g : grid) (p : {p : point | far g p = false}) :
    {r : int | centre_y g r < p.y && p.y <= centre_y g (r - 1) && -999_999_999_999 < r && r <= 999_999_999_999} =
  let n = row_of g p.y in let r = clamp n in
  ghost_ (far_def g p; row_of_is g p.y (-999_999_999_999); row_of_is g p.y 999_999_999_999;
          clamp_is n 0; row_of_is g p.y r; row_of_is g p.y (r - 1));
  r

let rec (frame @ total) (g : grid) (row : int) (col : int) (height : int) (width : int)
    (x : {x : extremes | x.n.y <= centre_y g (row - 1) && centre_y g (row + height) < x.s.y
      && centre_x g (col - 1) < x.w.x && x.e.x <= centre_x g (col + width)}) (ps : {ps : point list | between x ps}) :
    {u : unit | all_framed g row col height width ps} =
  all_framed_def g row col height width ps; between_def x ps;
  match ps with [] -> () | p :: rest -> framed_def g row col height width p; frame g row col height width x rest

(* The pixels of an outline, or a refusal that names the corners to blame. *)
let (outline @ total) (g : grid) (region : region) : {a : answer | right g region a} =
  match corners region with
  | [] ->
    let w = { row = 0; col = 0; height = 0; width = 0; rows = [] } in let a = Outline w in
    ghost_ (all_framed_def g 0 0 0 0 (corners region); rows_right_def g region w.rows 0 0 0 0;
            window_right_def g region w; smallest_def g region w; right_def g region a);
    a
  | first :: rest ->
    let x = extremes first rest in
    let refused (p : {p : point | far g p && is_among p (corners region)}) : {a : answer | right g region a} =
      let a = Too_far p in ghost_ (right_def g region a); a in
    if is_far g x.w then refused x.w else if is_far g x.e then refused x.e
    else if is_far g x.s then refused x.s else if is_far g x.n then refused x.n
    else begin
      let col = first_column g x.w in let row = row_south g x.n in
      let width = first_column g x.e - col in let height = row_south g x.s - row in
      if 40_000 < width then begin
        let a = Too_wide (x.w, col, x.e) in
        ghost_ (Outline_window.columns_go_east g (col + 40_000) (col + width - 1); right_def g region a); a
      end else if 40_000 < height then begin
        let a = Too_high (x.n, row, x.s) in
        ghost_ (Outline_window.rows_go_south g (row + 40_000) (row + height - 1); right_def g region a); a
      end else begin
        ghost_ (between_def x (first :: rest);
                if height < 0 then Outline_window.rows_go_south g (row + height) (row - 1) else ();
                if width < 0 then Outline_window.columns_go_east g (col + width) (col - 1) else ();
                frame g row col height width x (first :: rest));
        let w = { row; col; height; width; rows = rows_of g region (region_edges g region) row col height width } in
        let a = Outline w in
        ghost_ (let ps = corners region in let loses = Outline_window.loses g ps in
                loses (row + 1) col (height - 1) width x.n; loses row col (height - 1) width x.s;
                loses row (col + 1) height (width - 1) x.w; loses row col height (width - 1) x.e;
                window_right_def g region w; smallest_def g region w; right_def g region a);
        a
      end
    end
