(* The answer of question_spec.ml to section 6 is right by plain_maps.ml. *)
open Bigint
open Map_spec
open Question_spec
open Plain
open Plain_maps
open Read_laws

(* {1 Values} *)

let rec (same_at @ total) (l : t list) (i : {i : t | 0Z <= i}) : {u : unit | nth l i = number_at l i} = nth_def l i; number_at_def l i; match l with [] -> () | _ :: rest -> if i = 0Z then () else same_at rest (i - 1Z)
let rec (from_at @ total) (l : t list) (p : t) (n : t) (i : {i : t | 0Z <= i && i < n}) : {u : unit | nth (numbers_from l p n) i = number_at l (p + i)} =
  numbers_from_def l p n; nth_def (numbers_from l p n) i; if i = 0Z then () else from_at l (p + 1Z) (n - 1Z) (i - 1Z)
[@@decreases if n < 0Z then 0Z else n]

let[@def] newer (best : tile option) (f : found) : tile option =
  match best, f with None, Absent -> None | Some b, Absent -> Some b | None, Present m -> Some m | Some b, Present m -> if b.made < m.made then Some m else Some b
let rec (newest_is @ total) (best : tile option) (k : tile list) (h : t) (v : t) : {u : unit | newest best k h v === newer best (find k h v)} =
  newest_def best k h v; find_def k h v; newer_def best (find k h v);
  match k with [] -> () | m :: rest -> newest_is best rest h v; newest_is (Some m) rest h v; newer_def best (find rest h v); newer_def (Some m) (find rest h v)
let rec (there_is @ total) (k : tile list) (h : t) (v : t) : {u : unit | is_there k h v === (match find k h v with Absent -> false | Present _ -> true)} =
  is_there_def k h v; find_def k h v; match k with [] -> () | _ :: rest -> there_is rest h v

type part = {p : part_of | 0Z < p.size && 0Z < p.cols_ && 0Z < p.rows_}
let[@def transparent] is_map (l : t list) (p : part_of) (mask : t list) : bool @ ghost =
  ghost_ (p === { size = number_at l 1Z; rows_ = number_at l 2Z; cols_ = number_at l 3Z; row0 = number_at l 4Z; col0 = number_at l 5Z; gap = number_at l 6Z } && mask === numbers_from l 8Z (p.rows_ * p.cols_))
let (cell_is @ total) (l : t list) (p : part) (mask : {m : t list | is_map l p m}) (k : tile list) (i : {i : t | 0Z <= i && i < p.rows_ * p.cols_}) : {u : unit | cell_says l k i (value_at p mask k i)} =
  let row = p.row0 + i / p.cols_ in let col = p.col0 + i mod p.cols_ in let v = row / p.size in let h = col / p.size in
  cell_says_def l k i (value_at p mask k i); value_at_def p mask k i; from_at l 8Z (p.rows_ * p.cols_) i; newest_is None k h v; newer_def None (find k h v);
  let _ : {u : unit | row - v * p.size = row mod p.size && col - h * p.size = col mod p.size && 0Z <= row mod p.size && 0Z <= col mod p.size} = () in Point_laws.product (row mod p.size) p.size;
  match find k h v with Absent -> () | Present m -> same_at m.values ((row mod p.size) * p.size + col mod p.size)
let rec (cells_are @ total) (l : t list) (p : part) (mask : {m : t list | is_map l p m}) (k : tile list) (a : t list) (more : t list)
    (i : {i : t | 0Z <= i && i <= p.rows_ * p.cols_ && 1Z + i <= amount a && rest_at a (1Z + i) === append (picture p mask k i) more}) :
    {u : unit | let n = p.rows_ * p.cols_ in cells_say l k a i && rest_at a (1Z + n) === more && 1Z + n <= amount a} =
  picture_def p mask k i; cells_def l; cells_say_def l k a i; append_def (picture p mask k i) more; step a (1Z + i);
  if i < p.rows_ * p.cols_ then begin cell_is l p mask k i; cells_are l p mask k a more (i + 1Z) end else ()
[@@decreases if i < p.rows_ * p.cols_ then p.rows_ * p.cols_ - i else 0Z]

(* {1 Missing tiles} *)

let[@def] lies (l : t list) (h : t) (v : t) (i : t) : bool =
  let size = number_at l 1Z in let row = number_at l 4Z + i / number_at l 3Z in let col = number_at l 5Z + i mod number_at l 3Z in
  number_at l (8Z + i) <> 0Z && h * size <= col && col < h * size + size && v * size <= row && row < v * size + size
let rec (pixel_so @ total) (l : t list) (h : t) (v : t) (n : t) (i : {i : t | 0Z <= i && i < n && lies l h v i}) : {u : unit | some_pixel l h v n} =
  some_pixel_def l h v n; lies_def l h v i; if i = n - 1Z then () else pixel_so l h v (n - 1Z) i
[@@decreases if 0Z < n then n else 0Z]
let rec (pixel_at @ total) (l : t list) (h : t) (v : t) (n : {n : t | some_pixel l h v n}) : {i : t | 0Z <= i && i < n && lies l h v i} =
  ghost_ (some_pixel_def l h v n; lies_def l h v (n - 1Z)); if lies l h v (n - 1Z) then n - 1Z else pixel_at l h v (n - 1Z)
[@@decreases if 0Z < n then n else 0Z]
let (between @ total) (x : t) (s : {s : t | 0Z < s}) (h : t) : {u : unit | (x / s = h) === (h * s <= x && x < h * s + s)} =
  let q = x / s in let _ : {u : unit | q * s <= x && x < q * s + s} = () in if q < h then Point_laws.product (h - 1Z - q) s else if h < q then Point_laws.product (q - 1Z - h) s else ()
let (lies_is @ total) (l : t list) (p : part) (mask : {m : t list | is_map l p m}) (h : t) (v : t) (i : {i : t | 0Z <= i && i < p.rows_ * p.cols_}) : {u : unit | lies l h v i === Tiles.wants p mask h v i} =
  lies_def l h v i; Tiles.wants_def p mask h v i; from_at l 8Z (p.rows_ * p.cols_) i; between (p.col0 + i mod p.cols_) p.size h; between (p.row0 + i / p.cols_) p.size v
let (lacks_is @ total) (l : t list) (p : part) (mask : {m : t list | is_map l p m}) (k : tile list) (h : t) (v : t) : {u : unit | lacks l k h v === is_missing p mask k h v} =
  let n = p.rows_ * p.cols_ in lacks_def l k h v; cells_def l; is_missing_def p mask k h v; there_is k h v;
  if some_pixel l h v n then begin let i = pixel_at l h v n in lies_is l p mask h v i; Tiles.wanted_so p mask h v 0Z i end
  else if wanted p mask h v 0Z then begin let i = Tiles.wanted_at p mask h v 0Z in lies_is l p mask h v i; pixel_so l h v n i end else ()

let rec (join_length @ total) (a : t list) (b : t list) : {u : unit | length (append a b) = length a + length b} = append_def a b; length_def a; length_def (append a b); match a with [] -> () | _ :: rest -> join_length rest b
let rec (even_in @ total) (p : part) (mask : t list) (k : tile list) (h : t) (v : t) (last : t) : {u : unit | length (missing_in p mask k h v last) mod 2Z = 0Z} =
  let all = missing_in p mask k h v last in missing_in_def p mask k h v last; length_def all; length_def [];
  if v <= last then begin even_in p mask k h (v + 1Z) last; (match all with [] -> () | _ :: more -> length_def more) end else ()
[@@decreases if v <= last then last + 1Z - v else 0Z]
let rec (even_from @ total) (p : part) (mask : t list) (k : tile list) (h : t) (last : t) : {u : unit | length (missing_from p mask k h last) mod 2Z = 0Z} =
  missing_from_def p mask k h last; length_def [];
  if h <= last then begin let v = p.row0 / p.size in let v2 = (p.row0 + p.rows_ - 1Z) / p.size in even_in p mask k h v v2; even_from p mask k (h + 1Z) last; join_length (missing_in p mask k h v v2) (missing_from p mask k (h + 1Z) last) end else ()
[@@decreases if h <= last then last + 1Z - h else 0Z]

let (next_one @ total) (w : {w : t | 0Z < w}) (j : {j : t | 0Z <= j}) : {u : unit | let c = j mod w in if c + 1Z = w then (j + 1Z) / w = j / w + 1Z && (j + 1Z) mod w = 0Z else (j + 1Z) / w = j / w && (j + 1Z) mod w = c + 1Z} = ()
let[@def] left_over (p : part_of) (mask : t list) (k : tile list) (s : span) (j : t) : t list =
  let h = s.h1 + j / s.wide_ in let v = s.v1 + j mod s.wide_ in append (missing_in p mask k h v (s.v1 + s.wide_ - 1Z)) (missing_from p mask k (h + 1Z) (s.h1 + s.tall - 1Z))
let[@def transparent] spans (p : part_of) (s : span) : bool = 0Z < s.tall && 0Z < s.wide_ && s.v1 = p.row0 / p.size && s.v1 + s.wide_ - 1Z = (p.row0 + p.rows_ - 1Z) / p.size
let (row_starts @ total) (p : part) (mask : t list) (k : tile list) (s : {s : span | spans p s}) (i : t) : {u : unit | i < 0Z || s.tall <= i || missing_from p mask k (s.h1 + i) (s.h1 + s.tall - 1Z) === left_over p mask k s (i * s.wide_)} =
  let j = i * s.wide_ in let _ : {u : unit | j / s.wide_ = i && j mod s.wide_ = 0Z} = () in left_over_def p mask k s j; missing_from_def p mask k (s.h1 + i) (s.h1 + s.tall - 1Z)
let rec (lacking_is @ total) (l : t list) (p : part) (mask : {m : t list | is_map l p m}) (k : tile list) (s : {s : span | spans p s}) (a : t list) (j : {j : t | 0Z <= j && j <= s.tall * s.wide_})
    (i : {i : t | 0Z <= i && i <= amount a && rest_at a i === (if j < s.tall * s.wide_ then left_over p mask k s j else [])}) : {u : unit | lacking l k a s j i} =
  let n = s.tall * s.wide_ in let last = s.v1 + s.wide_ - 1Z in let last_h = s.h1 + s.tall - 1Z in
  lacking_def l k a s j i; at_end a i;
  if j < n then begin
    let q = j / s.wide_ in let h = s.h1 + q in let v = s.v1 + j mod s.wide_ in let all = missing_in p mask k h v last in let below = missing_from p mask k (h + 1Z) last_h in
    left_over_def p mask k s j; missing_in_def p mask k h v last; append_def all below; lacks_is l p mask k h v; step a i; step a (i + 1Z);
    (match all with [] -> () | _ :: more -> append_def more below);
    missing_in_def p mask k h (v + 1Z) last; append_def [] below; next_one s.wide_ j; left_over_def p mask k s (j + 1Z);
    let _ : {u : unit | j = q * s.wide_ + j mod s.wide_ && (q + 1Z) * s.wide_ = q * s.wide_ + s.wide_} = () in
    (if v = last then begin
       row_starts p mask k s (q + 1Z); missing_from_def p mask k (h + 1Z) last_h;
       (if s.tall <= q + 1Z then Point_laws.product (q + 1Z - s.tall) s.wide_ else Point_laws.product (s.tall - 2Z - q) s.wide_) end
     else (if s.tall <= q then Point_laws.product (q - s.tall) s.wide_ else Point_laws.product (s.tall - 1Z - q) s.wide_));
    if lacks l k h v then lacking_is l p mask k s a (j + 1Z) (i + 2Z) else lacking_is l p mask k s a (j + 1Z) i
  end else ()
[@@decreases let n = s.tall * s.wide_ in if j < n then n - j else 0Z]

let (tiles_told @ total) (l : t list) (p : part_of) (mask : t list) (k : {k : tile list | let q = Tiles (p, mask, k) in stands l q && refusal q = 0Z}) : {u : unit | tiles_answer l (0Z :: answer (Tiles (p, mask, k)))} =
  let q = Tiles (p, mask, k) in let r = answer q in let a = 0Z :: r in let m = missing p mask k in let n = p.rows_ * p.cols_ in let more = length m / 2Z :: m in
  stands_def l q; refusal_def q; answer_def q; tiles_answer_def l a; start a; step a 0Z; amount_def a; amount_up r; cells_def l;
  Point_laws.product p.rows_ p.cols_; cells_are l p mask k a more 0Z; step a (1Z + n); amount_rest a (1Z + n); amount_def more; amount_up m;
  let h1 = p.col0 / p.size in let h2 = (p.col0 + p.cols_ - 1Z) / p.size in missing_def p mask k; even_from p mask k h1 h2;
  let s = span_of l in span_of_def l;
  let up (x : t) (d : {d : t | 0Z <= d}) : {u : unit | x / p.size <= (x + d) / p.size} =
    let a = x / p.size in let b = (x + d) / p.size in if b < a then (let _ : {u : unit | a * p.size <= x && x + d < b * p.size + p.size} = () in Point_laws.product (a - 1Z - b) p.size) else () in
  up p.col0 (p.cols_ - 1Z); up p.row0 (p.rows_ - 1Z); row_starts p mask k s 0Z; Point_laws.product (s.tall - 1Z) s.wide_; lacking_is l p mask k s a 0Z (2Z + n)
