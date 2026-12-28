(* Two answers that satisfy the second statement are equal. *)
open Numbers
open Sums
open Common_spec
open Common_told

let (same_first @ total) : (p : (int -> bool)) @ total -> (a : int) -> (k : {k : int | is_first p a k}) -> (l : {l : int | is_first p a l}) -> {u : unit | k = l} =
  fun p a k l -> is_first_def p a k; is_first_def p a l; if k < l then none_at p a l k else if l < k then none_at p a k l else ()
let (first_or_none @ total) : (p : (int -> bool)) @ total -> (a : int) -> (b : {b : int | none p a b}) -> (l : {l : int | is_first p a l}) -> {u : unit | b <= l} =
  fun p a b l -> is_first_def p a l; if l < b then none_at p a b l else ()

let[@def] rec short (l : int list) (n : int) = match l with [] -> 0 <= n | _ :: later -> 0 < n && short later (n - 1)
type count = {n : int | 0 <= n && n <= 1_000}
let rec (below_up @ total) (l : int list) (n : {n : count | short l n}) (v : int) (w : {w : int | v <= w}) : {u : unit | 0 <= below l v && below l v <= below l w && below l w <= n} =
  below_def l v; below_def l w; short_def l n; match l with [] -> () | _ :: later -> below_up later (n - 1) v w
type small = {v : int | -1_000_000_000_000_000_000 <= v && v <= 1_000_000_000_000_000_000}
let (same_place @ total) (l : int list) (n : {n : count | short l n}) (k : int) (v : {v : small | at_place l k v}) (w : {w : small | at_place l k w}) : {u : unit | v = w} =
  at_place_def l k v; at_place_def l k w; if v < w then below_up l n (v + 1) w else if w < v then below_up l n (w + 1) v else ()

(* {1 The deviation}  h and k are the same, and t / u is the same fraction. Not t and u themselves. *)
let (cancel @ total) (a : Bigint.t) (b : Bigint.t) (s : {s : Bigint.t | Bigint.( < ) 0Z s && Bigint.( * ) a s = Bigint.( * ) b s}) : {u : unit | a = b} = ()
let (close @ total) (h : Bigint.t) (i : Bigint.t) (g : Bigint.t) (s : {s : Bigint.t | Bigint.( < ) 0Z s && Bigint.( <= ) (Bigint.( * ) (Bigint.( - ) (Bigint.( * ) 2Z h) 1Z) s) g && Bigint.( < ) g (Bigint.( * ) (Bigint.( + ) (Bigint.( * ) 2Z i) 1Z) s)}) : {u : unit | Bigint.( <= ) h i} =
  if Bigint.( <= ) h i then () else begin
    let up (x : Bigint.t) (y : {y : Bigint.t | Bigint.( <= ) x y}) (s : {s : Bigint.t | Bigint.( < ) 0Z s}) : {u : unit | Bigint.( <= ) (Bigint.( * ) x s) (Bigint.( * ) y s)} = () in
    up (Bigint.( + ) (Bigint.( * ) 2Z i) 1Z) (Bigint.( - ) (Bigint.( * ) 2Z h) 1Z) s end
let (deviation_once @ total) (b : bytes) (h : Bigint.t) (k : Bigint.t) (t : Bigint.t) (u : {u : Bigint.t | Deviation_told.Says.line b h k t u}) (h2 : Bigint.t) (k2 : Bigint.t) (t2 : Bigint.t) (u2 : {u : Bigint.t | Deviation_told.Says.line b h2 k2 t2 u}) :
    {z : unit | h = h2 && k = k2} =
  Deviation_told.Says.line_def b h k t u; Deviation_told.Says.line_def b h2 k2 t2 u2; let open Deviation_told.Says in let g = gain b in let s = base b in
  if known b then begin close h h2 (Bigint.( * ) 20_000Z g) s; close h2 h (Bigint.( * ) 20_000Z g) s end else ()

(* {1 The older onset} *)
module O = Older_told.Says
let rec (courses_short @ total) (b : bytes) (i : {i : int | 0 <= i && i <= 52}) : {u : unit | short (O.courses b i) (52 - i)} =
  O.courses_def b i; short_def (O.courses b i) (52 - i); if i < 52 then courses_short b (i + 1) else ()
[@@decreases let i : int = i in 52 - i]
let (limit_once @ total) (b : bytes) (l : Bigint.t) (k : int) (lo : small) (hi : {h : small | O.is_limit b l k lo h && 0 <= num b 1 && num b 1 <= 100}) (l2 : Bigint.t) (k2 : int) (lo2 : small) (hi2 : {h : small | O.is_limit b l2 k2 lo2 h}) : {u : unit | l = l2} =
  O.is_limit_def b l k lo hi; O.is_limit_def b l2 k2 lo2 hi2; let all = O.courses b 0 in courses_short b 0;
  if k = k2 then begin same_place all 52 k lo lo2; if num b 2 = 1 || k = 52 then () else same_place all 52 (k + 1) hi hi2 end else ()
let (older_once @ total) (b : bytes) (l : Bigint.t) (i : int) (d : int) (p : int) (r : {r : int | O.is_line b l i d p r}) (i2 : int) (d2 : int) (p2 : int) (r2 : {r : int | O.is_line b l i2 d2 p2 r}) : {u : unit | i = i2 && d = d2 && p = p2 && r = r2} =
  O.is_line_def b l i d p r; O.is_line_def b l i2 d2 p2 r2; let w = O.reached { of_ = b; l } in is_first_def w 18 i; is_first_def w 18 i2;
  (if p = 1 then (if p2 = 1 then same_first w 18 i i2 else first_or_none w 18 52 i) else if p2 = 1 then first_or_none w 18 52 i2 else ());
  let q = O.rises { file = b; d = 7 * i } in let shift = if num b 4 = 1 then 1 else 0 in let x = d - shift - 7 * i in let y = d2 - shift - 7 * i in is_first_def q 1 x; is_first_def q 1 y;
  if r = 1 then (if r2 = 1 then same_first q 1 x y else first_or_none q 1 6 x) else if r2 = 1 then first_or_none q 1 6 y else ()

(* {1 The regions} *)
module G = Region_told.Says
let rec (code_once @ total) (b : bytes) (l : Region_spec.area list) (r : int) (c : int) (k : {k : int | G.has_code b l r c k}) (k2 : {k : int | G.has_code b l r c k}) : {u : unit | k = k2} =
  G.has_code_def b l r c k; G.has_code_def b l r c k2; match l with [] -> () | _ :: later -> if G.some_area b later r c then code_once b later r c k k2 else ()
let (nearest_once @ total) (r : int) (c : int) (t : Region_told.place) (t2 : {t2 : Region_told.place | G.comes_first r c t.row_ t.col_ t2.row_ t2.col_ && G.comes_first r c t2.row_ t2.col_ t.row_ t.col_}) : {u : unit | t.row_ = t2.row_ && t.col_ = t2.col_} =
  G.comes_first_def r c t.row_ t.col_ t2.row_ t2.col_; G.comes_first_def r c t2.row_ t2.col_ t.row_ t.col_
(* t and t2 are the nearest cell: each comes before the other. *)
let (region_once @ total) (b : bytes) (a : Region_spec.area list) (m : Region_spec.area list) (r : int) (c : int) (k : int) (i : int) (t : {t : Region_told.place | Region_told.is_line b a m r c k i t}) (k2 : int) (i2 : int)
    (t2 : {t2 : Region_told.place | Region_told.is_line b a m r c k2 i2 t2 && G.comes_first r c t.row_ t.col_ t2.row_ t2.col_ && G.comes_first r c t2.row_ t2.col_ t.row_ t.col_}) : {u : unit | k = k2 && i = i2} =
  Region_told.is_line_def b a m r c k i t; Region_told.is_line_def b a m r c k2 i2 t2; nearest_once r c t t2;
  if num b (9 + (num b 4 * r + c)) <> 1 then () else if G.some_area b a r c then code_once b a r c k k2 else code_once b a t.row_ t.col_ k k2

(* {1 The zone}  Each of two zones as every box sees it. *)
module Z = Zone_told.Says
let (zone_once @ total) (b : {b : bytes | num b 1 = 0 || num b 1 = 1}) (s : Zone_told.shape) (z : int) (y : {y : int | Z.wins b s z y && Z.wins b s y z}) : {u : unit | z = y} =
  Z.wins_def b s z y; Z.wins_def b s y z; Z.something_def (Z.share b s z); Z.something_def (Z.share b s y); Z.nothing_def (Z.share b s z); Z.nothing_def (Z.share b s y)

(* {1 The onset} *)
module N = Onset_told.Says
type low = {v : int | -100_000 <= v && v <= 100_000}
let (kerala_once @ total) (b : bytes) (y : int) (k : {k : int | N.kerala_day b y k}) (k2 : {k : int | N.kerala_day b y k}) : {u : unit | k = k2 && 15 <= k && k <= 116} =
  N.kerala_day_def b y k; N.kerala_day_def b y k2; let p = N.pair_in_kerala { of_ = b; no = y } in is_first_def p 15 k; same_first p 15 k k2
let (outcome_once @ total) (b : bytes) (g : int) (r : int) (c : int) (y : int) (e : low) (d : int) (m : {m : int | N.outcome b g r c y e d m}) (d2 : int) (m2 : {m : int | N.outcome b g r c y e d2 m}) : {u : unit | d = d2 && m = m2 && d <= 116} =
  N.outcome_def b g r c y e d m; N.outcome_def b g r c y e d2 m2; let p = N.pair { bb = b; l = N.limit b g; rr = r; cc = c; yy = y } in
  if N.limit b g = -1 then () else if m = 1 then (if m2 = 1 then same_first p e d d2 else first_or_none p e 117 d) else if m2 = 1 then first_or_none p e 117 d2 else ()
let rec (lags_once @ total) (b : bytes) (g : int) (r : int) (c : int) (w : {w : int | 0 <= w && w <= 1_600}) (y : int) (n : int) (l : {l : (int * int * int) list | N.are_lags b g r c w y n l}) (l2 : {l : (int * int * int) list | N.are_lags b g r c w y n l}) : {u : unit | N.lags_in l === N.lags_in l2} =
  N.are_lags_def b g r c w y n l; N.are_lags_def b g r c w y n l2; N.lags_in_def l; N.lags_in_def l2;
  match l, l2 with
  | (k, d, m) :: later, (k2, d2, m2) :: later2 -> kerala_once b y k k2; outcome_once b g r c y (k + w) d m d2 m2; lags_once b g r c w (y + 1) n later later2
  | _ -> ()
let rec (lags_short @ total) (b : bytes) (g : int) (r : int) (c : int) (w : {w : int | 0 <= w && w <= 1_600}) (y : {y : int | 0 <= y}) (n : {n : int | y <= n && n <= 119}) (l : {l : (int * int * int) list | N.are_lags b g r c w y n l}) : {u : unit | short (N.lags_in l) (n - y)} =
  N.are_lags_def b g r c w y n l; N.lags_in_def l; short_def (N.lags_in l) (n - y); match l with [] -> () | (k, d, m) :: later -> lags_short b g r c w (y + 1) n later
let (up @ total) (s : {s : int | 1 <= s && s <= 400}) (n : {n : int | 0 <= n && n <= 3_000}) (m : {m : int | n <= m && m <= 3_000}) : {u : unit | s * n <= s * m} =
  Place.exact s n; Place.exact s m; let turn (s : {s : Bigint.t | Bigint.( < ) 0Z s}) (n : Bigint.t) (m : {m : Bigint.t | Bigint.( <= ) n m}) : {u : unit | Bigint.( <= ) (Bigint.mul s n) (Bigint.mul s m)} = () in turn (Bigint.of_int s) (Bigint.of_int n) (Bigint.of_int m)
let (onset_once @ total) (b : bytes) (g : {g : int | 1 <= N.speed b g && N.speed b g <= 40 && 0 <= N.margin b g && N.margin b g <= 60 && 1_981 <= num b 2 && num b 2 <= 2_100}) (r : int) (c : int)
    (k : int) (w : int) (l : (int * int * int) list) (lo : small) (hi : small) (e : {e : int | 0 <= e && e <= 3_000}) (d : int) (v : {v : int | 0 <= v && v <= 100}) (m : {m : int | N.is_line b g r c k w l lo hi e d v m})
    (k2 : int) (w2 : int) (l2 : (int * int * int) list) (lo2 : small) (hi2 : small) (e2 : {e : int | 0 <= e && e <= 3_000}) (d2 : int) (v2 : {v : int | 0 <= v && v <= 100}) (m2 : {m : int | N.is_line b g r c k2 w2 l2 lo2 hi2 e2 d2 v2 m}) :
    {u : unit | e = e2 && d = d2 && v = v2 && m = m2} =
  N.is_line_def b g r c k w l lo hi e d v m; N.is_line_def b g r c k2 w2 l2 lo2 hi2 e2 d2 v2 m2; let n = num b 2 - 1_981 in kerala_once b n k k2; let s = 10 * N.speed b g in
  N.is_way_def b g r w; N.is_way_def b g r w2; N.enough_def b g r w; N.enough_def b g r w2; N.enough_def b g r (w - 1); N.enough_def b g r (w2 - 1);
  (if w < w2 then up s w (w2 - 1) else if w2 < w then up s w2 (w - 1) else ());
  lags_once b g r c w 0 n l l2; lags_short b g r c w 0 n l; let a = N.lags_in l in
  N.middle_def a n lo hi; N.middle_def a n lo2 hi2; (if n <= 0 then () else begin same_place a n (Int.Refined.div (n + 1) 2) lo lo2; same_place a n (Int.Refined.div (n + 2) 2) hi hi2 end);
  let late (e : int) : {u : unit | N.late_enough b g r k lo hi e = (k <= e && N.enough b g r (e - k) && lo + hi <= 2 * (e - k + N.margin b g)) && N.enough b g r (e - k) = (1_599 - 2 * (num b 3 + r) <= s * (e - k))} = N.late_enough_def b g r k lo hi e; N.enough_def b g r (e - k) in
  late e; late (e - 1); late e2; late (e2 - 1);
  (if e < e2 then up s (e - k) (e2 - 1 - k) else if e2 < e then up s (e2 - k) (e - 1 - k) else ());
  outcome_once b g r c n e d m d2 m2
