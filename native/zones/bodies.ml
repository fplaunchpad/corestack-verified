(* The bodies of a map: their pixels, their numbers and their figures. *)
open Walk_spec
open Maps_spec
open Bodies_spec
open Borrow_iarray

(* {1 Reading the maps} *)

let[@inline] (get @ total) (s : string) (i : int) : {v : int | v = byte s i} =
  ghost_ (byte_def s i; Vox_iarray.at_outside (Vox_string_view.contents s) i);
  if 0 <= i && i < Vox_string_view.length s then code_of (Vox_string_view.get s i) else 0
let (length @ total) (s : string) : {v : int | v = size s && 0 <= v} = ghost_ (size_def s); Vox_string_view.length s

let rec (once @ total) (codes : string list) (i : int) : {b : bool | b = water_once codes i} =
  ghost_ (water_once_def codes i);
  match codes with [] -> false | s :: rest -> let c = get s i in ghost_ (is_water_def c); (2 <= c && c <= 4) || once rest i
let rec (always @ total) (codes : string list) (i : int) : {b : bool | b = known_always codes i} =
  ghost_ (known_always_def codes i);
  match codes with [] -> true | s :: rest -> let c = get s i in ghost_ (is_known_def c); (1 <= c && c <= 13) && always rest i

let (wet_at @ total) (g : maps) (codes : {l : string list | l === used g}) (i : int) : {b : bool | b = is_wet g i} =
  ghost_ (is_wet_def g i);
  get g.inside i <> 0 && once codes i && (match g.gap with Ignore -> true | Strict -> always codes i)

(* {1 Refusals} *)

let rec (have @ total) (n : Bigint.t) (codes : string list) : {b : bool | b = all_have n codes} =
  ghost_ (all_have_def n codes);
  match codes with [] -> true | s :: rest -> Bigint.equal (Bigint.of_int (length s)) n && have n rest
let rec (areas_ok @ total) (a : int iarray) (n : int) (k : {k : int | n <= k && areas_right a n = areas_right a k}) : {b : bool | b = areas_right a k} =
  ghost_ (areas_right_def a n);
  if 0 < n then begin let v = at a (n - 1) in if 1 <= v && v <= 2_000_000_000 then areas_ok a (n - 1) k else false end else true
[@@decreases let n : int = n in if 0 < n then n else 0]

let (refusal @ total) (g : maps) : {r : reason option | r === refused g} =
  ghost_ (refused_def g; fits_def g);
  let n = Reach.pixels g in
  match g.codes with
  | [] -> Some No_map
  | _ ->
    if not (1 <= g.rows && g.rows <= 50_000 && 1 <= g.cols && g.cols <= 50_000 && Iarray.length g.areas = g.rows
      && Bigint.equal (Bigint.of_int (length g.inside)) n && have n g.codes) then Some Do_not_fit
    else if not (Reach.steps_right g) then Some Bad_step else if not (Reach.in_range g) then Some Grid_out_of_range
    else if not (areas_ok g.areas g.rows g.rows) then Some Bad_pixel_area else if not (Reach.least_right g) then Some Bad_least else None

(* {1 A new array}  All its places hold [v]. It is copied from the front of [room], an array that the caller has made: a
   function that makes an array out of nothing has no proof that it ends. What stands in [room] does not matter. *)

let[@def] rec every_same (a : int iarray) (v : int) (n : int) = if 0 < n then at a (n - 1) = v && every_same a v (n - 1) else true
[@@decreases let n : int = n in if 0 < n then n else 0]
let rec (every_same_at @ total) (a : int iarray) (v : int) (n : {n : int | every_same a v n}) (i : {i : int | 0 <= i && i < n}) : {u : unit | at a i = v} =
  every_same_def a v n; if i = n - 1 then () else every_same_at a v (n - 1) i
[@@decreases let n : int = n in if 0 < n then n else 0]
let rec (every_same_put @ total) (a : int iarray) (v : int) (n : {n : int | every_same a v n}) (i : {i : int | n <= i}) : {u : unit | every_same (Vox_iarray.updated a i v) v n} =
  every_same_def a v n; every_same_def (Vox_iarray.updated a i v) v n;
  if 0 < n then begin Forest.at_put a i v (n - 1); every_same_put a v (n - 1) i end else ()
[@@decreases let n : int = n in if 0 < n then n else 0]
let rec (set_all @ total) (v : int) (n : int) (i : {i : int | 0 <= i && i <= n})
    (a : {a : int Owned_array.t | Iarray.length (Owned_array.contents a) = n && every_same (Owned_array.contents a) v i} @ unique) :
    {b : int Owned_array.t | Iarray.length (Owned_array.contents b) = n && every_same (Owned_array.contents b) v n} @ unique =
  if i = n then a
  else begin
    ghost_ (let c = Owned_array.contents (borrow_ a) in every_same_put c v i i; Forest.at_put c i v i; every_same_def (Vox_iarray.updated c i v) v (i + 1));
    set_all v n (i + 1) (Owned_array.set_int a i v) end
[@@decreases let n : int = n in let i : int = i in n - i]
let (blank @ total) (room : int iarray) (n : {n : int | 0 <= n && n <= Iarray.length room}) (v : int) : {a : int iarray | Iarray.length a = n && every_same a v n} =
  let a = if n = Iarray.length room then room else Vox_iarray.sub room 0 n in ghost_ (every_same_def a v 0);
  Owned_array.into_iarray (set_all v n 0 (Owned_array.of_iarray a))

(* {1 The wet pixels} *)

let rec (marked_put @ total) (g : maps) (m : int iarray) (n : {n : int | marked g m n}) (i : {i : int | n <= i}) (v : int) : {u : unit | marked g (Vox_iarray.updated m i v) n} =
  marked_def g m n; marked_def g (Vox_iarray.updated m i v) n;
  if 0 < n then begin Forest.at_put m i v (n - 1); marked_put g m (n - 1) i v end else ()
[@@decreases let n : int = n in if 0 < n then n else 0]
let rec (marked_at @ total) (g : maps) (m : int iarray) (n : {n : int | marked g m n}) (i : {i : int | 0 <= i && i < n}) :
    {u : unit | at m i = (if is_wet g i then i else -1)} =
  marked_def g m n; if i = n - 1 then () else marked_at g m (n - 1) i
[@@decreases let n : int = n in if 0 < n then n else 0]

let rec (mark @ total) (g : maps) (codes : {l : string list | l === used g}) (n : int) (i : {i : int | 0 <= i && i <= n})
    (a : {a : int Owned_array.t | Iarray.length (Owned_array.contents a) = n && marked g (Owned_array.contents a) i} @ unique) :
    {b : int Owned_array.t | Iarray.length (Owned_array.contents b) = n && marked g (Owned_array.contents b) n} @ unique =
  if i = n then a
  else begin
    let v = if wet_at g codes i then i else -1 in
    ghost_ (let c = Owned_array.contents (borrow_ a) in marked_put g c i i v; Forest.at_put c i v i; marked_def g (Vox_iarray.updated c i v) (i + 1));
    mark g codes n (i + 1) (Owned_array.set_int a i v)
  end
[@@decreases let n : int = n in let i : int = i in n - i]

let rec (own @ total) (g : maps) (m : Forest.map) (j : join) (w : int) (n : {n : int | n <= Iarray.length m && marked g m n}) : {u : unit | Forest.good m j w 0Z m n} =
  marked_def g m n; Forest.good_def m j w 0Z m n;
  if 0 < n then begin
    let i = n - 1 in Forest.wet_inside m i; Forest.link_def m j w 0Z i (at m i); reach_def m j w 0Z i i; own g m j w i end
  else ()
[@@decreases let n : int = n in if 0 < n then n else 0]

(* {1 One pass over the pixels for each figure} *)

type job = Sum of what | Low of axis | High of axis

let[@def] full (u : unit) = 4_000_000_000_000_000_000
let[@def] amount (g : maps) (what : what) (i : int) =
  match what with Number -> 1 | Rows -> row g.cols i | Columns -> col g.cols i | Areas -> at g.areas (row g.cols i) | East | North -> 0
let[@def] start (job : job) = match job with Sum _ -> 0 | Low _ -> 50_000 | High _ -> -1
(* [o] with one more pixel. A sum stops at [full]. *)
let[@def] with_one (g : maps) (job : job) (o : int) (i : int) =
  match job with
  | Sum what -> let s = o + amount g what i in if full () < s then full () else s
  | Low axis -> let p = place g axis i in if p < o then p else o
  | High axis -> let p = place g axis i in if o < p then p else o
let[@def] rec outcome (g : maps) (job : job) (a : int iarray) (b : int) (n : int) =
  if 0 < n then let o = outcome g job a b (n - 1) in if at a (n - 1) = b then with_one g job o (n - 1) else o else start job
[@@decreases let n : int = n in if 0 < n then n else 0]

(* The first [m] places of [t] are right for the first [n] pixels. *)
let[@def] rec holds (g : maps) (job : job) (a : int iarray) (n : int) (t : int iarray) (m : int) =
  if 0 < m then at t (m - 1) = outcome g job a (m - 1) n && holds g job a n t (m - 1) else true
[@@decreases let m : int = m in if 0 < m then m else 0]
let rec (holds_at @ total) (g : maps) (job : job) (a : int iarray) (n : int) (t : int iarray) (m : {m : int | holds g job a n t m}) (b : {b : int | 0 <= b && b < m}) :
    {u : unit | at t b = outcome g job a b n} =
  holds_def g job a n t m; if b = m - 1 then () else holds_at g job a n t (m - 1) b
[@@decreases let m : int = m in if 0 < m then m else 0]
(* After pixel [n], which has the number [k]. *)
let rec (holds_next @ total) (g : maps) (job : job) (a : int iarray) (n : {n : int | 0 <= n && n < Iarray.length a}) (t : int iarray) (m : {m : int | m <= Iarray.length t && holds g job a n t m})
    (k : {k : int | k = at a n}) (v : {v : int | k < 0 || Iarray.length t <= k || v = with_one g job (outcome g job a k n) n}) :
    {u : unit | holds g job a (n + 1) (Vox_iarray.updated t k v) m} =
  let s = Vox_iarray.updated t k v in
  holds_def g job a n t m; holds_def g job a (n + 1) s m;
  if 0 < m then begin outcome_def g job a (m - 1) (n + 1); Forest.at_put t k v (m - 1); holds_next g job a n t (m - 1) k v end else ()
[@@decreases let m : int = m in if 0 < m then m else 0]
let rec (holds_out @ total) (g : maps) (job : job) (a : int iarray) (n : {n : int | 0 <= n && n < Iarray.length a}) (t : int iarray) (m : {m : int | holds g job a n t m})
    (k : {k : int | k = at a n && (k < 0 || m <= k)}) : {u : unit | holds g job a (n + 1) t m} =
  holds_def g job a n t m; holds_def g job a (n + 1) t m;
  if 0 < m then begin outcome_def g job a (m - 1) (n + 1); holds_out g job a n t (m - 1) k end else ()
[@@decreases let m : int = m in if 0 < m then m else 0]
let rec (holds_start @ total) (g : maps) (job : job) (a : int iarray) (t : int iarray) (m : int)
    (same : ((b : {b : int | 0 <= b && b < m}) -> {u : unit | at t b = start job}) @ total) : {u : unit | holds g job a 0 t m} =
  holds_def g job a 0 t m; if 0 < m then begin outcome_def g job a (m - 1) 0; same (m - 1); holds_start g job a t (m - 1) (fun b -> same b) end else ()
[@@decreases let m : int = m in if 0 < m then m else 0]

let[@inline] (row_at @ total) (w : Forest.width) (i : int) : {r : int | r = row w i} = ghost_ (row_def w i); Int.Refined.div i w
let[@inline] (col_at @ total) (w : Forest.width) (i : int) : {r : int | r = col w i} = ghost_ (col_def w i); Int.Refined.rem i w
let[@inline] (one_more @ total) (g : {g : maps | 0 < g.cols && g.cols <= 50_000}) (job : job) (o : int) (i : int) : {v : int | v = with_one g job o i} =
  ghost_ (with_one_def g job o i; full_def ());
  match job with
  | Sum what ->
    ghost_ (amount_def g what i);
    let v = (match what with Number -> 1 | Rows -> row_at g.cols i | Columns -> col_at g.cols i | Areas -> at g.areas (row_at g.cols i) | East | North -> 0) in
    let s = o + v in if 4_000_000_000_000_000_000 < s then 4_000_000_000_000_000_000 else s
  | Low axis -> ghost_ (place_def g axis i); let p = (match axis with Down -> row_at g.cols i | Right -> col_at g.cols i) in if p < o then p else o
  | High axis -> ghost_ (place_def g axis i); let p = (match axis with Down -> row_at g.cols i | Right -> col_at g.cols i) in if o < p then p else o

let[@inline] (item @ total) (a : int iarray) (i : {i : int | 0 <= i && i < Iarray.length a}) : {v : int | v = at a i} =
  ghost_ (at_def a i); Iarray.Refined.get a i

let rec (run @ total) (g : {g : maps | 0 < g.cols && g.cols <= 50_000}) (job : job) (a : int iarray) (m : int) (n : {n : int | n = Iarray.length a}) (i : {i : int | 0 <= i && i <= n})
    (t : {t : int Owned_array.t | Iarray.length (Owned_array.contents t) = m && holds g job a i (Owned_array.contents t) m} @ unique) :
    {r : int Owned_array.t | Iarray.length (Owned_array.contents r) = m && holds g job a n (Owned_array.contents r) m} @ unique =
  if i = n then t
  else begin
    let k = item a i in
    if 0 <= k && k < m then begin
      let v = one_more g job (Trees.read (borrow_ t) k) i in
      ghost_ (let c = Owned_array.contents (borrow_ t) in holds_at g job a i c m k; holds_next g job a i c m k v; Vox_iarray.updated_length c k v);
      run g job a m n (i + 1) (Owned_array.set_int t k v) end
    else begin
      ghost_ (let c = Owned_array.contents (borrow_ t) in holds_out g job a i c m k);
      run g job a m n (i + 1) t end
  end
[@@decreases let n : int = n in let i : int = i in n - i]

(* The figure of the numbers 0 to [m - 1]. *)
let (tally @ total) (room : int iarray) (g : {g : maps | 0 < g.cols && g.cols <= 50_000}) (job : job) (a : int iarray) (m : {m : int | 0 <= m && m <= Iarray.length room}) :
    {t : int iarray | Iarray.length t = m && holds g job a (Iarray.length a) t m} =
  let s = start job in
  let t = blank room m s in
  ghost_ (holds_start g job a t m (fun b -> every_same_at t s m b));
  Owned_array.into_iarray (run g job a m (Iarray.length a) 0 (Owned_array.of_iarray t))

(* {1 From what a pass gives to the sums} *)

type good_maps = {g : maps | 1 <= g.rows && g.rows <= 50_000 && 1 <= g.cols && g.cols <= 50_000 && areas_right g.areas g.rows}

let rec (area_at @ total) (a : int iarray) (n : {n : int | areas_right a n}) (r : {r : int | 0 <= r && r < n}) : {u : unit | 1 <= at a r && at a r <= 2_000_000_000} =
  areas_right_def a n; if r = n - 1 then () else area_at a (n - 1) r
[@@decreases let n : int = n in if 0 < n then n else 0]

module In_map = struct
  open Bigint
  let[@def] inside (g : maps) (n : int) = of_int n <= of_int g.rows * of_int g.cols
  let (row_in @ total) (g : good_maps) (n : {n : int | Stdlib.( <= ) n 2_500_000_000 && inside g n}) (i : {i : int | Stdlib.( <= ) 0 i && Stdlib.( < ) i n}) :
      {u : unit | Stdlib.( <= ) 0 (row g.cols i) && Stdlib.( < ) (row g.cols i) g.rows && Stdlib.( <= ) 0 (col g.cols i) && Stdlib.( < ) (col g.cols i) g.cols} =
    Forest.place_is g.cols i; Forest.B.placed_def g.cols (row g.cols i) (col g.cols i) i; inside_def g n;
    if Stdlib.( < ) (row g.cols i) g.rows then () else ()
  let (inside_less @ total) (g : maps) (n : {n : int | inside g n}) (i : {i : int | Stdlib.( <= ) i n}) : {u : unit | inside g i} = inside_def g n; inside_def g i

  (* The largest value of a pixel. *)
  let[@def] top (what : what) = match what with Number -> 1Z | Rows -> 50_000Z | Columns -> 50_000Z | _ -> 2_000_000_000Z
  let[@def] capped (v : t) = if 4_000_000_000_000_000_000Z < v then 4_000_000_000_000_000_000Z else v
  let[@def] simple (what : what) = match what with East | North -> false | _ -> true

  let (amount_is @ total) (g : good_maps) (what : {w : what | simple w}) (n : {n : int | Stdlib.( <= ) n 2_500_000_000 && inside g n}) (i : {i : int | Stdlib.( <= ) 0 i && Stdlib.( < ) i n}) :
      {u : unit | of_int (amount g what i) = value g what i && 0Z <= value g what i && value g what i <= top what} =
    row_in g n i; amount_def g what i; value_def g what i; top_def what; simple_def what; area_at g.areas g.rows (row g.cols i)

  let rec (sum_is @ total) (g : good_maps) (what : {w : what | simple w}) (a : int iarray) (b : int) (n : {n : int | Stdlib.( <= ) 0 n && Stdlib.( <= ) n 2_500_000_000 && inside g n}) :
      {u : unit | of_int (outcome g (Sum what) a b n) = capped (total g what a b n) && 0Z <= total g what a b n && total g what a b n <= top what * of_int n
        && total g what a b n <= top what * total g Number a b n && total g Number a b n <= of_int n && 0Z <= total g Number a b n} =
    outcome_def g (Sum what) a b n; total_def g what a b n; total_def g Number a b n; start_def (Sum what);
    if Stdlib.( = ) n 0 then begin capped_def 0Z; top_def what end
    else begin
      let i = Stdlib.( - ) n 1 in
      let o = outcome g (Sum what) a b i in
      inside_less g n i; sum_is g what a b i; amount_is g what n i; value_def g Number i; top_def what;
      with_one_def g (Sum what) o i; full_def (); capped_def (total g what a b i); capped_def (total g what a b n) end
  [@@decreases let n : int = n in n]

  (* The mean of the centres is found from the sums of rows and columns. *)
  let rec (centres @ total) (g : maps) (a : int iarray) (b : int) (n : int) :
      {u : unit | total g East a b n = (2Z * g.x0 + g.dx) * total g Number a b n + 2Z * g.dx * total g Columns a b n
        && total g North a b n = (2Z * g.y0 - g.dy) * total g Number a b n - 2Z * g.dy * total g Rows a b n} =
    total_def g East a b n; total_def g North a b n; total_def g Number a b n; total_def g Columns a b n; total_def g Rows a b n;
    if Stdlib.( < ) 0 n then begin
      let i = Stdlib.( - ) n 1 in centres g a b i;
      value_def g East i; value_def g North i; value_def g Number i; value_def g Columns i; value_def g Rows i end
    else ()
  [@@decreases let n : int = n in if Stdlib.( < ) 0 n then n else 0]
end

let rec (lowest_is @ total) (g : maps) (axis : axis) (a : int iarray) (b : int) (n : int) : {u : unit | outcome g (Low axis) a b n = lowest g axis a b n} =
  outcome_def g (Low axis) a b n; lowest_def g axis a b n; start_def (Low axis);
  if 0 < n then begin lowest_is g axis a b (n - 1); with_one_def g (Low axis) (outcome g (Low axis) a b (n - 1)) (n - 1) end else ()
[@@decreases let n : int = n in if 0 < n then n else 0]
let rec (highest_is @ total) (g : maps) (axis : axis) (a : int iarray) (b : int) (n : int) : {u : unit | outcome g (High axis) a b n = highest g axis a b n} =
  outcome_def g (High axis) a b n; highest_def g axis a b n; start_def (High axis);
  if 0 < n then begin highest_is g axis a b (n - 1); with_one_def g (High axis) (outcome g (High axis) a b (n - 1)) (n - 1) end else ()
[@@decreases let n : int = n in if 0 < n then n else 0]

(* {1 The numbers} *)

let rec (numbered_put @ total) (g : maps) (first : int iarray) (a : int iarray) (n : {n : int | numbered g first a n}) (i : {i : int | n <= i}) (v : int) :
    {u : unit | numbered g first (Vox_iarray.updated a i v) n} =
  numbered_def g first a n; numbered_def g first (Vox_iarray.updated a i v) n;
  if 0 < n then begin Forest.at_put a i v (n - 1); numbered_put g first a (n - 1) i v end else ()
[@@decreases let n : int = n in if 0 < n then n else 0]
let rec (numbered_at @ total) (g : maps) (first : int iarray) (a : int iarray) (n : {n : int | numbered g first a n}) (i : {i : int | 0 <= i && i < n}) :
    {u : unit | at a i = number g first i} =
  numbered_def g first a n; if i = n - 1 then () else numbered_at g first a (n - 1) i
[@@decreases let n : int = n in if 0 < n then n else 0]
let rec (before_small @ total) (g : maps) (first : int iarray) (p : int) : {u : unit | 0 <= before g first p && (before g first p <= p || p < 0)} =
  before_def g first p; if 0 < p then before_small g first (p - 1) else ()
[@@decreases let p : int = p in if 0 < p then p else 0]

(* [counts] has the number of pixels for each first pixel. *)
let[@def] whole (g : maps) (m : int iarray) (k : Bigint.t) (first : int iarray) (n : int) =
  n <= 2_500_000_000 && n = Iarray.length first && Iarray.length m = n && Forest.is_first m g.join g.cols k first && In_map.inside g n

type numbers = { given : int Owned_array.t; bodies : int @@ aliased }

let rec (give @ total) (g : good_maps) (m : Forest.map @ ghost) (k : Bigint.t @ ghost) (first : int iarray) (n : {n : int | whole g m k first n})
    (counts : {t : int iarray | Iarray.length t = n && holds g (Sum Number) first n t n}) (i : {i : int | 0 <= i && i <= n}) (next : {v : int | v = before g first i})
    (a : {a : int Owned_array.t | Iarray.length (Owned_array.contents a) = n && numbered g first (Owned_array.contents a) i} @ unique) :
    {b : numbers | Iarray.length (Owned_array.contents b.given) = n && numbered g first (Owned_array.contents b.given) n && b.bodies = before g first n} @ unique =
  if i = n then { given = a; bodies = next }
  else begin
    ghost_ (whole_def g m k first n);
    let p = item first i in
    ghost_ (Forest.first_is m g.join g.cols k first i; number_def g first i; stays_def g first p; before_def g first (i + 1); before_small g first i; stays_def g first i);
    if p = i then begin
      ghost_ (holds_at g (Sum Number) first n counts n i; In_map.simple_def Number; In_map.sum_is g Number first i n; In_map.capped_def (total g Number first i n));
      let stay = Bigint.( <= ) g.least (Bigint.of_int (item counts i)) in
      let v = if stay then next else -1 in
      ghost_ (let c = Owned_array.contents (borrow_ a) in numbered_put g first c i i v; Forest.at_put c i v i; numbered_def g first (Vox_iarray.updated c i v) (i + 1));
      give g m k first n counts (i + 1) (if stay then next + 1 else next) (Owned_array.set_int a i v)
    end else begin
      let v = if p < 0 then -1 else Trees.read (borrow_ a) p in
      ghost_ (let c = Owned_array.contents (borrow_ a) in
        (if 0 <= p then begin numbered_at g first c i p; number_def g first p end else ());
        numbered_put g first c i i v; Forest.at_put c i v i; numbered_def g first (Vox_iarray.updated c i v) (i + 1));
      give g m k first n counts (i + 1) next (Owned_array.set_int a i v)
    end
  end
[@@decreases let n : int = n in let i : int = i in n - i]

(* {1 The list of bodies} *)

type table = { numbers_ : int iarray; rows_ : int iarray; columns_ : int iarray; areas_ : int iarray;
               low_ : int iarray; high_ : int iarray; left_ : int iarray; right_ : int iarray }
let[@def] table_right (g : maps) (a : int iarray) (t : table) (m : int) =
  let n = Iarray.length a in
  Iarray.length t.numbers_ = m && Iarray.length t.rows_ = m && Iarray.length t.columns_ = m && Iarray.length t.areas_ = m
  && Iarray.length t.low_ = m && Iarray.length t.high_ = m && Iarray.length t.left_ = m && Iarray.length t.right_ = m
  && holds g (Sum Number) a n t.numbers_ m && holds g (Sum Rows) a n t.rows_ m && holds g (Sum Columns) a n t.columns_ m && holds g (Sum Areas) a n t.areas_ m
  && holds g (Low Down) a n t.low_ m && holds g (High Down) a n t.high_ m && holds g (Low Right) a n t.left_ m && holds g (High Right) a n t.right_ m

let (table @ total) (room : int iarray) (g : good_maps) (a : int iarray) (m : {m : int | 0 <= m && m <= Iarray.length room}) : {t : table | table_right g a t m} =
  let t = { numbers_ = tally room g (Sum Number) a m; rows_ = tally room g (Sum Rows) a m; columns_ = tally room g (Sum Columns) a m; areas_ = tally room g (Sum Areas) a m;
            low_ = tally room g (Low Down) a m; high_ = tally room g (High Down) a m; left_ = tally room g (Low Right) a m; right_ = tally room g (High Right) a m } in
  ghost_ (table_right_def g a t m); t

let (body_of @ total) (g : good_maps) (a : {a : int iarray | Iarray.length a <= 2_500_000_000 && In_map.inside g (Iarray.length a)}) (m : int) (t : {t : table | table_right g a t m})
    (b : {b : int | 0 <= b && b < m}) : {r : body | body_is g a b r} =
  let n = ghost_ (Iarray.length a) in
  ghost_ (table_right_def g a t m;
    holds_at g (Sum Number) a n t.numbers_ m b; holds_at g (Sum Rows) a n t.rows_ m b; holds_at g (Sum Columns) a n t.columns_ m b; holds_at g (Sum Areas) a n t.areas_ m b;
    holds_at g (Low Down) a n t.low_ m b; holds_at g (High Down) a n t.high_ m b; holds_at g (Low Right) a n t.left_ m b; holds_at g (High Right) a n t.right_ m b;
    In_map.simple_def Number; In_map.simple_def Rows; In_map.simple_def Columns; In_map.simple_def Areas;
    In_map.top_def Number; In_map.top_def Rows; In_map.top_def Columns; In_map.top_def Areas;
    In_map.sum_is g Number a b n; In_map.sum_is g Rows a b n; In_map.sum_is g Columns a b n; In_map.sum_is g Areas a b n; In_map.centres g a b n;
    lowest_is g Down a b n; highest_is g Down a b n; lowest_is g Right a b n; highest_is g Right a b n;
    In_map.capped_def (total g Number a b n); In_map.capped_def (total g Rows a b n); In_map.capped_def (total g Columns a b n); In_map.capped_def (total g Areas a b n);
    Figure.too_large_def (total g Areas a b n); Figure.most_def ());
  let p = item t.numbers_ b in
  let area = Bigint.of_int (item t.areas_ b) in
  ghost_ (Figure.too_large_def area);
  let r =
    if Figure.wider g g.dx (item t.left_ b) (item t.right_ b) || Figure.wider g g.dy (item t.low_ b) (item t.high_ b) then Too_wide p
    else if Figure.too_large area then Too_large p
    else begin
      let k = Bigint.of_int p in
      let east = Bigint.( (2Z * g.x0 + g.dx) * k + 2Z * g.dx * of_int (item t.columns_ b)) in
      let north = Bigint.( (2Z * g.y0 - g.dy) * k - 2Z * g.dy * of_int (item t.rows_ b)) in
      Body (p, { area; x = Figure.mean g east k; y = Figure.mean g north k }) end in
  ghost_ (body_is_def g a b r); r

let rec (bodies_from @ total) (g : good_maps) (a : {a : int iarray | Iarray.length a <= 2_500_000_000 && In_map.inside g (Iarray.length a)}) (m : int) (t : {t : table | table_right g a t m})
    (b : {b : int | 0 <= b && b <= m}) (l : {l : body list | listed g a b l m}) : {l : body list | listed g a 0 l m} =
  if b = 0 then l
  else begin
    let r = body_of g a m t (b - 1) in ghost_ (listed_def g a (b - 1) (r :: l) m); bodies_from g a m t (b - 1) (r :: l) end
[@@decreases let b : int = b in b]

(* {1 The whole} *)

(* [room] is any array with a place for each pixel. *)
let (find_bodies @ total) (g : maps) (room : {room : int iarray | size g.inside <= Iarray.length room}) : {r : answer | right g r} =
  ghost_ (refused_def g; fits_def g);
  match refusal g with
  | Some why -> ghost_ (right_def g (Refused why)); Refused why
  | None ->
    let n = length g.inside in
    ghost_ (Reach.pixels_def g; In_map.inside_def g n);
    let codes = used g in
    let a = blank room n (-1) in
    ghost_ (marked_def g a 0);
    let map = Owned_array.into_iarray (mark g codes n 0 (Owned_array.of_iarray a)) in
    ghost_ (own g map g.join g.cols n);
    let found = Trees.firsts map g.join g.cols in
    let first = found.first in
    ghost_ (Forest.first_is map g.join g.cols found.steps first 0; whole_def g map found.steps first n; before_def g first 0; numbered_def g first a 0; before_small g first n);
    let counts = tally room g (Sum Number) first n in
    let { given; bodies = m } = give g (ghost_ map) (ghost_ found.steps) first n counts 0 0 (Owned_array.of_iarray a) in
    let numbers = Owned_array.into_iarray given in
    let t = table room g numbers m in
    ghost_ (listed_def g numbers m [] m);
    let l = bodies_from g numbers m t m [] in
    let r = { numbers; bodies = l; map = ghost_ map; first = ghost_ first; steps = ghost_ found.steps } in
    ghost_ (found_right_def g r; right_def g (Found r));
    Found r
