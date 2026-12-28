(* The definition against further words of the rule: what a bin holds, which class is nearest, what
   the lists have, and what happens when the amount is all the room. *)
open Values
open Risk_spec
open Tables

(* {1 Section 4} *)

(* Bin [k] holds the distances from low + 25k up to, but not including, low + 25(k + 1). *)
let (bin_holds @ total) (m : maps) (low : {low : int | 0 <= low}) (i : {i : int | lost_in_all m i && low <= item m.d1 i && item m.d1 i <= 100_000})
    (k : {k : int | 0 <= k && k <= 4_000}) :
    {u : unit | (((bin m) low) i = k) = (low + 25 * k <= item m.d1 i && item m.d1 i < low + 25 * (k + 1))} =
  ghost_ (bin_def m low i)

(* The smallest distance is that of a lost pixel. That none is smaller is [Threshold.least_below]. *)
let rec (least_place @ total) (m : maps) (n : {n : int | 0 <= n && 1 <= losses m.inside m.s1 m.s3 n}) :
    {i : int | 0 <= i && i < n && lost_in_all m i && item m.d1 i = least m n} =
  ghost_ (least_def m n; losses_def m.inside m.s1 m.s3 n; lost_in_all_def m (n - 1));
  if Threshold.is_lost m.inside m.s1 m.s3 (n - 1) then begin
    ghost_ (Threshold.losses_range m.inside m.s1 m.s3 (n - 1));
    if (let d = get m.d1 (n - 1) in n = 1 || d = least m n) then begin ghost_ (losses_def m.inside m.s1 m.s3 0); n - 1 end else least_place m (n - 1)
  end else least_place m (n - 1)
[@@decreases let n : int = n in n]

(* {1 Section 6} *)

(* A pair of class and division has one number, and a number one pair. *)
let (one_number @ total) (c : cls) (g : {g : int | 0 <= g && g <= 999}) (d : cls) (h : {h : int | 0 <= h && h <= 999}) :
    {u : unit | (number c g = number d h) = (c = d && g = h)} =
  ghost_ (number_def c g; number_def d h)

(* A class is in the table as soon as one division has it. *)
let rec (one_division @ total) (s : ready) (c : cls) (g : {g : int | 0 <= g && g <= 1000}) (h : {h : int | 0 <= h && h < g && 1 <= all_of s (number c h)}) :
    {u : unit | 1 <= class_all s c g} =
  ghost_ (class_all_def s c g; region_range s (number c (g - 1)); class_sums s c (g - 1); if h = g - 1 then () else one_division s c (g - 1) h)
[@@decreases let g : int = g in g]

(* [gap] = 1: no class of the table is nearer, and of two equally near the higher one is taken. *)
let (nearest @ total) (s : {s : stage | s.choice = 1}) (c : cls) (j : {j : cls | j <> c && in_table s j}) :
    {u : unit | (let e = instead s c in
      1 <= e && e <= 30 && in_table s e
      && (let near = if e < c then c - e else e - c in let far = if j < c then c - j else j - c in near < far || (near = far && j <= e)))} =
  ghost_ (instead_def s c; upwards_is s (c + 1) j; downwards_is s (c - 1) j)

(* [gap] = 2: the nearest class above, or the nearest below when there is none above. *)
let (next_higher @ total) (s : {s : stage | s.choice = 2}) (c : cls) (j : {j : cls | j <> c && in_table s j}) :
    {u : unit | (let e = instead s c in 1 <= e && e <= 30 && in_table s e && (if c < j then c < e && e <= j else c < e || j <= e))} =
  ghost_ (instead_def s c; upwards_is s (c + 1) j; downwards_is s (c - 1) j)

(* [gap] = 0: none. *)
let (refused @ total) (s : {s : stage | s.choice = 0}) (c : int) : {u : unit | instead s c = 0} = ghost_ (instead_def s c)

(* The lines of the fitted table rise by class and then division, from region [r] on. *)
let[@def] rec rising (r : int) (l : entry list) =
  match l with [] -> true | h :: t -> r <= number h.cls h.div && number h.cls h.div < 30_000 && rising (number h.cls h.div + 1) t

let rec (rising_from @ total) (r : int) (q : {q : int | r <= q}) (l : {l : entry list | rising q l}) : {u : unit | rising r l} =
  ghost_ (rising_def r l; rising_def q l)

let rec (table_rises @ total) (s : stage) (r : {r : int | 0 <= r && r <= 30_000}) : {u : unit | rising r (table s r)} =
  ghost_ (table_def s r; rising_def r (table s r);
    if r = 30_000 then () else begin region_back r; table_rises s (r + 1); rising_from r (r + 1) (table s (r + 1)) end)
[@@decreases let r : int = r in 30_000 - r]

(* A region is in the table when a pixel of it is counted, and with its numbers. *)
let[@def] rec listed (e : entry) (l : entry list) = match l with [] -> false | h :: t -> (h.cls = e.cls && h.div = e.div && h.losses = e.losses && h.counted = e.counted) || listed e t

let rec (table_has @ total) (s : stage) (r : {r : int | 0 <= r && r < 30_000}) (e : entry) :
    {u : unit | listed e (table s r) = (let q = number e.cls e.div in
      r <= q && q < 30_000 && class_in q = e.cls && division_in q = e.div && 1 <= all_of s q && e.losses = lost_of s q && e.counted = all_of s q)} =
  ghost_ (table_def s r; listed_def e (table s r); region_back r; let q = number e.cls e.div in number_def e.cls e.div; class_in_def q; division_in_def q; class_in_def r; division_in_def r;
    if r = 29_999 then begin table_def s 30_000; listed_def e (table s 30_000) end else table_has s (r + 1) e)
[@@decreases let r : int = r in 30_000 - r]

(* {1 Section 7: the amount is all the room} *)

let[@def] rec all_full (x : Real.t) (p : share list) : bool @ ghost = ghost_ (
  match p with [] -> true | h :: t -> (h.l = 0 || exact x h.l h.a === Real.of_bigint 625_000_000Z) && all_full x t)

let rec (full_room @ total) (x : {x : Real.t | Real.le (Real.of_bigint 0Z) x}) (p : {p : share list | Spreading.fair p}) :
    {u : unit | Real.le (exact_sum x p) (Real.of_bigint (room p)) && (if exact_sum x p === Real.of_bigint (room p) then all_full x p else true)} =
  ghost_ (exact_sum_def x p; room_def p; Spreading.fair_def p; all_full_def x p;
    match p with
    | [] -> ()
    | h :: t ->
      let a = h.a in
      let _ : {u : unit | 1 <= a} = () in
      full_room x t; Laws.exact_range x h.l a; exact_def x h.l a;
      let n = Real.of_bigint (Bigint.of_int h.n) in
      let e = exact x h.l a in
      let top = Real.of_bigint 625_000_000Z in
      let _ : {u : unit | Real.le (Real.mul n e) (Real.mul n top) && (e === top || Real.lt (Real.mul n e) (Real.mul n top))} = () in
      let _ : {u : unit | h.l <> 0 || Real.mul n e === Real.of_bigint 0Z} = () in
      ())
