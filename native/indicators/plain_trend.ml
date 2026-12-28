(* The trend is the one of [plain.ml], for every list of up to 260 places. *)
open Values
open Plain

type size = {n : int | 0 <= n && n <= 260}

(* {1 Sums} *)

(* The last place comes off as the first does. *)
let rec (last @ total) (ok : (int -> bool) @ total stateless) (x : (int -> int) @ total stateless) (i : {i : int | 0 <= i}) (n : {n : int | i < n}) :
    {u : unit | Bigint.equal (add ok x i n) (Bigint.add (add ok x i (n - 1)) (if ok (n - 1) then Bigint.of_int (x (n - 1)) else 0Z))} =
  add_def ok x i n; add_def ok x i (n - 1); add_def ok x n n;
  if i = n - 1 then () else last ok x (i + 1) n
[@@decreases let i : int = i in let n : int = n in n - i]

let (last_number @ total) (ok : (int -> bool) @ total stateless) (i : {i : int | 0 <= i}) (n : {n : int | i < n}) :
    {u : unit | Bigint.equal (number ok i n) (Bigint.add (number ok i (n - 1)) (if ok (n - 1) then 1Z else 0Z))} =
  number_def ok i n; number_def ok i (n - 1); single_def (n - 1); last ok single i n

let (none @ total) (ok : (int -> bool) @ total stateless) (i : int) (n : {n : int | n <= i}) : {u : unit | Bigint.equal (number ok i n) 0Z} =
  number_def ok i n; add_def ok single i n

(* {1 S} *)

let (step_plain @ total) (r : range) (a : int iarray) (i : int) (j : {j : int | known r a i = (item a i <> -1_000_000_000_000) && known r a j = (item a j <> -1_000_000_000_000)}) :
    {u : unit | Tools.step r a i j = (if ((higher a) i) j then 1 else 0) - (if ((lower a) i) j then 1 else 0)} =
  Tools.step_def r a i j; higher_def a i j; lower_def a i j; both_def a a i; both_def a a j

(* One place more adds its steps from all places before it. *)
let rec (grows @ total) (r : range) (a : int iarray) (n : {n : int | 0 <= n && n < 260})
    (each : ((y : {y : int | 0 <= y && y <= n}) -> {u : unit | known r a y = (item a y <> -1_000_000_000_000)}) @ total) (i : {i : int | 0 <= i && i <= n}) :
    {u : unit | Bigint.equal (Bigint.add (balance a i (n + 1)) (Bigint.of_int (Tools.steps_to r a n i))) (Bigint.add (balance a i n) (Bigint.of_int (Tools.steps_to r a n n)))} =
  balance_def a i (n + 1); balance_def a i n;
  if i = n then begin
    balance_def a (n + 1) (n + 1); none ((higher a) n) (n + 1) (n + 1); none ((lower a) n) (n + 1) (n + 1)
  end else begin
    grows r a n (fun y -> each y) (i + 1);
    Tools.steps_to_def r a n (i + 1); Laws.steps_range r a n i; Laws.steps_range r a n (i + 1);
    each i; each n; step_plain r a i n;
    last_number ((higher a) i) (i + 1) (n + 1); last_number ((lower a) i) (i + 1) (n + 1)
  end
[@@decreases let i : int = i in let n : int = n in n - i]

let rec (s_plain @ total) (r : range) (a : int iarray) (n : size)
    (each : ((y : {y : int | 0 <= y && y < n}) -> {u : unit | known r a y = (item a y <> -1_000_000_000_000)}) @ total) :
    {u : unit | Bigint.equal (Bigint.of_int (Tools.s r a n)) (balance a 0 n)} =
  Tools.s_def r a n; balance_def a 0 n;
  if n = 0 then () else begin
    s_plain r a (n - 1) (fun y -> each y); grows r a (n - 1) (fun y -> each y) 0;
    Tools.steps_to_def r a (n - 1) 0; Laws.s_range r a (n - 1); Laws.steps_range r a (n - 1) (n - 1)
  end
[@@decreases let n : int = n in n]

(* {1 V} *)

let rec (count_plain @ total) (r : range) (a : int iarray) (n : size)
    (each : ((y : {y : int | 0 <= y && y < n}) -> {u : unit | known r a y = (item a y <> -1_000_000_000_000)}) @ total) :
    {u : unit | Bigint.equal (Bigint.of_int (Means.count r a 0 n)) (number (here a) 0 n) && 0 <= Means.count r a 0 n && Means.count r a 0 n <= n} =
  Means.count_def r a 0 n; none (here a) 0 0;
  if n = 0 then () else begin count_plain r a (n - 1) (fun y -> each y); each (n - 1); here_def a (n - 1); last_number (here a) 0 n end
[@@decreases let n : int = n in n]

let rec (alike_plain @ total) (r : range) (a : int iarray) (x : int) (n : size)
    (each : ((y : {y : int | 0 <= y && y < n}) -> {u : unit | known r a y = (item a y <> -1_000_000_000_000)}) @ total) :
    {u : unit | Bigint.equal (Bigint.of_int (Tools.alike r a x n)) (number ((equal_to a) x) 0 n) && 0 <= Tools.alike r a x n && Tools.alike r a x n <= n} =
  Tools.alike_def r a x n; none ((equal_to a) x) 0 0;
  if n = 0 then () else begin alike_plain r a x (n - 1) (fun y -> each y); each (n - 1); here_def a (n - 1); equal_to_def a x (n - 1); last_number ((equal_to a) x) 0 n end
[@@decreases let n : int = n in n]

module Parts = struct
  open Bigint

  (* (t - 1)(2t + 5): what each of the [t] values of a group takes off. *)
  let[@def] share (t : int) = (of_int t - of_int 1) * (of_int 2 * of_int t + of_int 5)

  let (whole @ total) (t : int) : {u : unit | Tools.Big.spread t = of_int t * share t} = share_def t; Tools.Big.spread_def t

  let (excess_is @ total) (c : int) (t : int) : {u : unit | Exactly.excess (of_int c) (of_int t) = share c - share t} =
    Exactly.excess_def (of_int c) (of_int t); share_def c; share_def t
end

(* The first place of each value, before [k], and what one value of its group takes off, as often as
   the value stands before [i]. *)
let[@def] rec so_far (r : range) (a : int iarray) (n : int) (k : int) (i : int) =
  if 0 < k then
    Bigint.add (so_far r a n (k - 1) i)
      (if known r a (k - 1) && Tools.alike r a (item a (k - 1)) (k - 1) = 0 then
         Bigint.mul (Parts.share (Tools.alike r a (item a (k - 1)) n)) (Bigint.of_int (Tools.alike r a (item a (k - 1)) i))
       else 0Z)
  else 0Z
[@@decreases let k : int = k in if 0 < k then k else 0]

(* The same, one for each value before [i]. *)
let[@def] rec by_value (r : range) (a : int iarray) (n : int) (i : int) =
  if 0 < i then Bigint.add (by_value r a n (i - 1)) (if known r a (i - 1) then Parts.share (Tools.alike r a (item a (i - 1)) n) else 0Z) else 0Z
[@@decreases let i : int = i in if 0 < i then i else 0]

let rec (alike_range @ total) (r : range) (a : int iarray) (x : int) (n : size) : {u : unit | 0 <= Tools.alike r a x n && Tools.alike r a x n <= n} =
  Tools.alike_def r a x n;
  if n = 0 then () else alike_range r a x (n - 1)
[@@decreases let n : int = n in n]

let rec (one_place_more @ total) (r : range) (a : int iarray) (n : size) (i : {i : int | 0 <= i && i < n}) (k : {k : int | 0 <= k && k <= i}) :
    {u : unit | Bigint.equal (so_far r a n k (i + 1))
      (Bigint.add (so_far r a n k i) (if known r a i && 0 < Tools.alike r a (item a i) k then Parts.share (Tools.alike r a (item a i) n) else 0Z))} =
  so_far_def r a n k i; so_far_def r a n k (i + 1); Tools.alike_def r a (item a i) k; alike_range r a (item a i) k;
  if k = 0 then () else begin
    one_place_more r a n i (k - 1); alike_range r a (item a i) (k - 1);
    Tools.alike_def r a (item a (k - 1)) (i + 1); alike_range r a (item a (k - 1)) i
  end
[@@decreases let k : int = k in k]

let rec (groups_by_value @ total) (r : range) (a : int iarray) (n : size) (i : {i : int | 0 <= i && i <= n}) :
    {u : unit | Bigint.equal (so_far r a n i i) (by_value r a n i)} =
  so_far_def r a n i i; by_value_def r a n i;
  if i = 0 then () else begin
    groups_by_value r a n (i - 1); one_place_more r a n (i - 1) (i - 1);
    Tools.alike_def r a (item a (i - 1)) i; alike_range r a (item a (i - 1)) (i - 1)
  end
[@@decreases let i : int = i in i]

let rec (ties_so_far @ total) (r : range) (a : int iarray) (n : size) (k : {k : int | 0 <= k && k <= n}) :
    {u : unit | Bigint.equal (Tools.ties r a n k) (so_far r a n k n)} =
  Tools.ties_def r a n k; so_far_def r a n k n;
  if k = 0 then () else begin ties_so_far r a n (k - 1); Parts.whole (Tools.alike r a (item a (k - 1)) n) end
[@@decreases let k : int = k in k]

let rec (variance_from @ total) (r : range) (a : int iarray) (n : size)
    (each : ((y : {y : int | 0 <= y && y < n}) -> {u : unit | known r a y = (item a y <> -1_000_000_000_000)}) @ total) (i : {i : int | 0 <= i && i <= n}) :
    {u : unit | Bigint.equal (Bigint.add (variance a i n) (by_value r a n n))
      (Bigint.add (Bigint.mul (Parts.share (Means.count r a 0 n)) (number (here a) i n)) (by_value r a n i))} =
  variance_def a i n; number_def (here a) i n; add_def (here a) single i n;
  if i = n then () else begin
    variance_from r a n (fun y -> each y) (i + 1); number_def (here a) (i + 1) n; single_def i;
    by_value_def r a n (i + 1); each i; here_def a i;
    count_plain r a n (fun y -> each y); alike_plain r a (item a i) n (fun y -> each y);
    Parts.excess_is (Means.count r a 0 n) (Tools.alike r a (item a i) n)
  end
[@@decreases let i : int = i in let n : int = n in n - i]

let (v_plain @ total) (r : range) (a : int iarray) (n : size)
    (each : ((y : {y : int | 0 <= y && y < n}) -> {u : unit | known r a y = (item a y <> -1_000_000_000_000)}) @ total) :
    {u : unit | Bigint.equal (Tools.v r a n) (variance a 0 n)} =
  Tools.v_def r a n; variance_from r a n (fun y -> each y) 0; by_value_def r a n 0; groups_by_value r a n n; ties_so_far r a n n;
  count_plain r a n (fun y -> each y); Parts.whole (Means.count r a 0 n)

(* {1 The answer} *)

module Answer = struct
  open Bigint

  let (same @ total) (c : int) (s : int) (v : t) (crit : int) :
      {u : unit | of_int (Exactly.judge (of_int c) (of_int s) v crit)
        = (if of_int c < of_int 5 then of_int (-1_000_000_000_000) else if of_int s = of_int 0 then of_int 0 else if Tools.Big.by_chance s v crit then of_int 0
           else if of_int s > of_int 0 then of_int 1 else of_int (-1))} =
    Exactly.judge_def (of_int c) (of_int s) v crit; Exactly.beyond_def (of_int s) v crit; Exactly.beyond_def (~- (of_int s)) v crit; Tools.Big.by_chance_def s v crit
end

(* For every list, every length up to 260 and every limit of the test. *)
let (trend_plain @ total) (r : range) (a : int iarray) (n : size) (crit : int)
    (each : ((y : {y : int | 0 <= y && y < n}) -> {u : unit | known r a y = (item a y <> -1_000_000_000_000)}) @ total) :
    {u : unit | Tools.trend r a n crit = trend a n crit} =
  let _gone : {m : int | m = Tools.missing && m = -1_000_000_000_000} = Tools.missing in
  Tools.trend_def r a n crit; trend_def a n crit;
  count_plain r a n (fun y -> each y); s_plain r a n (fun y -> each y); v_plain r a n (fun y -> each y);
  Answer.same (Means.count r a 0 n) (Tools.s r a n) (Tools.v r a n) crit
