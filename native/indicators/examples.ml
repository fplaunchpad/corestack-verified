(* Small examples of the definitions, proved in numbers. The other examples of the rule are run by [edges.ml].

   Laws and code can agree on a definition with a wrong number in it. For the trend these examples stand
   in the way, since there the code runs the definition. *)
open Values
open Tools

let near : {r : range | r.low = -100 && r.high = 100} = { low = -100; high = 100 }

(* {1 Trend}  1, 1, 2, 3, 4 and 4, 3, 2, 1, 1: S is 9 and -9, V is 300 - 18. *)

let up : int iarray = [: 1; 1; 2; 3; 4 :]
let down : int iarray = [: 4; 3; 2; 1; 1 :]

let (values @ total) () : {u : unit | item up 0 = 1 && item up 1 = 1 && item up 2 = 2 && item up 3 = 3 && item up 4 = 4
    && item down 0 = 4 && item down 1 = 3 && item down 2 = 2 && item down 3 = 1 && item down 4 = 1 && Iarray.length up = 5 && Iarray.length down = 5} =
  item_def up 0; item_def up 1; item_def up 2; item_def up 3; item_def up 4;
  item_def down 0; item_def down 1; item_def down 2; item_def down 3; item_def down 4

type place = {i : int | 0 <= i && i < 5}
type few = {n : int | 0 <= n && n <= 5}

let (there @ total) (i : place) : {u : unit | known near up i && known near down i} =
  values (); known_def near up i; known_def near down i; present_def near (item up i); present_def near (item down i);
  if i = 0 || i = 1 || i = 2 || i = 3 then () else ()

let rec (counts @ total) (n : few) : {u : unit | Means.count near up 0 n = n && Means.count near down 0 n = n} =
  Means.count_def near up 0 n; Means.count_def near down 0 n;
  if n = 0 then () else begin there (n - 1); counts (n - 1) end
[@@decreases let n : int = n in n]

let rec (steps @ total) (j : place) (i : {i : int | 0 <= i && i <= j}) :
    {u : unit | steps_to near up j i = (if j = 1 && i = 1 then 0 else i) && steps_to near down j i = (if j = 4 && i = 4 then -3 else -i)} =
  steps_to_def near up j i; steps_to_def near down j i;
  if i = 0 then () else begin
    values (); steps j (i - 1); there j; there (i - 1); step_def near up (i - 1) j; step_def near down (i - 1) j;
    if j = 1 || j = 2 || j = 3 then () else ()
  end
[@@decreases let i : int = i in i]

let rec (sums @ total) (n : few) :
    {u : unit | s near up n = (if n < 3 then 0 else if n = 3 then 2 else if n = 4 then 5 else 9)
      && s near down n = (if n < 2 then 0 else if n = 2 then -1 else if n = 3 then -3 else if n = 4 then -6 else -9)} =
  s_def near up n; s_def near down n;
  if n = 0 then () else begin steps (n - 1) (n - 1); sums (n - 1) end
[@@decreases let n : int = n in n]

let rec (groups @ total) (x : {x : int | 1 <= x && x <= 4}) (n : few) :
    {u : unit | alike near up x n = (if n <= x then (if x = 1 && n = 1 then 1 else 0) else if x = 1 then 2 else 1)
      && alike near down x n = (if n < 5 - x then 0 else if x = 1 && n = 5 then 2 else 1)} =
  alike_def near up x n; alike_def near down x n;
  if n = 0 then () else begin values (); there (n - 1); groups x (n - 1); if n = 1 || n = 2 || n = 3 || n = 4 then () else () end
[@@decreases let n : int = n in n]

let rec (tied @ total) (i : few) :
    {u : unit | Bigint.equal (ties near up 5 i) (if i = 0 then 0Z else 18Z) && Bigint.equal (ties near down 5 i) (if i < 4 then 0Z else 18Z)} =
  ties_def near up 5 i; ties_def near down 5 i;
  if i = 0 then () else begin
    values (); there (i - 1); tied (i - 1); Big.spread_def 1; Big.spread_def 2;
    groups (item up (i - 1)) 5; groups (item up (i - 1)) (i - 1); groups (item down (i - 1)) 5; groups (item down (i - 1)) (i - 1);
    if i = 1 || i = 2 || i = 3 || i = 4 then () else ()
  end
[@@decreases let i : int = i in i]

(* 18 x 8^2 x 10^8 = 115,200,000,000 lies between 408,510,638 x 282 and 408,510,639 x 282. *)
let (trends @ total) () : {u : unit | trend near up 5 384_145_882 = 1 && trend near down 5 384_145_882 = -1
    && trend near up 5 408_510_638 = 1 && trend near up 5 408_510_639 = 0 && trend near up 4 0 = missing
    && Bigint.equal (v near up 5) 282Z && Bigint.equal (v near down 5) 282Z} =
  counts 4; counts 5; sums 5; tied 5; Big.spread_def 5; v_def near up 5; v_def near down 5;
  Big.by_chance_def 9 (v near up 5) 384_145_882; Big.by_chance_def (-9) (v near down 5) 384_145_882;
  Big.by_chance_def 9 (v near up 5) 408_510_638; Big.by_chance_def 9 (v near up 5) 408_510_639;
  trend_def near up 5 384_145_882; trend_def near down 5 384_145_882; trend_def near up 5 408_510_638; trend_def near up 5 408_510_639; trend_def near up 4 0

(* Equality is no trend: 18 x 4^2 x 10^8 = 10^8 x 288. *)
let (equal_is_chance @ total) () : {u : unit | Big.by_chance 5 288Z 100_000_000 && not (Big.by_chance 5 288Z 99_999_999)
    && Big.by_chance (-5) 288Z 100_000_000 && not (Big.by_chance (-5) 288Z 99_999_999)} =
  Big.by_chance_def (-5) 288Z 100_000_000; Big.by_chance_def (-5) 288Z 99_999_999; Big.by_chance_def 5 288Z 100_000_000; Big.by_chance_def 5 288Z 99_999_999

(* {1 Slope}  10, a gap, 9, 12: the quotients are -1/2, 3/1 and 2/3, the middle is 2/3, and the slope 67. *)

let gap : int iarray = [: 10; -1_000_000_000_000; 9; 12 :]
let a : quotient = { rise = -1; steps = 2 }
let b : quotient = { rise = 2; steps = 3 }
let c : quotient = { rise = 3; steps = 1 }

let (pairs @ total) () : {u : unit | quotients near gap 4 === [c; b; a]} =
  item_def gap 0; item_def gap 1; item_def gap 2; item_def gap 3;
  let (seen @ total) (i : {i : int | 0 <= i && i < 4}) : {u : unit | known near gap i = (i <> 1)} =
    known_def near gap i; present_def near (item gap i); if i = 0 || i = 1 || i = 2 then () else () in
  seen 0; seen 1; seen 2; seen 3;
  quotients_def near gap 4; quotients_def near gap 3; quotients_def near gap 2; quotients_def near gap 1; quotients_def near gap 0;
  row_def near gap 0 0 []; row_def near gap 1 1 []; row_def near gap 1 0 []; row_def near gap 2 2 []; row_def near gap 2 1 []; row_def near gap 2 0 [];
  row_def near gap 3 3 [a]; row_def near gap 3 2 [a]; row_def near gap 3 1 [a]; row_def near gap 3 0 [a]

let (in_order @ total) () : {u : unit | sort [c; b; a] === [a; b; c]} =
  sort_def [c; b; a]; sort_def [b; a]; sort_def [a]; sort_def [];
  insert_def a []; insert_def b [a]; insert_def b []; insert_def c [a; b]; insert_def c [b]; insert_def c [];
  Big.less_def a b; Big.less_def a c; Big.less_def b c

let (odd @ total) () : {u : unit | is_slope near gap 4 67 && not (is_slope near gap 4 66)} =
  pairs (); in_order (); is_slope_def near gap 4 67; is_slope_def near gap 4 66;
  let l = [c; b; a] in
  Middle.is_middle_def l 67; Middle.is_middle_def l 66; size_def l; size_def [b; a]; size_def [a]; size_def [];
  nth_def [a; b; c] 1Z; nth_def [b; c] 0Z; Exact.is_r_def 200Z 3Z 67Z; Exact.is_r_def 200Z 3Z 66Z

(* 2/3 and -1/2 have the middle 1/12, 100 times which is 8.33. *)
let (even @ total) () : {u : unit | Middle.is_middle [b; a] 8 && not (Middle.is_middle [b; a] 9)} =
  let l = [b; a] in
  Middle.is_middle_def l 8; Middle.is_middle_def l 9; size_def l; size_def [a]; size_def [];
  sort_def l; sort_def [a]; sort_def []; insert_def a []; insert_def b [a]; insert_def b []; Big.less_def a b;
  nth_def [a; b] 0Z; nth_def [a; b] 1Z; nth_def [b] 0Z; Exact.is_r_def 100Z 12Z 8Z; Exact.is_r_def 100Z 12Z 9Z

let (nothing @ total) () : {u : unit | Middle.is_middle [] missing && not (Middle.is_middle [] 0)} =
  Middle.is_middle_def [] missing; Middle.is_middle_def [] 0; size_def []

(* A half goes up, also below 0: R(1, 2) = 1, R(7, 2) = 4, R(-7, 2) = -3, R(1, 3) = 0. *)
let (halves @ total) () : {u : unit | Exact.is_r 1Z 2Z 1Z && Exact.is_r 7Z 2Z 4Z && Exact.is_r (-7Z) 2Z (-3Z) && Exact.is_r 1Z 3Z 0Z} =
  Exact.is_r_def 1Z 2Z 1Z; Exact.is_r_def 7Z 2Z 4Z; Exact.is_r_def (-7Z) 2Z (-3Z); Exact.is_r_def 1Z 3Z 0Z
