(* Small examples of the definitions, proved in numbers. The other examples of the rule are run by [edges.ml].

   Laws and code can agree on a definition with a wrong number in it. For the trend these examples stand
   in the way, since there the code runs the definition. *)
open Values
open Tools

(* Any range that these values are in. *)
type wide = {r : range | -100_000_000_000 <= r.low && r.low <= 1 && 12 <= r.high}

(* {1 Trend}  1, 1, 2, 3, 4 and 4, 3, 2, 1, 1, at the start of any list: S is 9 and -9, V is 300 - 18. *)

type rising = {a : int iarray | 5 <= Iarray.length a && item a 0 = 1 && item a 1 = 1 && item a 2 = 2 && item a 3 = 3 && item a 4 = 4}
type falling = {a : int iarray | 5 <= Iarray.length a && item a 0 = 4 && item a 1 = 3 && item a 2 = 2 && item a 3 = 1 && item a 4 = 1}

type place = {i : int | 0 <= i && i < 5}
type few = {n : int | 0 <= n && n <= 5}

let (there @ total) (r : wide) (up : rising) (down : falling) (i : place) : {u : unit | known r up i && known r down i} =
  known_def r up i; known_def r down i; present_def r (item up i); present_def r (item down i);
  if i = 0 || i = 1 || i = 2 || i = 3 then () else ()

let rec (counts @ total) (r : wide) (up : rising) (down : falling) (n : few) : {u : unit | Means.count r up 0 n = n && Means.count r down 0 n = n} =
  Means.count_def r up 0 n; Means.count_def r down 0 n;
  if n = 0 then () else begin there r up down (n - 1); counts r up down (n - 1) end
[@@decreases let n : int = n in n]

let rec (steps @ total) (r : wide) (up : rising) (down : falling) (j : place) (i : {i : int | 0 <= i && i <= j}) :
    {u : unit | steps_to r up j i = (if j = 1 && i = 1 then 0 else i) && steps_to r down j i = (if j = 4 && i = 4 then -3 else -i)} =
  steps_to_def r up j i; steps_to_def r down j i;
  if i = 0 then () else begin
    steps r up down j (i - 1); there r up down j; there r up down (i - 1); step_def r up (i - 1) j; step_def r down (i - 1) j;
    if j = 1 || j = 2 || j = 3 then () else ()
  end
[@@decreases let i : int = i in i]

let rec (sums @ total) (r : wide) (up : rising) (down : falling) (n : few) :
    {u : unit | s r up n = (if n < 3 then 0 else if n = 3 then 2 else if n = 4 then 5 else 9)
      && s r down n = (if n < 2 then 0 else if n = 2 then -1 else if n = 3 then -3 else if n = 4 then -6 else -9)} =
  s_def r up n; s_def r down n;
  if n = 0 then () else begin steps r up down (n - 1) (n - 1); sums r up down (n - 1) end
[@@decreases let n : int = n in n]

let rec (groups @ total) (r : wide) (up : rising) (down : falling) (x : {x : int | 1 <= x && x <= 4}) (n : few) :
    {u : unit | alike r up x n = (if n <= x then (if x = 1 && n = 1 then 1 else 0) else if x = 1 then 2 else 1)
      && alike r down x n = (if n < 5 - x then 0 else if x = 1 && n = 5 then 2 else 1)} =
  alike_def r up x n; alike_def r down x n;
  if n = 0 then () else begin there r up down (n - 1); groups r up down x (n - 1); if n = 1 || n = 2 || n = 3 || n = 4 then () else () end
[@@decreases let n : int = n in n]

let rec (tied @ total) (r : wide) (up : rising) (down : falling) (i : few) :
    {u : unit | Bigint.equal (ties r up 5 i) (if i = 0 then 0Z else 18Z) && Bigint.equal (ties r down 5 i) (if i < 4 then 0Z else 18Z)} =
  ties_def r up 5 i; ties_def r down 5 i;
  if i = 0 then () else begin
    there r up down (i - 1); tied r up down (i - 1); Big.spread_def 1; Big.spread_def 2;
    groups r up down (item up (i - 1)) 5; groups r up down (item up (i - 1)) (i - 1); groups r up down (item down (i - 1)) 5; groups r up down (item down (i - 1)) (i - 1);
    if i = 1 || i = 2 || i = 3 || i = 4 then () else ()
  end
[@@decreases let i : int = i in i]

(* 18 x 8^2 x 10^8 = 115,200,000,000 lies between 408,510,638 x 282 and 408,510,639 x 282. *)
let (trends @ total) (r : wide) (up : rising) (down : falling) : {u : unit | trend r up 5 384_145_882 = 1 && trend r down 5 384_145_882 = -1
    && trend r up 5 408_510_638 = 1 && trend r up 5 408_510_639 = 0
    && trend r down 5 408_510_638 = -1 && trend r down 5 408_510_639 = 0 && trend r up 4 0 = missing
    && Bigint.equal (v r up 5) 282Z && Bigint.equal (v r down 5) 282Z} =
  counts r up down 4; counts r up down 5; sums r up down 5; tied r up down 5; Big.spread_def 5; v_def r up 5; v_def r down 5;
  Big.by_chance_def 9 (v r up 5) 384_145_882; Big.by_chance_def (-9) (v r down 5) 384_145_882;
  Big.by_chance_def 9 (v r up 5) 408_510_638; Big.by_chance_def 9 (v r up 5) 408_510_639;
  Big.by_chance_def (-9) (v r down 5) 408_510_638; Big.by_chance_def (-9) (v r down 5) 408_510_639; trend_def r down 5 408_510_638; trend_def r down 5 408_510_639;
  trend_def r up 5 384_145_882; trend_def r down 5 384_145_882; trend_def r up 5 408_510_638; trend_def r up 5 408_510_639; trend_def r up 4 0

(* Equality is no trend: 18 x 4^2 x 10^8 = 10^8 x 288. *)
let (equal_is_chance @ total) () : {u : unit | Big.by_chance 5 288Z 100_000_000 && not (Big.by_chance 5 288Z 99_999_999)
    && Big.by_chance (-5) 288Z 100_000_000 && not (Big.by_chance (-5) 288Z 99_999_999)} =
  Big.by_chance_def (-5) 288Z 100_000_000; Big.by_chance_def (-5) 288Z 99_999_999; Big.by_chance_def 5 288Z 100_000_000; Big.by_chance_def 5 288Z 99_999_999

(* 1, a gap, 2, a gap: one pair rises, and V is that of two values, 2 x 1 x 9. *)
let holes : int iarray = [: 1; -1_000_000_000_000; 2; -1_000_000_000_000 :]
let (gaps_do_not_count @ total) (r : wide) : {u : unit | s r holes 4 = 1 && Means.count r holes 0 4 = 2 && Bigint.equal (v r holes 4) 18Z} =
  let a = holes in
  item_def a 0; item_def a 1; item_def a 2; item_def a 3; known_def r a 0; known_def r a 1; known_def r a 2; known_def r a 3;
  present_def r 1; present_def r 2; present_def r (-1_000_000_000_000);
  s_def r a 4; s_def r a 3; s_def r a 2; s_def r a 1; s_def r a 0;
  steps_to_def r a 3 3; steps_to_def r a 3 2; steps_to_def r a 3 1; steps_to_def r a 3 0; steps_to_def r a 2 2; steps_to_def r a 2 1; steps_to_def r a 2 0;
  steps_to_def r a 1 1; steps_to_def r a 1 0; steps_to_def r a 0 0;
  step_def r a 0 1; step_def r a 0 2; step_def r a 0 3; step_def r a 1 2; step_def r a 1 3; step_def r a 2 3;
  Means.count_def r a 0 4; Means.count_def r a 0 3; Means.count_def r a 0 2; Means.count_def r a 0 1; Means.count_def r a 0 0; v_def r a 4; Big.spread_def 2; Big.spread_def 1;
  ties_def r a 4 4; ties_def r a 4 3; ties_def r a 4 2; ties_def r a 4 1; ties_def r a 4 0;
  let (alikes @ total) (x : {x : int | x = 1 || x = 2}) : {u : unit | alike r a x 4 = 1 && alike r a x 2 = (if x = 1 then 1 else 0) && alike r a x 0 = 0} =
    alike_def r a x 4; alike_def r a x 3; alike_def r a x 2; alike_def r a x 1; alike_def r a x 0 in
  alikes 1; alikes 2

(* {1 Slope}  10, a gap, 9, 12: the quotients are -1/2, 3/1 and 2/3, the middle is 2/3, and the slope 67. *)

type gap = {a : int iarray | 4 <= Iarray.length a && item a 0 = 10 && item a 1 = -1_000_000_000_000 && item a 2 = 9 && item a 3 = 12}
let a : quotient = { rise = -1; steps = 2 }
let b : quotient = { rise = 2; steps = 3 }
let c : quotient = { rise = 3; steps = 1 }

let (pairs @ total) (r : wide) (gap : gap) : {u : unit | quotients r gap 4 === [c; b; a]} =
  let (seen @ total) (i : {i : int | 0 <= i && i < 4}) : {u : unit | known r gap i = (i <> 1)} =
    known_def r gap i; present_def r (item gap i); if i = 0 || i = 1 || i = 2 then () else () in
  seen 0; seen 1; seen 2; seen 3;
  quotients_def r gap 4; quotients_def r gap 3; quotients_def r gap 2; quotients_def r gap 1; quotients_def r gap 0;
  row_def r gap 0 0 []; row_def r gap 1 1 []; row_def r gap 1 0 []; row_def r gap 2 2 []; row_def r gap 2 1 []; row_def r gap 2 0 [];
  row_def r gap 3 3 [a]; row_def r gap 3 2 [a]; row_def r gap 3 1 [a]; row_def r gap 3 0 [a]

let (in_order @ total) () : {u : unit | sort [c; b; a] === [a; b; c]} =
  sort_def [c; b; a]; sort_def [b; a]; sort_def [a]; sort_def [];
  insert_def a []; insert_def b [a]; insert_def b []; insert_def c [a; b]; insert_def c [b]; insert_def c [];
  Big.less_def a b; Big.less_def a c; Big.less_def b c

let (odd @ total) (r : wide) (gap : gap) : {u : unit | is_slope r gap 4 67 && not (is_slope r gap 4 66)} =
  pairs r gap; in_order (); is_slope_def r gap 4 67; is_slope_def r gap 4 66;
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
