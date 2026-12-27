(* Runoff of one day by the curve number method: definition, bounds and code.

   Rain, retention and runoff are in micrometres. *)
open Arith

(* What the ground can hold. With 10 m it holds all rain that a day can have. *)
type retention = {s : int | 0 <= s && s <= 10_000_000}

(* {1 Definition} *)

(* Runoff of rain [p] on ground that holds [s]: (p - s/5)^2 / (p + 4s/5), and 0
   while the rain is at most s/5. Rounded down to a whole micrometre. *)
let[@def] scs (p : int) (s : int) =
  if 5 * p <= s then 0
  else over (times (5 * p - s) (5 * p - s)) (5 * (5 * p + 4 * s))

(* {1 Bounds} *)

let rec (times_five @ total) (x : short) (y : {y : int | 0 <= y && y <= 2_000_000}) :
    {u : unit | times x (5 * y) = 5 * times x y} =
  times_def x y; times_def x (5 * y);
  if y = 0 then () else begin
    times_five x (y - 1);
    split x (5 * (y - 1)) 5;
    times_def x 5; times_def x 4; times_def x 3; times_def x 2; times_def x 1; times_def x 0
  end
[@@decreases let y : int = y in y]

let rec (five_times @ total) (x : short) (y : depth) :
    {u : unit | times (5 * x) y = 5 * times x y} =
  times_def x y; times_def (5 * x) y;
  if y = 0 then () else five_times x (y - 1)
[@@decreases let y : int = y in y]

(* The square in [scs] is at most the rain times the divisor. *)
let (square @ total) (p : depth) (s : {s : retention | s < 5 * p}) :
    {u : unit | 0 <= times (5 * p - s) (5 * p - s)
      && times (5 * p - s) (5 * p - s) <= times p (5 * (5 * p + 4 * s))
      && times (5 * p - s) (5 * p - s) <= 4_000_000_000_000_000_000} =
  let x : {x : short | x = 5 * p - s && 0 < x && x <= 10_000_000} = 5 * p - s in
  let w : {w : short | w = 5 * p + 4 * s && x <= w && w <= 50_000_000} = 5 * p + 4 * s in
  small x x;
  longer x x (5 * p);
  times_five x p;
  more_short x w p;
  five_times w p;
  small x p; small w p;
  swap p (5 * w)

let (scs_range @ total) (p : depth) (s : retention) :
    {u : unit | 0 <= scs p s && scs p s <= p} =
  scs_def p s;
  if 5 * p <= s then ()
  else begin
    square p s;
    over_most (times (5 * p - s) (5 * p - s)) (5 * (5 * p + 4 * s)) p
  end

(* Ground that holds 10 m gives no runoff, whatever the rain. Water that does not run
   off is entered this way. *)
let (holds_all @ total) (p : depth) : {u : unit | scs p 10_000_000 = 0} =
  scs_def p 10_000_000

(* Ground that holds nothing gives all rain. *)
let (holds_nothing @ total) (p : depth) : {u : unit | scs p 0 = p} =
  scs_def p 0;
  if p = 0 then ()
  else begin
    let x : {x : short | x = 5 * p && 0 < x && x <= 10_000_000} = 5 * p in
    times_five x p; small x p;
    five_times x p;
    swap p (5 * x);
    small x x;
    over_add (times x x) (5 * x) p;
    zero_left (5 * x);
    over_def 0 (5 * x)
  end

(* {1 Code} *)

let (runoff @ total) (p : depth) (s : retention) :
    {q : int | q = scs p s && 0 <= q && q <= p} =
  ghost_ (scs_def p s; scs_range p s);
  if 5 * p <= s then 0
  else begin
    let x = 5 * p - s in
    ghost_ (square p s);
    let #{ q; r = _ } = divide (mul x x) (5 * (5 * p + 4 * s)) p in
    q
  end
