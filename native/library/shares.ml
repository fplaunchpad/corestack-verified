(* The share of a part in a whole, as a whole number with a stated unit and rounding. *)
open Rounding

(* {1 Specification} *)

(* The unit of a share: a percent, a tenth or a hundredth of a percent, a millionth. *)
type units = Percent | Per_thousand | Per_ten_thousand | Per_million

(* The number that stands for the whole. *)
let[@def] full (u : units) =
  match u with Percent -> 100 | Per_thousand -> 1_000 | Per_ten_thousand -> 10_000 | Per_million -> 1_000_000

let[@def] scaled (u : units) (part : int) =
  match u with
  | Percent -> part * 100
  | Per_thousand -> part * 1_000
  | Per_ten_thousand -> part * 10_000
  | Per_million -> part * 1_000_000

(* The largest part whose product with the unit fits in an [int]. *)
let[@def transparent] most (u : units) =
  match u with
  | Percent -> 40_000_000_000_000_000
  | Per_thousand -> 4_000_000_000_000_000
  | Per_ten_thousand -> 400_000_000_000_000
  | Per_million -> 4_000_000_000_000

(* [q] is [part / whole] in the unit, rounded. For parts up to [most u]: the product in
   [scaled] is exact only there. It is [missing] when the part is negative,
   which always stands for a missing one, or when there is no whole. *)
let[@def] is_share (how : rounding) (u : units) (part : int) (whole : int) (missing : int) (q : int) =
  if 0 <= part && 0 < whole then rounds how (scaled u part) whole q else q = missing

(* {1 Laws} *)

(* A part that is no larger than the whole has a share from 0 to the full one. *)
let (share_range @ total) (how : rounding) (u : units)
    (part : {p : int | 0 <= p && p <= most u})
    (whole : {w : int | 0 < w && part <= w}) (missing : int)
    (q : {q : int | is_share how u part whole missing q}) : {t : unit | 0 <= q && q <= full u} =
  is_share_def how u part whole missing q; scaled_def u part; full_def u; most_def u;
  Exact.between_def 0 (full u) (scaled u part) whole;
  stays how 0 (full u) (scaled u part) whole q

let (share_unique @ total) (how : rounding) (u : units) (part : {p : int | p <= most u}) (whole : int)
    (missing : int) (q : {q : int | is_share how u part whole missing q})
    (p : {p : int | is_share how u part whole missing p}) : {t : unit | p = q} =
  is_share_def how u part whole missing q; is_share_def how u part whole missing p;
  if 0 <= part && 0 < whole then unique how (scaled u part) whole q p else ()

(* A larger part of the same whole never has a smaller share. *)
let (share_mono @ total) (how : rounding) (u : units) (whole : {w : int | 0 < w}) (missing : int)
    (a : {a : int | 0 <= a}) (b : {b : int | a <= b && b <= most u})
    (q : {q : int | is_share how u a whole missing q})
    (p : {p : int | is_share how u b whole missing p}) : {t : unit | q <= p} =
  is_share_def how u a whole missing q; is_share_def how u b whole missing p;
  scaled_def u a; scaled_def u b; most_def u;
  grows how (scaled u a) (scaled u b) whole q p

(* The whole is the full share of itself. *)
let (share_whole @ total) (how : rounding) (u : units) (whole : {w : int | 0 < w && w <= most u}) (missing : int)
    (q : {q : int | is_share how u whole whole missing q}) : {t : unit | q = full u} =
  is_share_def how u whole whole missing q; scaled_def u whole; full_def u;
  Exact.between_def (full u) (full u) (scaled u whole) whole;
  stays how (full u) (full u) (scaled u whole) whole q

(* {1 Code} *)

let (share_of @ total) (how : rounding) (u : units) (part : {p : int | p <= most u})
    (whole : {w : int | w <= 2_000_000_000_000_000_000}) (missing : int) :
    {q : int | is_share how u part whole missing q} =
  if 0 <= part && 0 < whole then begin
    let n = match u with
      | Percent -> part * 100 | Per_thousand -> part * 1_000
      | Per_ten_thousand -> part * 10_000 | Per_million -> part * 1_000_000 in
    ghost_ (scaled_def u part; most_def u);
    let q = divide how n whole in
    ghost_ (is_share_def how u part whole missing q);
    q
  end else begin
    ghost_ (is_share_def how u part whole missing missing);
    missing
  end
