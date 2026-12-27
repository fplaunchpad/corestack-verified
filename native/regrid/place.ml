(* The code that finds source pixels, and the checks of lists of them. *)
open Values
open Grid_spec
open Grid_laws

module Quotient = struct
  open Bigint
  (* The number of the last pixel that begins at or before [p], for a grid without ends. *)
  let[@inline] (floor @ total) (a : {a : axis | 0Z < a.step}) (p : place) :
      {q : place | 2Z * a.origin + 2Z * q * a.step <= p && p < 2Z * a.origin + 2Z * q * a.step + 2Z * a.step} =
    (p - 2Z * a.origin) / (2Z * a.step)

  (* How many pixels from pixel 0 on have their centres at or before [p]. Below 0 when pixels before
     pixel 0 would be needed. *)
  let[@inline] (count @ total) (a : {a : axis | 0Z < a.step}) (p : place) :
      {n : place | 2Z * a.origin + 2Z * n * a.step - a.step <= p && p < 2Z * a.origin + 2Z * n * a.step + a.step} =
    let q = (p - 2Z * a.origin - a.step) / (2Z * a.step) in
    ghost_ (Exact.apart (q + 1Z) q a.step);
    q + 1Z

  let[@inline] (before @ total) (e : edge) (p : place) : {q : place | q = (match e with First -> p | Last -> p - 1Z)} =
    match e with First -> p | Last -> p - 1Z
  let[@inline] (last_out @ total) (e : edge) (p : place) : {q : place | q = (match e with First -> p - 1Z | Last -> p)} =
    match e with First -> p - 1Z | Last -> p
end

let[@inline] (is_reached @ total) (e : edge) (a : axis) (j : int) (p : place) : {b : bool | b = reached e a j p} =
  ghost_ (reached_def e a j p);
  match e with First -> Twice.start a j <= p | Last -> Twice.start a j < p

type sized = {a : grid_axis | a.size <= 1_000_000_000_000}

(* The pixel of [s] that holds the centre of pixel [i] of [t], or -1. *)
let (under_of @ total) (e : edge) (s : sized) (t : grid_axis) (i : int) : {j : int | under e s t i j} =
  let p = Twice.centre t i in
  ghost_ (good_def s; outside_def e s p; under_def e s t i (-1));
  if not (is_reached e s 0 p) || is_reached e s s.size p then -1
  else begin
    let q = Quotient.floor s (Quotient.before e p) in
    ghost_ (reached_def e s 0 p; reached_def e s s.size p; Twice.start_def s 0; Twice.start_def s s.size;
            (if q < 0Z then Exact.later s (Bigint.add q 1Z) 0Z else if Bigint.of_int s.size <= q then Exact.later s (Bigint.of_int s.size) q else ()));
    match Bigint.to_int_opt q with
    | None -> -1
    | Some j ->
      ghost_ (under_def e s t i j; inside_def e s j p; reached_def e s j p; reached_def e s (j + 1) p;
              Exact.next s j; Twice.start_def s j);
      j
  end

(* The cut of [s] at the beginning of pixel [j] of [t]. *)
let (cut_of @ total) (e : edge) (s : sized) (t : grid_axis) (j : int) : {k : int | cut e s t j k} =
  let p = Twice.start t j in
  ghost_ (good_def s);
  let n = Quotient.count s (Quotient.last_out e p) in
  let k = if n < 0Z then 0 else match Bigint.to_int_opt n with None -> s.size | Some k -> if k <= s.size then k else s.size in
  ghost_ (cut_def e s t j k; reached_def e t j (Twice.centre s (k - 1)); reached_def e t j (Twice.centre s k);
          Twice.centre_def s (k - 1); Twice.centre_def s k; Twice.start_def s k;
          let m = Bigint.of_int k in
          if m <= n then Exact.later s m n else Exact.later s n m);
  k

(* {1 Checks} *)

let[@inline] (is_good @ total) (a : axis) : {b : bool | b = good a} =
  ghost_ (good_def a);
  0Z < a.step && 0 <= a.size

let[@inline] (is_under @ total) (e : edge) (s : axis) (t : axis) (i : int) (j : int) : {b : bool | b = under e s t i j} =
  let p = Twice.centre t i in
  ghost_ (under_def e s t i j; outside_def e s p; inside_def e s j p);
  if j = -1 then not (is_reached e s 0 p) || is_reached e s s.size p
  else 0 <= j && j < s.size && is_reached e s j p && not (is_reached e s (j + 1) p)

let[@inline] (is_cut @ total) (e : edge) (s : axis) (t : axis) (j : int) (k : int) : {b : bool | b = cut e s t j k} =
  ghost_ (cut_def e s t j k);
  0 <= k && k <= s.size && (k = 0 || not (is_reached e t j (Twice.centre s (k - 1))))
  && (k = s.size || is_reached e t j (Twice.centre s k))

let rec (check_under @ total) (e : edge) (s : axis) (t : axis) (p : int iarray) (n : {n : int | 0 <= n}) :
    {b : bool | b = all_under e s t p n} =
  ghost_ (all_under_def e s t p n);
  if n = 0 then true else is_under e s t (n - 1) (get p (n - 1)) && check_under e s t p (n - 1)
[@@decreases let n : int = n in n]

let rec (check_cut @ total) (e : edge) (s : axis) (t : axis) (c : int iarray) (n : {n : int | 0 <= n}) :
    {b : bool | b = all_cut e s t c n} =
  ghost_ (all_cut_def e s t c n);
  if n = 0 then true else is_cut e s t (n - 1) (get c (n - 1)) && check_cut e s t c (n - 1)
[@@decreases let n : int = n in n]

let (check_placed @ total) (e : edge) (s : axis) (t : grid_axis) (p : int iarray) : {b : bool | b = placed e s t p} =
  ghost_ (placed_def e s t p; good_def t);
  Iarray.length p = t.size && check_under e s t p t.size

let (check_divided @ total) (e : edge) (s : axis) (t : grid_axis) (c : int iarray) : {b : bool | b = divided e s t c} =
  ghost_ (divided_def e s t c; good_def t);
  t.size < 1_000_000_000_000 && Iarray.length c = t.size + 1 && check_cut e s t c (t.size + 1)
