(* Bounds. Runoff is never below 0 nor above the rain, and no step overflows. *)
open Arith
open Day
open Spec

let (read_range @ total) (l : int iarray) (low : int) (high : int) (other : int) (i : int) :
    {u : unit | (low <= read l low high other i && read l low high other i <= high)
      || read l low high other i = other} =
  read_def l low high other i

let[@def] raw (l : int iarray) (i : int) =
  if 0 <= i && i < Iarray.length l then
    let j : {i : int | 0 <= i && i < Iarray.length l} = i in
    let v : int = Iarray.Refined.get l j in
    v
  else 0

(* In an array that passed the check, what is read is what the array holds. *)
let rec (read_checked @ total) (l : int iarray) (low : int) (high : int) (other : int)
    (n : {n : int | 0 <= n && n <= Iarray.length l && between l low high n})
    (i : {i : int | 0 <= i && i < n}) :
    {u : unit | read l low high other i = raw l i} =
  between_def l low high n; read_def l low high other i; raw_def l i;
  if i = n - 1 then () else read_checked l low high other (n - 1) i
[@@decreases let n : int = n in n]

let (at_range @ total) (rain : rain) (d : int) :
    {u : unit | -1 <= at rain d && at rain d <= 2_000_000} =
  at_def rain d; read_range rain 0 2_000_000 (-1) d

let (held_range @ total) (s : retentions) (i : int) :
    {u : unit | 0 <= held s i && held s i <= 10_000_000} =
  held_def s i; read_range s 0 10_000_000 10_000_000 i

let (part_range @ total) (a : parts) (i : int) :
    {u : unit | 0 <= part_at a i && part_at a i <= 2_000_000_000_000} =
  part_at_def a i; read_range a 0 2_000_000_000_000 0 i

(* {1 A watershed} *)

let rec (area_range @ total) (a : parts) (n : {n : int | 0 <= n && n <= 1_000_000}) :
    {u : unit | 0 <= area a n && area a n <= n * 2_000_000_000_000} =
  area_def a n;
  if n = 0 then () else begin area_range a (n - 1); part_range a (n - 1) end
[@@decreases let n : int = n in n]

let rec (area_grows @ total) (a : parts) (n : {n : int | 0 <= n && n <= 1_000_000})
    (m : {m : int | n <= m && m <= 1_000_000}) : {u : unit | area a n <= area a m} =
  if n = m then () else begin
    area_def a m; area_range a (m - 1); part_range a (m - 1); area_grows a n (m - 1)
  end
[@@decreases let m : int = m in m]

(* The volume lies between nothing and the rain on the whole area. *)
let rec (volume_range @ total) (s : retentions) (a : parts) (p : depth)
    (n : {n : int | 0 <= n && n <= 1_000_000 && area a n <= 2_000_000_000_000}) :
    {u : unit | 0 <= volume s a p n && volume s a p n <= times p (area a n)
      && volume s a p n <= 4_000_000_000_000_000_000} =
  volume_def s a p n; area_def a n;
  if n = 0 then times_def p 0
  else begin
    area_range a (n - 1); part_range a (n - 1); held_range s (n - 1);
    volume_range s a p (n - 1);
    scs_range p (held s (n - 1));
    let c : {c : size | c = part_at a (n - 1)} = part_at a (n - 1) in
    let b : {b : size | b = area a (n - 1)} = area a (n - 1) in
    more_depth (scs p (held s (n - 1))) p c;
    large (scs p (held s (n - 1))) c;
    split p b c;
    large p b; large p c; large p (b + c)
  end
[@@decreases let n : int = n in n]

(* Areas whose sum stays in range. *)
type ground = {a : parts | Iarray.length a <= 1_000_000
  && area a (Iarray.length a) <= 2_000_000_000_000}

(* The runoff of a watershed lies between 0 and the rain. *)
let (depth_range @ total) (s : retentions) (a : ground) (p : depth) :
    {u : unit | -1 <= Spec.depth s a p && Spec.depth s a p <= p
      && (0 <= Spec.depth s a p || area a (Iarray.length a) = 0)} =
  Spec.depth_def s a p;
  let n : {n : int | n = Iarray.length a && 0 <= n && n <= 1_000_000} = Iarray.length a in
  area_range a n;
  if area a n <= 0 then ()
  else begin volume_range s a p n; over_most (volume s a p n) (area a n) p end

(* {1 A day} *)

let (unit_range @ total) (rain : rain) (dry : retention) (average : retention)
    (wet : retention) (d : int) :
    {u : unit | -1 <= unit_day rain dry average wet d
      && (unit_day rain dry average wet d <= at rain d || at rain d < 0
          || unit_day rain dry average wet d = -1)
      && ((unit_day rain dry average wet d = -1) = (at rain d < 0 || gaps rain d > 0))} =
  unit_day_def rain dry average wet d;
  if at rain d < 0 || gaps rain d > 0 then ()
  else begin
    at_range rain d;
    retained_def dry average wet (wetness (five rain d));
    match wetness (five rain d) with
    | Dry -> scs_range (at rain d) dry
    | Average -> scs_range (at rain d) average
    | Wet -> scs_range (at rain d) wet
  end

let (watershed_range @ total) (rain : rain) (dry : retentions) (average : retentions)
    (wet : retentions) (a : {a : ground | 0 < area a (Iarray.length a)}) (d : int) :
    {u : unit | -1 <= watershed_day rain dry average wet a d
      && (watershed_day rain dry average wet a d <= at rain d || at rain d < 0
          || watershed_day rain dry average wet a d = -1)
      && ((watershed_day rain dry average wet a d = -1) = (at rain d < 0 || gaps rain d > 0))} =
  watershed_day_def rain dry average wet a d;
  if at rain d < 0 || gaps rain d > 0 then ()
  else begin
    at_range rain d;
    depth_when_def dry average wet a (at rain d) (wetness (five rain d));
    match wetness (five rain d) with
    | Dry -> depth_range dry a (at rain d)
    | Average -> depth_range average a (at rain d)
    | Wet -> depth_range wet a (at rain d)
  end
