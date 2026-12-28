(* The counts and sums of a mean said a second time, from the first line on. The definitions go from the
   last line back and use words of their own for what counts; here it is said in place. *)
open Values
open Exact
open Borrow_iarray

type f = (int -> int)
type column = int iarray

(* {1 Lines with a key} *)

let[@def] rec lines (key : f @ total stateless) (v : f @ total stateless) (k : int) (j : int) (n : int) =
  if j < n then lines key v k (j + 1) n + (if key j <> k || v j = -1_000_000_000_000 then 0 else 1) else 0
[@@decreases let n : int = n in let j : int = j in if j < n then Bigint.sub (Bigint.of_int n) (Bigint.of_int j) else 0Z]

let[@def] rec summed (key : f @ total stateless) (v : f @ total stateless) (k : int) (j : int) (n : int) : Bigint.t =
  if j < n then
    let later = summed key v k (j + 1) n in if key j <> k || v j = -1_000_000_000_000 then later else Bigint.add (Bigint.of_int (v j)) later
  else 0Z
[@@decreases let n : int = n in let j : int = j in if j < n then Bigint.sub (Bigint.of_int n) (Bigint.of_int j) else 0Z]

let rec (cut @ total) (key : f @ total stateless) (v : f @ total stateless) (k : int) (j : {j : int | 0 <= j}) (n : {n : int | j <= n}) :
    {u : unit | Lines.number key v k n = Lines.number key v k j + lines key v k j n && Lines.total key v k n = Bigint.add (Lines.total key v k j) (summed key v k j n)} =
  lines_def key v k j n; summed_def key v k j n;
  if j < n then begin Lines.number_def key v k (j + 1); Lines.total_def key v k (j + 1); Lines.takes_def key v k j; cut key v k (j + 1) n end else ()
[@@decreases let n : int = n in let j : int = j in n - j]

let (from_front @ total) (key : f @ total stateless) (v : f @ total stateless) (k : int) (n : {n : int | 0 <= n}) :
    {u : unit | Lines.number key v k n = lines key v k 0 n && Lines.total key v k n = summed key v k 0 n} =
  Lines.number_def key v k 0; Lines.total_def key v k 0; cut key v k 0 n

(* {1 Cells of a zone}  With [shares] each cell counts by its share, and without them as one. *)

let[@def] rec shares_of (value : f @ total stateless) (cells : column) (shares : column option) (j : int) : Bigint.t =
  if 0 <= j && j < Iarray.length cells then
    let later = shares_of value cells shares (j + 1) in
    if value (item cells j) = -1_000_000_000_000 then later else Bigint.add (match shares with Some s -> Bigint.of_int (item s j) | None -> 1Z) later
  else 0Z
[@@decreases let n : int = Iarray.length cells in let j : int = j in if 0 <= j && j < n then n - j else 0]

let[@def] rec water_of (value : f @ total stateless) (cells : column) (shares : column option) (j : int) : Bigint.t =
  if 0 <= j && j < Iarray.length cells then
    let later = water_of value cells shares (j + 1) in
    let v = value (item cells j) in
    if v = -1_000_000_000_000 then later else Bigint.add (match shares with Some s -> Bigint.mul (Bigint.of_int (item s j)) (Bigint.of_int v) | None -> Bigint.of_int v) later
  else 0Z
[@@decreases let n : int = Iarray.length cells in let j : int = j in if 0 <= j && j < n then n - j else 0]

let rec (zone_cut @ total) (z : Zone_mean.zone) (centre : bool) (value : f @ total stateless) (cells : column) (j : {j : int | 0 <= j && j <= Iarray.length cells})
    (shares : {s : column option | match s with Some s -> s === z.share && not centre && z.by_share | None -> centre || not z.by_share}) :
    {u : unit | let n = Iarray.length cells in
      Zone_mean.weight z centre value cells n = Bigint.add (Zone_mean.weight z centre value cells j) (shares_of value cells shares j)
      && Zone_mean.amount z centre value cells n = Bigint.add (Zone_mean.amount z centre value cells j) (water_of value cells shares j)} =
  shares_of_def value cells shares j; water_of_def value cells shares j;
  if j < Iarray.length cells then begin
    Zone_mean.weight_def z centre value cells (j + 1); Zone_mean.amount_def z centre value cells (j + 1); Zone_mean.factor_def z centre j; zone_cut z centre value cells (j + 1) shares end else ()
[@@decreases let n : int = Iarray.length cells in let j : int = j in n - j]

let (zone_from_front @ total) (z : Zone_mean.zone) (centre : bool) (value : f @ total stateless) (cells : column)
    (shares : {s : column option | match s with Some s -> s === z.share && not centre && z.by_share | None -> centre || not z.by_share}) :
    {u : unit | let n = Iarray.length cells in Zone_mean.weight z centre value cells n = shares_of value cells shares 0 && Zone_mean.amount z centre value cells n = water_of value cells shares 0} =
  Zone_mean.weight_def z centre value cells 0; Zone_mean.amount_def z centre value cells 0; zone_cut z centre value cells 0 shares

(* {1 A sum}  From the first value on. *)

let[@def] rec added (g : f @ total stateless) (j : int) (n : int) : Bigint.t = if j < n then Bigint.add (Bigint.of_int (g j)) (added g (j + 1) n) else 0Z
[@@decreases let n : int = n in let j : int = j in if j < n then Bigint.sub (Bigint.of_int n) (Bigint.of_int j) else 0Z]

let rec (sum_cut @ total) (g : f @ total stateless) (from : int) (j : {j : int | from <= j}) (n : {n : int | j <= n}) : {u : unit | sum g from n = Bigint.add (sum g from j) (added g j n)} =
  added_def g j n; if j = n then () else begin sum_def g from (j + 1); sum_cut g from (j + 1) n end
[@@decreases let n : int = n in let j : int = j in Bigint.sub (Bigint.of_int n) (Bigint.of_int j)]

let (sum_from_front @ total) (g : f @ total stateless) (from : int) (n : {n : int | from <= n}) : {u : unit | sum g from n = added g from n} = sum_def g from from; sum_cut g from from n
