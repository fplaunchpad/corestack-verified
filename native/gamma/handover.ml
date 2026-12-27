(* The bounds for a window of the drought indices, from the record of images that native/indices reads. *)
open Values
open Indices_spec
open Indices_green
open Indices_water
open Gamma_spec

(* The first [n] numbers of [p] are the totals of the window from week [s] in the first [n] years. *)
let[@def] rec are_totals (x : images) (first : int) (cells : int iarray) (s : int) (p : int iarray) (n : int) =
  if 0 < n then item p (n - 1) = fallen x first cells 4 s (n - 1) && are_totals x first cells s p (n - 1) else true
[@@decreases let n : int = n in if 0 < n then n else 0]

type given = { totals : int iarray; bounds : answer }

(* The bounds are those for the totals of the years before [season], and for the window of that year. *)
let[@def] right (x : images) (first : int) (cells : int iarray) (s : int) (season : int) (g : given) =
  Iarray.length g.totals = season && are_totals x first cells s g.totals season
  && bounded g.totals (fallen x first cells 4 s season) g.bounds

(* {1 Laws} *)

(* The years with rain are as many here as in [verdict]. *)
let rec (same_count @ total) (x : images) (first : int) (cells : int iarray) (s : int) (p : int iarray)
    (n : {n : int | 0 <= n && are_totals x first cells s p n}) :
    {u : unit | count p n = Bigint.of_int (wet x first cells s n) && 0 <= wet x first cells s n && wet x first cells s n <= n} =
  are_totals_def x first cells s p n; count_def p n; wet_def x first cells s n;
  if n = 0 then () else same_count x first cells s p (n - 1)
[@@decreases let n : int = n in n]

(* Another array that begins with the same numbers. *)
let rec (longer @ total) (x : images) (first : int) (cells : int iarray) (s : int) (p : int iarray) (q : int iarray)
    (n : {n : int | 0 <= n && are_totals x first cells s p n})
    (same : ((i : {i : int | 0 <= i && i < n}) -> {u : unit | item q i = item p i}) @ total) : {u : unit | are_totals x first cells s q n} =
  are_totals_def x first cells s p n; are_totals_def x first cells s q n;
  if n = 0 then () else begin
    let m : {m : int | m = n - 1 && 0 <= m} = n - 1 in
    let (fewer @ total) (i : {i : int | 0 <= i && i < m}) : {u : unit | item q i = item p i} = same i in
    same m; longer x first cells s p q m fewer
  end
[@@decreases let n : int = n in n]

(* {1 Code} *)

let rec totals (x : images) (first : int) (cells : cropland) (s : {w : int | 1 <= w && w <= 49}) (n : season) :
    {p : int iarray | Iarray.length p = n && are_totals x first cells s p n} =
  if n = 0 then begin let p : int iarray = [: :] in ghost_ (are_totals_def x first cells s p 0); p end
  else begin
    let m : {m : int | m = n - 1 && 0 <= m && m <= 200} = n - 1 in
    let p = totals x first cells s m in
    let v = fallen_of x first cells 4 s m in
    let q = Iarray.append p [: v :] in
    let (same @ total) (i : {i : int | 0 <= i && i < m}) : {u : unit | item q i = item p i} = item_def q i; item_def p i in
    ghost_ (longer x first cells s p q m same; are_totals_def x first cells s q n; item_def q (n - 1)); q
  end

(* What takes the place of [g_low] and [g_high] in the input of native/indices. *)
let for_window (x : images) (first : int) (cells : cropland) (s : {w : int | 1 <= w && w <= 49}) (season : season) :
    {g : given | right x first cells s season g} =
  let totals = totals x first cells s season in
  let now = fallen_of x first cells 4 s season in
  let g : given = { totals; bounds = Gamma.bounds totals now } in
  ghost_ (right_def x first cells s season g); g

(* The verdict of native/indices, with these bounds. *)
type decided = { given : given; verdict : verdict }

let decide (x : images) (first : int) (cells : cropland) (s : {w : int | 1 <= w && w <= 49}) (season : season) :
    {d : decided | right x first cells s season d.given
      && d.verdict === verdict x first cells s season d.given.bounds.g_low d.given.bounds.g_high} =
  let given = for_window x first cells s season in
  let b : answer = given.bounds in
  ghost_ (right_def x first cells s season given; bounded_def given.totals (fallen x first cells 4 s season) b);
  let verdict = verdict_of x first cells s season b.g_low b.g_high in
  { given; verdict }
