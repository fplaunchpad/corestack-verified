(* Which inputs are refused, and why. *)
open Values
open Exact
open Borrow_iarray
open Rule

(* {1 Definition}  [between low high v] allows a missing value, [within low high v] does not. *)

let[@def] within : int -> (int -> (int -> int -> bool) @ total stateless) @ total stateless = fun low high _ v -> low <= v && v <= high
let[@def] between : int -> (int -> (int -> int -> bool) @ total stateless) @ total stateless = fun low high _ v -> not (present v) || (low <= v && v <= high)

let[@def] all_within (low : int) (high : int) (a : column) = Fill.every ((within low) high) a 0 (Iarray.length a)
let[@def] all_between (low : int) (high : int) (a : column) = Fill.every ((between low) high) a 0 (Iarray.length a)

(* A row has [n] values from [low] to [high], or missing. *)
type table = { width : int; low : int; high : int }
let[@def] row_ok : table @ immutable total -> (int -> column -> bool) @ total stateless = fun t _ r -> Iarray.length r = t.width && all_between t.low t.high r
let[@def] table_ok (t : table) (a : rows) = Fill.every (row_ok t) a 0 (Iarray.length a)

let[@def] date_ok (i : input) = i.month = 7 && i.day = 1 && 1900 <= i.year && i.year <= 2100
let[@def] days_ok (i : input) = 1 <= years i && years i <= 40 && Calendar.year_start i.year (years i) = i.days
let[@def] counts_ok (i : input) = 1 <= i.cells && i.cells <= 1_000_000 && 1 <= i.sheds && i.sheds <= 100_000

let[@def] switch (v : int) = v = 0 || v = 1
let[@def] arguments_ok (i : input) =
  1 <= i.need && i.need <= 24 && -23 <= i.start && i.start <= 23 && switch i.strict && switch i.gaps && switch i.low && switch i.gap && switch i.weight && switch i.each
  && 0 <= i.part && i.part <= 10_000 && 1 <= i.n && i.n <= 20

(* The lists that belong together have one length. 10^11 pixels or images are more than a computer holds. *)
let[@def] lengths_ok (i : input) =
  Iarray.length i.rates = Iarray.length i.hours && Iarray.length i.hours <= 100_000_000_000
  && Iarray.length i.cell = pixels i && pixels i <= 100_000_000_000
  && Iarray.length i.covered = i.sheds && Iarray.length i.yield = i.sheds && Iarray.length i.known = i.sheds && Iarray.length i.last = Iarray.length i.first

let[@def] hours_ok (i : input) = Once.once i.hours (Iarray.length i.hours)

(* The lists of one watershed. *)
let[@def] shares (share : column) (n : int) : Bigint.t = sum (item share) 0 n

let[@def] lists_ok (size : int) (centre : column) (touched : column) (share : column) =
  Iarray.length centre <= 1_000_000 && Iarray.length touched <= 1_000_000 && Iarray.length share = Iarray.length touched
  && all_within 0 (size - 1) centre && all_within 0 (size - 1) touched && all_within 1 1_000_000 share && Bigint.( <= ) (shares share (Iarray.length share)) 1_000_000Z
  && Once.once centre (Iarray.length centre) && Once.once touched (Iarray.length touched) && Once.within centre touched (Iarray.length centre)

let[@def] zone_ok : grids @ immutable total -> (int -> column -> bool) @ total stateless = fun g w centre ->
  match Vox_iarray.at g.touched w, Vox_iarray.at g.share w with Some touched, Some share -> lists_ok g.size centre touched share | _ -> false

let[@def] grids_ok (sheds : int) (g : grids) =
  1 <= g.size && g.size <= 1_000_000 && Iarray.length g.values = Iarray.length g.at
  && Iarray.length g.centre = sheds && Iarray.length g.touched = sheds && Iarray.length g.share = sheds
  && table_ok { width = g.size; low = -200_000_000; high = 200_000_000 } g.values
  && Once.once g.at (Iarray.length g.at) && Fill.every (zone_ok g) g.centre 0 sheds

let[@def] period_ok : input @ immutable total -> (int -> int -> bool) @ total stateless = fun i k from -> 0 <= from && from < item i.last k && item i.last k <= i.days

let[@def] accepted (i : input) =
  date_ok i && days_ok i && counts_ok i && arguments_ok i && lengths_ok i && hours_ok i
  && table_ok { width = i.cells; low = 0; high = 400_000 } i.rates
  && all_within 0 i.sheds i.id && all_within 0 i.cells i.cell && grids_ok i.sheds i.daily && grids_ok i.sheds i.monthly
  && all_within 0 1 i.covered && all_between 0 1_000_000_000 i.yield && all_between 0 10_000 i.known
  && Fill.every (period_ok i) i.first 0 (Iarray.length i.first)

(* The runoff of the pixels on a day, as it is read. *)
let[@def] is_runoff : int -> int -> bool = fun _ v -> v = -2_147_483_648 || (0 <= v && v <= 10_000_000)
let[@def] row_accepted (i : input) (row : column) = Iarray.length row = pixels i && Fill.every is_runoff row 0 (pixels i)

(* {1 Code}  The definitions run as they are, but for the lists in which nothing may stand twice. *)

let (lists_of @ total) (size : int) (centre : column) (touched : column) (share : column) : {b : bool | b = lists_ok size centre touched share} =
  ghost_ (lists_ok_def size centre touched share);
  Iarray.length centre <= 1_000_000 && Iarray.length touched <= 1_000_000 && Iarray.length share = Iarray.length touched
  && all_within 0 (size - 1) centre && all_within 0 (size - 1) touched && all_within 1 1_000_000 share && Bigint.( <= ) (shares share (Iarray.length share)) 1_000_000Z
  && Once.is_once centre && Once.is_once touched && Once.is_within centre touched

let (zone_of @ total) (g : grids) (w : int) (centre : column) : {b : bool | b = (zone_ok g) w centre} =
  ghost_ (zone_ok_def g w centre; Vox_iarray.at_outside g.touched w; Vox_iarray.at_outside g.share w);
  if 0 <= w && w < Iarray.length g.touched && w < Iarray.length g.share then begin
    ghost_ (Vox_iarray.at_get g.touched w; Vox_iarray.at_get g.share w);
    lists_of g.size centre (Iarray.Refined.get g.touched w) (Iarray.Refined.get g.share w)
  end else false

let rec (zones_of @ total) (g : grids) (w : {w : int | 0 <= w && w <= Iarray.length g.centre}) : {b : bool | b = Fill.every (zone_ok g) g.centre w (Iarray.length g.centre)} =
  ghost_ (Fill.every_def (zone_ok g) g.centre w (Iarray.length g.centre));
  if w = Iarray.length g.centre then true
  else begin ghost_ (Vox_iarray.at_get g.centre w); zone_of g w (Iarray.Refined.get g.centre w) && zones_of g (w + 1) end
[@@decreases let w : int = w in Iarray.length g.centre - w]

let (grids_of @ total) (sheds : int) (g : grids) : {b : bool | b = grids_ok sheds g} =
  ghost_ (grids_ok_def sheds g);
  1 <= g.size && g.size <= 1_000_000 && Iarray.length g.values = Iarray.length g.at
  && Iarray.length g.centre = sheds && Iarray.length g.touched = sheds && Iarray.length g.share = sheds
  && table_ok { width = g.size; low = -200_000_000; high = 200_000_000 } g.values
  && Once.is_once g.at && zones_of g 0

let (accepts @ total) (i : input) : {b : bool | b = accepted i} =
  ghost_ (accepted_def i; hours_ok_def i);
  date_ok i && days_ok i && counts_ok i && arguments_ok i && lengths_ok i && Once.is_once i.hours
  && table_ok { width = i.cells; low = 0; high = 400_000 } i.rates
  && all_within 0 i.sheds i.id && all_within 0 i.cells i.cell && grids_of i.sheds i.daily && grids_of i.sheds i.monthly
  && all_within 0 1 i.covered && all_between 0 1_000_000_000 i.yield && all_between 0 10_000 i.known
  && Fill.every (period_ok i) i.first 0 (Iarray.length i.first)
