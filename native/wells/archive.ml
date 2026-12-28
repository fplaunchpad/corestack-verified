(* Step 2: whether a stored archive of daily rain can be used. A result of its own. *)
open Values
open Exact
open Borrow_iarray

type column = int iarray
type rows = int iarray iarray

(* Edges and sizes are in ten-millionths of a degree. [rain] has a row of all cells for each day of [have]. *)
type archive = {
  strict : int; marked : int;
  west : int; north : int; dx : int; dy : int; nx : int; ny : int;
  area_west : int; area_south : int; area_east : int; area_north : int;
  have : column; want : column; rain : rows }

type verdict = Refused | Days | Dry | Gap | Area | Usable

(* {1 Definition} *)

let[@def] cells (a : archive) : Bigint.t = Bigint.mul (Bigint.of_int a.nx) (Bigint.of_int a.ny)

let[@def] edge (v : int) = -2_000_000_000 <= v && v <= 2_000_000_000

let[@def] accepted (a : archive) =
  Accept.switch a.strict && Accept.switch a.marked && edge a.west && edge a.north && edge a.area_west && edge a.area_south && edge a.area_east && edge a.area_north
  && 1 <= a.dx && a.dx <= 1_000_000_000 && 1 <= a.dy && a.dy <= 1_000_000_000 && 1 <= a.nx && a.nx <= 1_000_000 && 1 <= a.ny && a.ny <= 1_000_000
  && a.area_west <= a.area_east && a.area_south <= a.area_north
  && Iarray.length a.have <= 20_000 && Iarray.length a.want <= 20_000 && Iarray.length a.rain = Iarray.length a.have
  && Accept.table_ok { Accept.width = whole (cells a); low = 0; high = 10_000_000 } a.rain

let[@def] is_same : column @ immutable total -> (int -> int -> bool) @ total stateless = fun want k v -> v = item want k
let[@def] same_days (a : archive) = 0 < Iarray.length a.want && Iarray.length a.have = Iarray.length a.want && Fill.every (is_same a.want) a.have 0 (Iarray.length a.have)

(* None of the values is present and above 0. A missing value is a number below 0. *)
let[@def] is_no_rain : int -> int -> bool = fun _ v -> v <= 0
let[@def] is_wet : int -> column -> bool = fun _ r -> not (Fill.every is_no_rain r 0 (Iarray.length r))
let[@def] is_present : int -> int -> bool = fun _ v -> present v
let[@def] is_full : int -> column -> bool = fun _ r -> Fill.every is_present r 0 (Iarray.length r)

(* The south edge is [ny] times [dy] below the north edge, and the east edge [nx] times [dx] from the west edge. *)
module Reach = struct
  open Bigint
  let[@def] covers (a : archive) =
    of_int a.west <= of_int a.area_west && of_int a.north - of_int a.ny * of_int a.dy <= of_int a.area_south
    && of_int a.area_east <= of_int a.west + of_int a.nx * of_int a.dx && of_int a.area_north <= of_int a.north
end

(* The first that applies. *)
let[@def] verdict (a : archive) =
  if not (accepted a) then Refused
  else if not (same_days a) then Days
  else if a.marked = 0 && not (Fill.every is_wet a.rain 0 (Iarray.length a.rain)) then Dry
  else if a.strict = 1 && not (Fill.every is_full a.rain 0 (Iarray.length a.rain)) then Gap
  else if not (Reach.covers a) then Area
  else Usable

(* The definition runs as it is. *)
let (check @ total) (a : archive) : {v : verdict | v === verdict a} = verdict a

(* {1 In other words}  With the value of cell [c] on day [k]. *)

let[@def] value (a : archive) (k : int) (c : int) = match Vox_iarray.at a.rain k with Some r -> item r c | None -> -1_000_000_000_000

type size = {n : int | 0 <= n}

module Plain = struct
  open Bigint

  (* How far the grid goes beyond each side of the area. *)
  let[@def] sides (a : archive) =
    let west = of_int a.area_west - of_int a.west in let north = of_int a.north - of_int a.area_north in
    let east = (of_int a.dx * of_int a.nx) - (of_int a.area_east - of_int a.west) in let south = (of_int a.dy * of_int a.ny) - (of_int a.north - of_int a.area_south) in
    not (west < 0Z || north < 0Z || east < 0Z || south < 0Z)

  (* What section 2 and point 5 of section 5 ask, for the value [c] of the row [k]. *)
  let[@def] number (v : int) (low : t) (high : t) = low <= of_int v && of_int v <= high
  let[@def] fine (a : archive) (k : int) (c : int) =
    number a.strict 0Z 1Z && number a.marked 0Z 1Z && number a.nx 1Z 1_000_000Z && number a.ny 1Z 1_000_000Z && number a.dx 1Z 1_000_000_000Z && number a.dy 1Z 1_000_000_000Z
    && number a.west (-2_000_000_000Z) 2_000_000_000Z && number a.north (-2_000_000_000Z) 2_000_000_000Z && number a.area_west (-2_000_000_000Z) 2_000_000_000Z
    && number a.area_east (-2_000_000_000Z) 2_000_000_000Z && number a.area_south (-2_000_000_000Z) 2_000_000_000Z && number a.area_north (-2_000_000_000Z) 2_000_000_000Z
    && not (of_int a.area_east < of_int a.area_west) && not (of_int a.area_north < of_int a.area_south)
    && number (Iarray.length a.have) 0Z 20_000Z && number (Iarray.length a.want) 0Z 20_000Z && of_int (Iarray.length a.rain) = of_int (Iarray.length a.have)
    && (match Vox_iarray.at a.rain k with
        | None -> true
        | Some r -> of_int (Iarray.length r) = of_int a.nx * of_int a.ny && (match Vox_iarray.at r c with None -> true | Some v -> of_int v = -1_000_000_000_000Z || number v 0Z 10_000_000Z))
end

let (sides_say @ total) (a : archive) : {u : unit | Plain.sides a = Reach.covers a} = Plain.sides_def a; Reach.covers_def a

(* What makes an archive unusable: a place where the days differ, or their number; a day without rain; a
   missing value; or a side. *)
type because = Nothing | Lengths | Day of int | Dry_day of int | Missing of int * int | Side

(* Of an answer: [k] is any day and [c] any cell of the archive, and [wet] is a cell with rain on day [k]. *)
type reason = { why : because; wet : int }

let[@def] says (a : archive) (v : verdict) (r : reason) (k : int) (c : int) =
  let days = Iarray.length a.have in
  let day = 0 <= k && k < days in
  let cell (x : int) = 0 <= x && Bigint.( < ) (Bigint.of_int x) (cells a) in
  let equal = 0 < days && Iarray.length a.want = days && (not day || item a.have k = item a.want k) in
  let rained = a.marked = 1 || not day || (cell r.wet && 0 < value a k r.wet) in
  let whole = a.strict = 0 || not (day && cell c) || 0 <= value a k c in
  match v, r.why with
  | Refused, _ -> not (accepted a)
  | Days, Lengths -> accepted a && (days = 0 || Iarray.length a.want <> days)
  | Days, Day j -> accepted a && 0 <= j && j < days && item a.have j <> item a.want j
  | Dry, Dry_day j -> accepted a && equal && a.marked = 0 && 0 <= j && j < days && (not (cell c) || value a j c <= 0)
  | Gap, Missing (j, x) -> accepted a && equal && rained && a.strict = 1 && 0 <= j && j < days && cell x && value a j x = -1_000_000_000_000
  | Area, Side -> accepted a && equal && rained && whole && not (Plain.sides a)
  | Usable, Nothing -> accepted a && equal && rained && whole && Plain.sides a
  | _ -> false

let (products @ total) (x : {x : int | 1 <= x && x <= 1_000_000}) (y : {y : int | 1 <= y && y <= 1_000_000}) :
    {u : unit | let p = Bigint.mul (Bigint.of_int x) (Bigint.of_int y) in Bigint.( <= ) 1Z p && Bigint.( <= ) p 1_000_000_000_000Z} = Zone_mean.product x 1_000_000 y

let (row_of @ total) (a : {a : archive | accepted a}) (k : {k : int | 0 <= k && k < Iarray.length a.have}) :
    {r : column | Vox_iarray.at a.rain k === Some r && Bigint.of_int (Iarray.length r) = cells a && Accept.all_between 0 10_000_000 r} =
  accepted_def a; cells_def a; let t = { Accept.width = whole (cells a); low = 0; high = 10_000_000 } in
  Accept.table_ok_def t a.rain; Fill.every_at (Accept.row_ok t) a.rain k 0 (Iarray.length a.rain); Vox_iarray.at_get a.rain k;
  let r = Iarray.Refined.get a.rain k in
  Accept.row_ok_def t k r; products a.nx a.ny; whole_says (cells a); r

let (reasons @ total) (a : archive) (k : int) (c : int) : {r : reason | says a (check a) r k c} =
  let v = check a in
  let days = Iarray.length a.have in
  verdict_def a; same_days_def a; sides_say a;
  let day = 0 <= k && k < days in
  if not (accepted a) then begin let r = { why = Nothing; wet = 0 } in says_def a v r k c; r end
  else if not (same_days a) then begin
    let why = if days = 0 || Iarray.length a.want <> days then Lengths
      else begin let j = Fill.place (is_same a.want) a.have 0 in Vox_iarray.at_get a.have j; is_same_def a.want j (Iarray.Refined.get a.have j); item_def a.have j; Day j end in
    let r = { why; wet = 0 } in says_def a v r k c; r end
  else begin
    accepted_def a; Accept.switch_def a.strict; Accept.switch_def a.marked;
    if day then begin Fill.every_at (is_same a.want) a.have k 0 days; is_same_def a.want k (Iarray.Refined.get a.have k); item_def a.have k end else ();
    if a.marked = 0 && not (Fill.every is_wet a.rain 0 (Iarray.length a.rain)) then begin
      let j = Fill.place is_wet a.rain 0 in
      let row = row_of a j in
      is_wet_def j row; value_def a j c; item_def row c;
      if 0 <= c && c < Iarray.length row then begin Fill.every_at is_no_rain row c 0 (Iarray.length row); is_no_rain_def c (Iarray.Refined.get row c) end else ();
      let r = { why = Dry_day j; wet = 0 } in says_def a v r k c; r end
    else begin
      let wet = if a.marked = 0 && day then begin
          let row = row_of a k in
          Fill.every_at is_wet a.rain k 0 (Iarray.length a.rain); Vox_iarray.at_get a.rain k; is_wet_def k row;
          let x = Fill.place is_no_rain row 0 in
          Vox_iarray.at_get row x; is_no_rain_def x (Iarray.Refined.get row x); value_def a k x; item_def row x; x end else 0 in
      if a.strict = 1 && not (Fill.every is_full a.rain 0 (Iarray.length a.rain)) then begin
        let j = Fill.place is_full a.rain 0 in
        let row = row_of a j in
        is_full_def j row;
        let x = Fill.place is_present row 0 in
        Vox_iarray.at_get row x; is_present_def x (Iarray.Refined.get row x); value_def a j x; item_def row x;
        let r = { why = Missing (j, x); wet } in says_def a v r k c; r end
      else begin
        (if a.strict = 1 && day then begin
          let row = row_of a k in
          Fill.every_at is_full a.rain k 0 (Iarray.length a.rain); Vox_iarray.at_get a.rain k; is_full_def k row; value_def a k c; item_def row c;
          if 0 <= c && c < Iarray.length row then begin
            Fill.every_at is_present row c 0 (Iarray.length row); is_present_def c (Iarray.Refined.get row c);
            Accept.all_between_def 0 10_000_000 row; Fill.every_at ((Accept.between 0) 10_000_000) row c 0 (Iarray.length row); Accept.between_def 0 10_000_000 c (Iarray.Refined.get row c) end else () end
         else ());
        let r = { why = (if Reach.covers a then Nothing else Side); wet } in says_def a v r k c; r end
    end
  end

(* {2 What is refused}  An archive is accepted when all of its values are fine, and when it is not
   there is a place where one is not. *)

let (number_says @ total) (v : int) (low : int) (high : int) : {u : unit | Plain.number v (Bigint.of_int low) (Bigint.of_int high) = (low <= v && v <= high)} = Plain.number_def v (Bigint.of_int low) (Bigint.of_int high)

let (edge_says @ total) (v : int) : {u : unit | Plain.number v (-2_000_000_000Z) 2_000_000_000Z = (-2_000_000_000 <= v && v <= 2_000_000_000)} = number_says v (-2_000_000_000) 2_000_000_000

type place = { row : int; at : int }

let (accepted_says @ total) (a : {a : archive | accepted a}) (k : int) (c : int) : {u : unit | Plain.fine a k c} =
  accepted_def a; Plain.fine_def a k c; Accept.switch_def a.strict; Accept.switch_def a.marked; edge_def a.west; edge_def a.north; edge_def a.area_west; edge_def a.area_south; edge_def a.area_east; edge_def a.area_north;
  number_says a.strict 0 1; number_says a.marked 0 1; number_says a.nx 1 1_000_000; number_says a.ny 1 1_000_000; number_says a.dx 1 1_000_000_000; number_says a.dy 1 1_000_000_000;
  edge_says a.west; edge_says a.north; edge_says a.area_west; edge_says a.area_east; edge_says a.area_south; edge_says a.area_north; number_says (Iarray.length a.have) 0 20_000; number_says (Iarray.length a.want) 0 20_000;
  Vox_iarray.at_outside a.rain k;
  if 0 <= k && k < Iarray.length a.have then begin
    let r = row_of a k in
    cells_def a; Vox_iarray.at_outside r c; Accept.all_between_def 0 10_000_000 r;
    if 0 <= c && c < Iarray.length r then begin
      Vox_iarray.at_get r c; Fill.every_at ((Accept.between 0) 10_000_000) r c 0 (Iarray.length r); let v = Iarray.Refined.get r c in Accept.between_def 0 10_000_000 c v; number_says v 0 10_000_000 end else () end else ()

let (refused_says @ total) (a : {a : archive | not (accepted a)}) : {p : place | not (Plain.fine a p.row p.at)} =
  accepted_def a; Accept.switch_def a.strict; Accept.switch_def a.marked; edge_def a.west; edge_def a.north; edge_def a.area_west; edge_def a.area_south; edge_def a.area_east; edge_def a.area_north;
  number_says a.strict 0 1; number_says a.marked 0 1; number_says a.nx 1 1_000_000; number_says a.ny 1 1_000_000; number_says a.dx 1 1_000_000_000; number_says a.dy 1 1_000_000_000;
  edge_says a.west; edge_says a.north; edge_says a.area_west; edge_says a.area_east; edge_says a.area_south; edge_says a.area_north; number_says (Iarray.length a.have) 0 20_000; number_says (Iarray.length a.want) 0 20_000;
  let t = { Accept.width = whole (cells a); low = 0; high = 10_000_000 } in
  Accept.table_ok_def t a.rain; cells_def a;
  if 1 <= a.nx && a.nx <= 1_000_000 && 1 <= a.ny && a.ny <= 1_000_000 && Iarray.length a.rain = Iarray.length a.have && not (Accept.table_ok t a.rain) then begin
    products a.nx a.ny; whole_says (cells a);
    let k = Fill.place (Accept.row_ok t) a.rain 0 in
    Vox_iarray.at_get a.rain k;
    let r = Iarray.Refined.get a.rain k in
    Accept.row_ok_def t k r; Accept.all_between_def 0 10_000_000 r;
    if Iarray.length r <> whole (cells a) then begin Plain.fine_def a k 0; { row = k; at = 0 } end
    else begin
      let c = Fill.place ((Accept.between 0) 10_000_000) r 0 in
      Vox_iarray.at_get r c; Accept.between_def 0 10_000_000 c (Iarray.Refined.get r c); number_says (Iarray.Refined.get r c) 0 10_000_000; Plain.fine_def a k c; { row = k; at = c } end
  end else begin Plain.fine_def a 0 0; { row = 0; at = 0 } end
