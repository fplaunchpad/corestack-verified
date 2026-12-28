(* The source of every new row or column, found by one walk over both. *)
open Axis_spec
open Borrow_iarray

(* {1 Bounds}  The two bounds of a place come together, and [top] is kept, so that a latitude is worked out once. *)

type bounds = { lo : Bigint.t; hi : Bigint.t }

let[@def] top_of (a : axis) : Bigint.t = match a with Rows (y0, _) -> Bounds_spec.place (Bigint.of_int y0) | _ -> 0Z
let[@def] has_size (a : axis) = match a with Metres d -> 1 <= d | Columns dx -> 1 <= dx | Rows (_, dy) -> 1 <= dy
type sized = {a : axis | has_size a}

module Steps = struct
  open Bigint
  let (not_below @ total) (x : {x : t | 0Z <= x}) (y : {y : t | 0Z <= y}) : {u : unit | 0Z <= x * y} = ()
  let (two @ total) (v : {v : t | 0Z <= v}) : {u : unit | v * Bounds_spec.wide_unit () <= v * (Bounds_spec.wide_unit () + 1Z)} = Bounds_spec.wide_unit_def ()
  let (bounds @ total) (a : sized) (top : {t : Bigint.t | t = top_of a}) (n : {n : int | Stdlib.( <= ) 0 n}) : {b : bounds | b.lo = low a n && b.hi = high a n && b.lo <= b.hi} =
    ghost_ (low_def a n; high_def a n; top_of_def a; has_size_def a);
    match a with
    | Metres d -> let v = of_int n * of_int d in { lo = v; hi = v }
    | Columns dx ->
      let v = of_int n * of_int dx in
      ghost_ (Bounds_spec.across_low_def (of_int dx) (of_int n); Bounds_spec.across_high_def (of_int dx) (of_int n); not_below (of_int n) (of_int dx); two v);
      { lo = v * Bounds_spec.wide_unit (); hi = v * (Bounds_spec.wide_unit () + 1Z) }
    | Rows (y0, dy) ->
      ghost_ (Bounds_spec.down_low_def (of_int y0) (of_int dy) (of_int n); Bounds_spec.down_high_def (of_int y0) (of_int dy) (of_int n);
              Bounds_spec.down_error_def (); Bounds_spec.north_unit_def (); Ground_spec.scale_def ());
      let v = Bounds_spec.north_unit () * (top - Bounds_spec.place (of_int y0 - of_int n * of_int dy)) in
      { lo = v - Bounds_spec.down_error (); hi = v + Bounds_spec.down_error () }

  (* The first row or column begins before the first centre. *)
  let (first @ total) (a : sized) : {u : unit | high a 0 <= centre a 0} =
    high_def a 0; centre_def a 0; parts_def a; has_size_def a;
    match a with
    | Metres _ -> ()
    | Columns dx -> Bounds_spec.across_high_def (of_int dx) 0Z; Bounds_spec.across_parts_def (); Bounds_spec.degree_def (); Bounds_spec.ten10_def ()
    | Rows (y0, dy) -> Bounds_spec.down_high_def (of_int y0) (of_int dy) 0Z; Bounds_spec.down_parts_def (); Bounds_spec.down_error_def (); Bounds_spec.north_unit_def ();
      Ground_spec.scale_def (); Ground_spec.ten20_def ()
  let (parts_above @ total) (a : axis) : {u : unit | 1Z <= parts a} =
    parts_def a; Bounds_spec.across_parts_def (); Bounds_spec.degree_def (); Bounds_spec.ten10_def (); Ground_spec.ten20_def (); Bounds_spec.down_parts_def (); Ground_spec.scale_def ()
  let (next @ total) (a : axis) (k : {k : int | Stdlib.( <= ) 0 k && Stdlib.( < ) k 4_000_000_000_000_000_000}) : {u : unit | centre a k <= centre a (Stdlib.( + ) k 1)} =
    parts_above a; centre_def a k; centre_def a (Stdlib.( + ) k 1);
    let q = ghost_ (of_int k) in let _ : {u : unit | (25_000Z * (q + 1Z) + 12_500Z) * parts a = (25_000Z * q + 12_500Z) * parts a + 25_000Z * parts a} = () in ()
end

(* {1 The walk} *)

(* A change of a later place leaves what is known of the first [m]. *)
let rec (sure_keeps @ total) (a : axis) (n : int) (t : int iarray) (m : int) (i : {i : int | m <= i}) (v : int) :
    {u : unit | sources_sure a n (Vox_iarray.updated t i v) m = sources_sure a n t m} =
  sources_sure_def a n t m; sources_sure_def a n (Vox_iarray.updated t i v) m;
  if 0 < m then begin
    let u = Vox_iarray.updated t i v in
    Vox_iarray.updated_read t i v (m - 1); Vox_iarray.updated_length t i v; Walk_spec.at_def t (m - 1); Walk_spec.at_def u (m - 1);
    (if m - 1 < Iarray.length t then begin Vox_iarray.at_get t (m - 1); Vox_iarray.at_get u (m - 1) end else ());
    sure_keeps a n t (m - 1) i v end else ()
[@@decreases let m : int = m in if 0 < m then m else 0]

type found = { list : int Owned_array.t; sure : bool @@ aliased }

(* The new rows or columns from [k] on. The source one [r] begins at or before the centre of [k], and [next] has the bounds of the end of [r]. *)
let rec (walk @ total) (a : sized) (n : {n : int | 1 <= n && n <= 1_000_000}) (m : {m : int | 1 <= m && m <= 16_777_216}) (top : {t : Bigint.t | t = top_of a}) (parts : {p : Bigint.t | p = parts a})
    (last : {b : bounds | b.lo = low a n && b.hi = high a n && Bigint.( <= ) b.lo b.hi})
    (k : {k : int | 0 <= k && k <= m}) (r : {r : int | 0 <= r && r < n && Bigint.( <= ) (high a r) (centre a k)}) (next : {b : bounds | b.lo = low a (r + 1) && b.hi = high a (r + 1)})
    (sure : bool) (t : {t : int Owned_array.t | Iarray.length (Owned_array.contents t) = m && Fill.every (is_from { a; n }) (Owned_array.contents t) 0 k && sure = sources_sure a n (Owned_array.contents t) k} @ unique) :
    {f : found | Iarray.length (Owned_array.contents f.list) = m && Fill.every (is_from { a; n }) (Owned_array.contents f.list) 0 m && f.sure = sources_sure a n (Owned_array.contents f.list) m} @ unique =
  if k = m then { list = t; sure }
  else begin
    let p = Bigint.( * ) (Bigint.( + ) (Bigint.( * ) 25_000Z (Bigint.of_int k)) 12_500Z) parts in
    ghost_ (centre_def a k; Steps.next a k);
    let before = ghost_ (Owned_array.contents (borrow_ t)) in
    let far = Bigint.( <= ) last.lo p in
    if far || Bigint.( < ) p next.hi then begin
      let v = if far then -1 else r in
      let good = if far then Bigint.( <= ) last.hi p else Bigint.( < ) p next.lo in
      ghost_ (is_from_def { a; n } k v; is_source_def a n k v; source_sure_def a n k v; sure_keeps a n before k k v;
              Vox_iarray.updated_read before k v k; Vox_iarray.updated_length before k v; sources_sure_def a n (Vox_iarray.updated before k v) (k + 1);
              Walk_spec.at_def (Vox_iarray.updated before k v) k; Vox_iarray.at_get (Vox_iarray.updated before k v) k;
              Near_all.keeps_before (is_from { a; n }) before 0 k k v; Near_all.one_longer (is_from { a; n }) (Vox_iarray.updated before k v) 0 k);
      walk a n m top parts last (k + 1) r next (good && sure) (Owned_array.set t k v)
    end else walk a n m top parts last k (r + 1) (Steps.bounds a top (r + 2)) sure t
  end
[@@decreases let m : int = m in let k : int = k in let n : int = n in let r : int = r in (m - k) + (n - r)]

(* The list for [m] new rows or columns. [room] gives an array of the right length. *)
type sources = { of_each : int iarray; all_sure : bool }
let (sources @ total) (a : sized) (n : {n : int | 1 <= n && n <= 1_000_000}) (m : {m : int | 1 <= m && m <= 16_777_216}) (room : {t : int iarray | Iarray.length t = m}) :
    {s : sources | Iarray.length s.of_each = m && Fill.every (is_from { a; n }) s.of_each 0 m && s.all_sure = sources_sure a n s.of_each m} =
  ghost_ (Steps.first a; Fill.every_def (is_from { a; n }) room 0 0; sources_sure_def a n room 0; top_of_def a);
  let top = (match a with Rows (y0, _) -> Bounds_spec.place (Bigint.of_int y0) | _ -> 0Z) in
  let f = walk a n m top (parts a) (Steps.bounds a top n) 0 0 (Steps.bounds a top 1) true (Owned_array.of_iarray room) in
  { of_each = Owned_array.into_iarray f.list; all_sure = f.sure }
