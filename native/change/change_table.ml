(* The areas of the codes of change of one theme in one watershed. *)
open Zone
open Change_kernel

(* {1 Specification} *)

(* The area of all codes below [g] that stand for a change. *)
let[@def] rec changed_area (t : int) (z : rows) (a : areas) (n : int) (g : int) =
  if 0 < g then
    changed_area t z a n (g - 1) + (if Change_laws.changed t (g - 1) then area z a (g - 1) n else 0)
  else 0
[@@decreases let g : int = g in if 0 < g then g else 0]

(* The same for the codes that stand for land with the same group in both periods. *)
let[@def] unchanged_area (t : int) (z : rows) (a : areas) (n : int) =
  if t = 4 then area z a 7 n + area z a 8 n + area z a 9 n else area z a 1 n

(* {1 No pixel has code 0, 11, 12 or 13} *)

let[@def] unused (g : int) = g = 0 || (11 <= g && g <= 13)

let rec (part_unused @ total) (t : Change_spec.theme) (a : row) (b : row) (c : row) (d : row)
    (e : row) (f : row) (z : row) (p : int) (g : {g : int | unused g})
    (n : {n : int | 0 <= n && row_holds t a b c d e f z n}) :
    {u : unit | part z p g n = 0} =
  part_def z p g n; row_holds_def t a b c d e f z n; unused_def g;
  if n = 0 then () else begin
    let i = n - 1 in
    Change_laws.code_range t (pixel a i <> 15) (pixel a i) (pixel b i) (pixel c i)
      (pixel d i) (pixel e i) (pixel f i);
    part_unused t a b c d e f z p g i
  end
[@@decreases let n : int = n in n]

let rec (area_unused @ total) (t : Change_spec.theme) (y : years) (z : rows) (a : areas)
    (g : {g : int | unused g}) (n : {n : int | 0 <= n && lines_hold t y z n}) :
    {u : unit | area z a g n = 0} =
  area_def z a g n; lines_hold_def t y z n;
  if n = 0 then () else begin
    let r = n - 1 in
    line_holds_def t y z r; in_row_def z a g r;
    let v : row = Iarray.Refined.get z r in
    let w : {w : int | w = Iarray.length v && 0 <= w} = Iarray.length v in
    part_unused t (Iarray.Refined.get y.a r) (Iarray.Refined.get y.b r) (Iarray.Refined.get y.c r)
      (Iarray.Refined.get y.d r) (Iarray.Refined.get y.e r) (Iarray.Refined.get y.f r)
      v (area_at a r) g w;
    area_unused t y z a g r
  end
[@@decreases let n : int = n in n]

(* {1 The table} *)

(* Areas in square centimetres. [c1] to [c9] are the areas of the codes of the theme,
   [other] of the pairs that the theme does not count, [missing] of the pixels without
   data, [total] of the watershed and [changed] of all codes of change. *)
type table = {
  c1 : int; c2 : int; c3 : int; c4 : int; c5 : int; c6 : int; c7 : int; c8 : int; c9 : int;
  other : int; missing : int; total : int; changed : int }

(* What a table says about a zone [z] whose rows have pixels of areas [a]. *)
let[@def] tells (t : int) (z : rows) (a : areas) (x : table) =
  let n : int = Iarray.length z in
  x.c1 = area z a 1 n && x.c2 = area z a 2 n && x.c3 = area z a 3 n
  && x.c4 = area z a 4 n && x.c5 = area z a 5 n && x.c6 = area z a 6 n
  && x.c7 = area z a 7 n && x.c8 = area z a 8 n && x.c9 = area z a 9 n
  && x.other = area z a 10 n && x.missing = area z a 14 n
  && x.total = Laws.below z a 15 n
  && x.changed = changed_area t z a n 16

(* The parts of the table make up the watershed: nothing is lost or counted twice. *)
let[@def] complete (t : int) (z : rows) (a : areas) (x : table) =
  x.total = x.c1 + (x.c2 + x.c3 + x.c4 + x.c5 + x.c6) + (x.c7 + x.c8 + x.c9) + x.other + x.missing
  && x.total = x.changed + unchanged_area t z a (Iarray.length z) + x.other + x.missing
  && 0 <= x.changed && x.changed <= x.total && 0 <= x.other && 0 <= x.missing

let (sum_five @ total) (z : rows) (a : areas) (n : int) (g : {g : int | 0 <= g && g <= 10}) :
    {u : unit | Laws.sum z a n (g + 5) = Laws.sum z a n g + area z a g n + area z a (g + 1) n
      + area z a (g + 2) n + area z a (g + 3) n + area z a (g + 4) n} =
  Laws.sum_def z a n (g + 1); Laws.sum_def z a n (g + 2); Laws.sum_def z a n (g + 3);
  Laws.sum_def z a n (g + 4); Laws.sum_def z a n (g + 5)

let (change_five @ total) (t : int) (z : rows) (a : areas) (n : int)
    (g : {g : int | 0 <= g && g <= 10}) :
    {u : unit | changed_area t z a n (g + 5) = changed_area t z a n g
      + (if Change_laws.changed t g then area z a g n else 0)
      + (if Change_laws.changed t (g + 1) then area z a (g + 1) n else 0)
      + (if Change_laws.changed t (g + 2) then area z a (g + 2) n else 0)
      + (if Change_laws.changed t (g + 3) then area z a (g + 3) n else 0)
      + (if Change_laws.changed t (g + 4) then area z a (g + 4) n else 0)} =
  changed_area_def t z a n (g + 1); changed_area_def t z a n (g + 2);
  changed_area_def t z a n (g + 3); changed_area_def t z a n (g + 4);
  changed_area_def t z a n (g + 5)

let (assoc @ total) (p : int) (q : int) (a : int) (b : int) :
    {u : unit | p + q + a + b = p + (q + a + b)} = ()

let (assoc_three @ total) (p : int) (a : int) (b : int) (c : int) :
    {u : unit | p + a + b + c = p + (a + b + c)} = ()

(* The changed area of the first five codes, and then of the next five. *)
let (changes_low @ total) (t : Change_spec.theme) (z : rows) (a : areas) (n : int) :
    {u : unit | changed_area t z a n 5
      = (if t = 4 then area z a 1 n + (area z a 2 n + area z a 3 n + area z a 4 n)
         else area z a 2 n + area z a 3 n + area z a 4 n)} =
  changed_area_def t z a n 0; change_five t z a n 0;
  assoc_three (area z a 1 n) (area z a 2 n) (area z a 3 n) (area z a 4 n);
  Change_laws.changed_def t 0; Change_laws.changed_def t 1; Change_laws.changed_def t 2;
  Change_laws.changed_def t 3; Change_laws.changed_def t 4

let (changes_high @ total) (t : Change_spec.theme) (z : rows) (a : areas) (n : int) :
    {u : unit | changed_area t z a n 10
      = (if t = 4 then changed_area t z a n 5 + area z a 5 n + area z a 6 n
         else changed_area t z a n 5 + area z a 5 n + area z a 6 n
           + (area z a 7 n + area z a 8 n + area z a 9 n))} =
  change_five t z a n 5;
  assoc_three (changed_area t z a n 5 + area z a 5 n + area z a 6 n)
    (area z a 7 n) (area z a 8 n) (area z a 9 n);
  Change_laws.changed_def t 5; Change_laws.changed_def t 6; Change_laws.changed_def t 7;
  Change_laws.changed_def t 8; Change_laws.changed_def t 9

let (changes_none @ total) (t : Change_spec.theme) (z : rows) (a : areas) (n : int) :
    {u : unit | changed_area t z a n 16 = changed_area t z a n 10} =
  change_five t z a n 10; changed_area_def t z a n 16;
  Change_laws.changed_def t 10; Change_laws.changed_def t 11; Change_laws.changed_def t 12;
  Change_laws.changed_def t 13; Change_laws.changed_def t 14; Change_laws.changed_def t 15

let (changes @ total) (t : Change_spec.theme) (z : rows) (a : areas) (n : int) :
    {u : unit | changed_area t z a n 16
      = (if t = 4
         then area z a 1 n
           + (area z a 2 n + area z a 3 n + area z a 4 n + area z a 5 n + area z a 6 n)
         else (area z a 2 n + area z a 3 n + area z a 4 n + area z a 5 n + area z a 6 n)
           + (area z a 7 n + area z a 8 n + area z a 9 n))} =
  changes_low t z a n; changes_high t z a n; changes_none t z a n;
  assoc (area z a 1 n) (area z a 2 n + area z a 3 n + area z a 4 n) (area z a 5 n) (area z a 6 n)

(* The changed area is part of the watershed. As the sum of the areas below each code stays
   in range, so does this one. *)
let rec (changed_range @ total) (t : Change_spec.theme) (z : rows) (a : areas)
    (n : {n : int | 0 <= n && n <= 40_000}) (g : {g : int | 0 <= g && g <= 15}) :
    {u : unit | 0 <= changed_area t z a n g && changed_area t z a n g <= Laws.below z a g n} =
  changed_area_def t z a n g; Laws.below_range z a g n;
  if g = 0 then () else begin
    let h : {h : int | h = g - 1 && 0 <= h && h <= 14} = g - 1 in
    changed_range t z a n h; Laws.below_range z a h n;
    Laws.step z a h n; area_range z a h n
  end
[@@decreases let g : int = g in g]

let (changed_bounds @ total) (t : Change_spec.theme) (z : rows) (a : areas)
    (n : {n : int | 0 <= n && n <= 40_000}) :
    {u : unit | 0 <= changed_area t z a n 16 && changed_area t z a n 16 <= Laws.below z a 15 n} =
  changed_range t z a n 15; changed_area_def t z a n 16; Change_laws.changed_def t 15

(* The eleven codes that a pixel of the watershed can have make up its area. *)
let (whole @ total) (t : Change_spec.theme) (y : years) (z : {z : rows | holds t y z}) (a : areas)
    (n : {n : int | n = Iarray.length z}) :
    {u : unit | Laws.below z a 15 n
      = area z a 1 n
        + (area z a 2 n + area z a 3 n + area z a 4 n + area z a 5 n + area z a 6 n)
        + (area z a 7 n + area z a 8 n + area z a 9 n) + area z a 10 n + area z a 14 n} =
  holds_def t y z;
  unused_def 0; unused_def 11; unused_def 12; unused_def 13;
  area_unused t y z a 0 n; area_unused t y z a 11 n;
  area_unused t y z a 12 n; area_unused t y z a 13 n;
  let _ : {k : unit | Laws.sum z a n 5
      = area z a 1 n + (area z a 2 n + area z a 3 n + area z a 4 n)} =
    Laws.sum_def z a n 0; sum_five z a n 0;
    assoc_three (area z a 1 n) (area z a 2 n) (area z a 3 n) (area z a 4 n) in
  let _ : {k : unit | Laws.sum z a n 10
      = area z a 1 n
        + (area z a 2 n + area z a 3 n + area z a 4 n + area z a 5 n + area z a 6 n)
        + (area z a 7 n + area z a 8 n + area z a 9 n)} =
    sum_five z a n 5;
    assoc (area z a 1 n) (area z a 2 n + area z a 3 n + area z a 4 n) (area z a 5 n) (area z a 6 n);
    assoc_three (area z a 1 n
        + (area z a 2 n + area z a 3 n + area z a 4 n + area z a 5 n + area z a 6 n))
      (area z a 7 n) (area z a 8 n) (area z a 9 n) in
  sum_five z a n 10; Laws.conserved z a

(* The same eleven terms, first the changed and then the unchanged ones. *)
let (regroup @ total) (c1 : int) (m : int) (l : int) (o : int) (g : int) :
    {u : unit | c1 + m + l + o + g = (m + l) + c1 + o + g} = ()

(* The numbers of a table, in groups: [m] for the codes 2 to 6 and [l] for 7 to 9. *)
let (parts @ total) (crops : bool) (c1 : int) (m : int) (l : int) (o : int) (g : int)
    (w : {w : int | w = c1 + m + l + o + g}) (k : {k : int | k = (if crops then c1 + m else m + l)})
    (s : {s : int | s = (if crops then l else c1)}) :
    {u : unit | w = k + s + o + g} =
  regroup c1 m l o g; if crops then () else ()

(* A record with the eleven areas and these two sums is the table of the zone. *)
let (table_is @ total) (t : Change_spec.theme) (y : years) (z : {z : rows | holds t y z}) (a : areas)
    (x : table) (crops : {b : bool | b = (t = 4)})
    (m : {m : int | m = x.c2 + x.c3 + x.c4 + x.c5 + x.c6}) (l : {l : int | l = x.c7 + x.c8 + x.c9
      && x.total = x.c1 + m + l + x.other + x.missing
      && x.changed = (if crops then x.c1 + m else m + l)
      && x.c1 = area z a 1 (Iarray.length z) && x.c2 = area z a 2 (Iarray.length z)
      && x.c3 = area z a 3 (Iarray.length z) && x.c4 = area z a 4 (Iarray.length z)
      && x.c5 = area z a 5 (Iarray.length z) && x.c6 = area z a 6 (Iarray.length z)
      && x.c7 = area z a 7 (Iarray.length z) && x.c8 = area z a 8 (Iarray.length z)
      && x.c9 = area z a 9 (Iarray.length z) && x.other = area z a 10 (Iarray.length z)
      && x.missing = area z a 14 (Iarray.length z)}) :
    {u : unit | tells t z a x && complete t z a x} =
  let n : {n : int | n = Iarray.length z && 0 <= n && n <= 40_000} = Iarray.length z in
  let u : {k : int | k = unchanged_area t z a n && k = (if crops then l else x.c1)} =
    unchanged_area_def t z a n; if crops then l else x.c1 in
  let _ : {k : unit | x.total = Laws.below z a 15 n} = whole t y z a n in
  let _ : {k : unit | x.changed = changed_area t z a n 16} = changes t z a n in
  parts crops x.c1 m l x.other x.missing x.total x.changed u;
  changed_bounds t z a n; area_range z a 10 n; area_range z a 14 n;
  tells_def t z a x; complete_def t z a x

let (table @ total) (t : Change_spec.theme) (y : years) (z : {z : rows | holds t y z})
    (a : {a : areas | Iarray.length a = Iarray.length z}) :
    {x : table | tells t z a x && complete t z a x} =
  let #{ Kernel.a = c1; b = c2; c = c3 } = Kernel.totals z a 1 2 3 in
  let #{ Kernel.a = c4; b = c5; c = c6 } = Kernel.totals z a 4 5 6 in
  let #{ Kernel.a = c7; b = c8; c = c9 } = Kernel.totals z a 7 8 9 in
  let #{ Kernel.a = other; b = missing; c = _ } = Kernel.totals z a 10 14 0 in
  let crops : {b : bool | b = (t = 4)} = let t : int = t in t = 4 in
  let m : {k : int | k = c2 + c3 + c4 + c5 + c6} = c2 + c3 + c4 + c5 + c6 in
  let l : {k : int | k = c7 + c8 + c9} = c7 + c8 + c9 in
  let total : {k : int | k = c1 + m + l + other + missing} = c1 + m + l + other + missing in
  let changed : {k : int | k = (if crops then c1 + m else m + l)} = if crops then c1 + m else m + l in
  let x = { c1; c2; c3; c4; c5; c6; c7; c8; c9; other; missing; total; changed } in
  ghost_ (table_is t y z a x crops m l);
  x

(* {1 From the maps to the table} *)

type answer = { ok : bool; zone : rows; table : table }

(* The zone that was built holds the codes of change of the six years, and the table has the
   areas of exactly that zone, with an area given for each row. It is refused as in
   [Change_kernel.zone], and when there are more or fewer areas than rows. *)
let areas_of_change (t : Change_spec.theme) (y : years) (a : areas) :
    {w : answer | (w.ok = false && w.table.total = -1 && w.table.changed = -1)
      || (w.ok && Iarray.length a = Iarray.length w.zone && holds t y w.zone && tells t w.zone a w.table && complete t w.zone a w.table)} =
  let w = Change_kernel.zone t y in
  let z = w.zone in
  if w.ok && Iarray.length a = Iarray.length z then { ok = true; zone = z; table = table t y z a }
  else
    { ok = false; zone = z;
      table = { c1 = -1; c2 = -1; c3 = -1; c4 = -1; c5 = -1; c6 = -1; c7 = -1; c8 = -1; c9 = -1;
                other = -1; missing = -1; total = -1; changed = -1 } }
