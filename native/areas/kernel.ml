(* The code that ships. Every total is proved equal to its definition in [Zone]. *)
open Zone

(* The areas of three codes, in square centimetres. *)
type totals = #{ a : int; b : int; c : int }

(* The code of a pixel, as [Zone.meaning] defines it. *)
let[@inline] (code @ total) (inside : bool) (value : int) :
    {g : code | g = meaning inside value} =
  ghost_ (meaning_def inside value);
  if inside then (if 1 <= value && value <= 13 then value else 14) else 15

let (get @ total) (row : row) (i : {i : int | 0 <= i && i < Iarray.length row}) :
    {v : int | v = pixel row i} =
  let v : int = Iarray.Refined.get row i in
  ghost_ (pixel_def row i);
  v

let (ground @ total) (a : areas) (r : {r : int | 0 <= r && r < Iarray.length a}) :
    {v : int | v = area_at a r && 0 <= v && v <= 2_000_000_000} =
  let v : int = Iarray.Refined.get a r in
  ghost_ (area_at_def a r; area_at_range a r);
  v

let[@inline] (only @ total) (x : int) (g : int) (p : int) :
    {k : int | k = (if x = g then p else 0)} =
  if x = g then p else 0

let rec (scan @ total) (row : row) (p : pixel_area) (g : int) (h : int) (k : int)
    (i : {i : int | 0 <= i && i <= Iarray.length row})
    (a : {t : int | t = part row p g i}) (b : {t : int | t = part row p h i})
    (c : {t : int | t = part row p k i}) :
    {t : totals | t.#a = part row p g (Iarray.length row)
      && t.#b = part row p h (Iarray.length row)
      && t.#c = part row p k (Iarray.length row)} =
  if i = Iarray.length row then #{ a; b; c }
  else
    let x = get row i in
    ghost_ (part_def row p g (i + 1); part_def row p h (i + 1); part_def row p k (i + 1);
            part_range row p g i; part_range row p h i; part_range row p k i);
    scan row p g h k (i + 1) (a + only x g p) (b + only x h p) (c + only x k p)
[@@decreases let i : int = i in Iarray.length row - i]

let (row @ total) (z : rows) (a : {a : areas | Iarray.length a = Iarray.length z})
    (g : int) (h : int) (k : int) (r : {r : int | 0 <= r && r < Iarray.length z}) :
    {t : totals | t.#a = in_row z a g r && t.#b = in_row z a h r && t.#c = in_row z a k r} =
  let v : row = Iarray.Refined.get z r in
  let p = ground a r in
  ghost_ (part_def v p g 0; part_def v p h 0; part_def v p k 0;
          in_row_def z a g r; in_row_def z a h r; in_row_def z a k r);
  scan v p g h k 0 0 0 0

(* One more row in a total. *)
let[@inline] (add @ total) (z : rows) (a : areas) (g : int) (r : {r : int | 0 <= r && r < 40_000})
    (t : {t : int | t = area z a g r}) (k : {k : int | k = in_row z a g r}) :
    {t : int | t = area z a g (r + 1)} =
  ghost_ (area_def z a g (r + 1); area_range z a g r; in_row_range z a g r);
  t + k

let rec (loop @ total) (z : rows) (a : {a : areas | Iarray.length a = Iarray.length z})
    (g : int) (h : int) (k : int) (r : {r : int | 0 <= r && r <= Iarray.length z})
    (ta : {t : int | t = area z a g r}) (tb : {t : int | t = area z a h r})
    (tc : {t : int | t = area z a k r}) :
    {t : totals | t.#a = area z a g (Iarray.length z)
      && t.#b = area z a h (Iarray.length z) && t.#c = area z a k (Iarray.length z)} =
  if r = Iarray.length z then #{ a = ta; b = tb; c = tc }
  else
    let t = row z a g h k r in
    loop z a g h k (r + 1) (add z a g r ta t.#a) (add z a h r tb t.#b) (add z a k r tc t.#c)
[@@decreases let r : int = r in Iarray.length z - r]

(* The areas of the codes [g], [h] and [k] in a whole zone. *)
let (totals @ total) (z : rows) (a : {a : areas | Iarray.length a = Iarray.length z})
    (g : int) (h : int) (k : int) :
    {t : totals | t.#a = area z a g (Iarray.length z)
      && t.#b = area z a h (Iarray.length z) && t.#c = area z a k (Iarray.length z)} =
  ghost_ (area_def z a g 0; area_def z a h 0; area_def z a k 0);
  loop z a g h k 0 0 0 0
