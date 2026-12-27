(* The code that joins land, rain and evapotranspiration, proved equal to [Join_spec].

   Arrays are first filled by [Iarray.init], about which nothing is proved, and then
   compared with their definition, one place after the other. *)
open Join_spec
open Join_laws

let[@inline] (get @ total) (a : int iarray) (i : int) : {v : int | v = cell a i} =
  ghost_ (cell_def a i);
  if 0 <= i && i < Iarray.length a then Iarray.Refined.get a i else -1

let rec (all_within @ total) (s : int iarray) (low : int) (high : int) (i : {i : int | 0 <= i}) :
    {b : bool | b = within s low high i} =
  ghost_ (within_def s low high i);
  if i < Iarray.length s then
    let v : int = get s i in
    low <= v && v <= high && all_within s low high (i + 1)
  else true
[@@decreases let i : int = i in if i < Iarray.length s then Iarray.length s - i else 0]

(* {1 Codes and dates} *)

let (cover_of @ total) (kind : int) (s : int) : {c : int | c = cover kind s} =
  ghost_ (cover_def kind s);
  match kind with
  | 1 -> 5
  | 2 | 3 | 4 -> 7
  | 5 | 12 -> 2
  | 6 | 13 -> 0
  | 7 -> 3
  | 8 -> if s = 0 then 4 else 2
  | 9 -> if s = 1 then 4 else 2
  | 10 -> if s = 2 then 2 else 4
  | 11 -> 4
  | _ -> -1

let (group_of @ total) (soil : int) : {g : int | g = group soil} =
  ghost_ (group_def soil);
  if 1 <= soil && soil <= 4 then soil - 1
  else if 11 <= soil && soil <= 14 then soil - 11
  else if soil = 0 then 3
  else -1

let (slope_of @ total) (gradient : int) : {m : int | m = slope gradient} =
  ghost_ (slope_def gradient);
  if 0 <= gradient && gradient <= 1_000_000_000 then Int.Refined.div (gradient + 50) 100 else -1

let (first_of @ total) (j : year) (s : int) : {d : int | d = start j s} =
  ghost_ (start_def j s; july_def j; july_def (j + 1));
  let a = 5 + 365 * j + Int.Refined.div (j + 1) 4 in
  let b = 370 + 365 * j + Int.Refined.div (j + 2) 4 in
  if s <= 0 then a else if s = 1 then a + 123 else if s = 2 then b - 122 else b

(* {1 Land} *)

type place = {i : int | 0 <= i && i < 1_000_000}

let (area_at @ total) (l : terrain) (j : int) (i : place) : {a : int | a = area_of l j i} =
  ghost_ (area_of_def l j i);
  if get l.kind i = 0 then 0
  else if 0 <= l.years && l.years <= 81 && 0 <= j && j < l.years then get l.area (l.years * i + j)
  else -1

type three = #{ d : int; a : int; w : int }

let (retained_by @ total) (l : terrain) (s : int) (i : int) :
    {t : three | t.#d = retained l s 0 i && t.#a = retained l s 1 i && t.#w = retained l s 2 i} =
  ghost_ (retained_def l s 0 i; retained_def l s 1 i; retained_def l s 2 i);
  let k = get l.kind i in
  if k = 0 then #{ d = 10_000_000; a = 10_000_000; w = 10_000_000 }
  else begin
    let c = cover_of k s in
    let g = group_of (get l.soil i) in
    let m = slope_of (get l.gradient i) in
    ghost_ (Spec.known_def c g m);
    if 0 <= c && c <= 7 && 0 <= g && g <= 3 && 0 <= m then begin
      let ro = l.water_runs_off in
      ghost_ (Spec.entry_def Table.ground ro c g m 0; Spec.entry_def Table.ground ro c g m 1;
              Spec.entry_def Table.ground ro c g m 2; Spec.bin_def m; Spec.place_def c g (Spec.bin m));
      if c >= 6 then
        if ro then #{ d = 0; a = 0; w = 0 }
        else #{ d = 10_000_000; a = 10_000_000; w = 10_000_000 }
      else begin
        let b = if m >= 5_000 then 100 else Int.Refined.div m 50 in
        let i = 3 * (101 * (4 * c + g) + b) in
        #{ d = Kernel.get Table.ground 0 10_000_000 (-1) i;
           a = Kernel.get Table.ground 0 10_000_000 (-1) (i + 1);
           w = Kernel.get Table.ground 0 10_000_000 (-1) (i + 2) }
      end
    end else #{ d = -1; a = -1; w = -1 }
  end

(* {1 The land of a season as arrays} *)

type layer = { dry : int iarray; average : int iarray; wet : int iarray; ground : int iarray }

(* The first [n] places of the arrays hold what [Join_spec] says. *)
let[@def] rec fits (y : layer) (l : terrain) (j : int) (s : int) (n : int) =
  if 0 < n then
    Spec.held y.dry (n - 1) = retained l s 0 (n - 1)
    && Spec.held y.average (n - 1) = retained l s 1 (n - 1)
    && Spec.held y.wet (n - 1) = retained l s 2 (n - 1)
    && Spec.part_at y.ground (n - 1) = area_of l j (n - 1)
    && fits y l j s (n - 1)
  else true
[@@decreases let n : int = n in if 0 < n then n else 0]

let rec (check @ total) (y : layer) (l : terrain) (j : int) (s : int)
    (n : {n : int | 0 <= n && n <= 1_000_000}) : {b : bool | b = fits y l j s n} =
  ghost_ (fits_def y l j s n);
  if n = 0 then true
  else begin
    let i = n - 1 in
    let t = retained_by l s i in
    Kernel.held y.dry i = t.#d && Kernel.held y.average i = t.#a && Kernel.held y.wet i = t.#w
    && Kernel.part y.ground i = area_at l j i && check y l j s i
  end
[@@decreases let n : int = n in n]

let rec (same_area @ total) (y : layer) (l : terrain) (j : int) (s : int)
    (n : {n : int | 0 <= n && n <= 1_000_000 && fits y l j s n}) :
    {u : unit | Spec.area y.ground n = land_area l j n} =
  fits_def y l j s n; Spec.area_def y.ground n; land_area_def l j n;
  if n = 0 then () else same_area y l j s (n - 1)
[@@decreases let n : int = n in n]

let[@def] of_wetness (y : layer) (w : Spec.wetness) =
  match w with Spec.Dry -> y.dry | Spec.Average -> y.average | Spec.Wet -> y.wet

let rec (same_volume @ total) (y : layer) (l : terrain) (j : int) (s : int) (w : Spec.wetness)
    (p : int) (n : {n : int | 0 <= n && n <= 1_000_000 && fits y l j s n}) :
    {u : unit | Spec.volume (of_wetness y w) y.ground p n = volume l j s (column w) p n} =
  fits_def y l j s n; Spec.volume_def (of_wetness y w) y.ground p n;
  volume_def l j s (column w) p n; column_def w; of_wetness_def y w;
  if n = 0 then () else same_volume y l j s w p (n - 1)
[@@decreases let n : int = n in n]

(* {1 Runoff} *)

type size = {n : int | 0 <= n && n <= 1_000_000}

type day = {d : int | 0 <= d && d <= 40_000}

let (same_day @ total) (y : layer) (l : terrain)
    (n : {n : size | Iarray.length y.dry = n && Iarray.length y.average = n
      && Iarray.length y.wet = n && Iarray.length y.ground = n})
    (rain : int iarray) (j : int) (s : {s : int | fits y l j s n}) (d : int) :
    {u : unit | Spec.watershed_day rain y.dry y.average y.wet y.ground d = runoff_in l n rain j s d} =
  let w = Spec.wetness (Spec.five rain d) in
  let p = Spec.at rain d in
  Spec.watershed_day_def rain y.dry y.average y.wet y.ground d;
  runoff_in_def l n rain j s d;
  Spec.depth_when_def y.dry y.average y.wet y.ground p w;
  same_area y l j s n; same_volume y l j s w p n; of_wetness_def y w;
  Spec.depth_def y.dry y.ground p; Spec.depth_def y.average y.ground p; Spec.depth_def y.wet y.ground p;
  match w with Spec.Dry -> () | Spec.Average -> () | Spec.Wet -> ()

(* The days from [low] to [d - 1], all in season [s] of year [j], in front of [days]. *)
let rec (block @ total) (l : terrain) (y : layer)
    (n : {n : size | Iarray.length y.dry = n && Iarray.length y.average = n
      && Iarray.length y.wet = n && Iarray.length y.ground = n
      && Spec.area y.ground n <= 2_000_000_000_000})
    (rain : int iarray) (j : year) (s : {s : int | 0 <= s && s <= 2 && fits y l j s n})
    (w : {w : int | w = Spec.area y.ground n}) (e : day)
    (low : {d : int | 0 <= d && start j s <= d})
    (d : {d : int | low <= d && d <= start j (s + 1) && d <= Iarray.length rain && d <= e})
    (total : {t : int | t = Spec.five rain d}) (missing : {t : int | t = Spec.gaps rain d})
    (days : {q : int list | q === runoffs l n rain d e}) :
    {q : int list | q === runoffs l n rain low e} =
  if d = low then days
  else begin
    let c = d - 1 in
    let #{ Kernel.total; missing } = Kernel.back rain c total missing in
    let q = Kernel.watershed_day rain y.dry y.average y.wet y.ground w c total missing in
    ghost_ (same_day y l n rain j s c; season_is c j s; runoff_def l n rain c;
            runoffs_def l n rain c e);
    block l y n rain j s w e low c total missing (q :: days)
  end
[@@decreases let d : int = d in let low : int = low in d - low]

type answer = { ok : bool; days : int list }

let no = { ok = false; days = [] }

let layer (l : terrain) (j : int) (s : int) (n : size) : layer =
  let fill (f : place -> int) : int iarray =
    (Iarray.init : int -> local_ (int -> int) -> int iarray) n
      (fun i -> if 0 <= i && i < 1_000_000 then f i else -1) in
  { dry = fill (fun i -> let t = retained_by l s i in t.#d);
    average = fill (fun i -> let t = retained_by l s i in t.#a);
    wet = fill (fun i -> let t = retained_by l s i in t.#w);
    ground = fill (fun i -> area_at l j i) }

let[@inline] (cap @ total) (d : int) (e : int) : {c : int | c = (if d < e then d else e)} =
  if d < e then d else e

(* Season [s] of year [j] in front of the days after it. *)
let season (l : terrain) (n : size) (rain : int iarray) (e : {e : day | e <= Iarray.length rain})
    (j : year) (s : {s : int | 0 <= s && s <= 2})
    (next : {a : answer | a.ok = false
      || a.days === runoffs l n rain (if start j (s + 1) < e then start j (s + 1) else e) e}) :
    {a : answer | a.ok = false || a.days === runoffs l n rain (if start j s < e then start j s else e) e} =
  let from = first_of j s in
  let till = cap (first_of j (s + 1)) e in
  ghost_ (order j; july_grows 0 j; july_def 0);
  if not next.ok then no
  else if e <= from then next
  else begin
    let y = layer l j s n in
    if Iarray.length y.dry = n && Iarray.length y.average = n && Iarray.length y.wet = n
       && Iarray.length y.ground = n && check y l j s n
    then begin
      let w = Kernel.total_area y.ground in
      if w > 2_000_000_000_000 then no
      else begin
        let #{ Kernel.total; missing } = Kernel.window rain till in
        { ok = true; days = block l y n rain j s w e from till total missing next.days }
      end
    end else no
  end

let rec years (l : terrain) (n : size) (rain : int iarray) (e : {e : day | e <= Iarray.length rain})
    (j : year)
    (next : {a : answer | a.ok = false
      || a.days === runoffs l n rain (if july (j + 1) < e then july (j + 1) else e) e}) :
    {a : answer | a.ok = false || a.days === runoffs l n rain (if july 0 < e then july 0 else e) e} =
  ghost_ (order j);
  let a = season l n rain e j 0 (season l n rain e j 1 (season l n rain e j 2 next)) in
  if j = 0 then a else years l n rain e (j - 1) a
[@@decreases let j : int = j in j]
