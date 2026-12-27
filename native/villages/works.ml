(* The code for part C, once for watersheds and once for villages. *)
open Values
open Tables
open Figures
open Results

let[@def] fine (t : tables) = args_right t.a && villages_right t && watersheds_right t && works_right t

let[@def] regions (t : tables) (s : side) =
  match s with Watersheds -> Iarray.length t.watersheds | Villages -> Iarray.length t.villages

(* {1 Laws about links} *)

let (lowest_at @ total) (t : {t : tables | fine t}) (i : int) : {u : unit | 0 <= lowest t i && lowest t i <= Iarray.length t.villages} =
  fine_def t; works_right_def t; lowest_def t i; let l = t.work_villages in
  Keyed.best_range false (pair_one l) (pair_two l) (pair_two l) (i + 1) (Iarray.length l);
  let b = Keyed.best false (pair_one l) (pair_two l) (pair_two l) (i + 1) (Iarray.length l) in
  if b < 0 then () else Bounds.pair_at l (Iarray.length t.works) (Iarray.length t.villages) b

let (link_at @ total) (t : {t : tables | fine t}) (s : side) (l : {l : int | 0 <= l && l < links t s}) :
    {u : unit | 0 <= ((link_work t) s) l && ((link_work t) s) l < Iarray.length t.works
      && 0 <= ((link_region t) s) l && ((link_region t) s) l <= regions t s && links t s <= 1_000_000} =
  fine_def t; works_right_def t; links_def t s; link_work_def t s l; link_region_def t s l; regions_def t s;
  match s with
  | Watersheds -> Bounds.work_at t l
  | Villages -> Bounds.pair_at t.work_villages (Iarray.length t.works) (Iarray.length t.villages) l

let (links_few @ total) (t : {t : tables | fine t}) (s : side) : {u : unit | 0 <= links t s && links t s <= 1_000_000} =
  fine_def t; works_right_def t; links_def t s; pairs_right_def t.work_villages (Iarray.length t.works) (Iarray.length t.villages)

(* {1 Fate} *)

let[@def] is_lowest : tables @ immutable total -> (int -> int -> bool) @ total stateless = fun t i v -> v = lowest t i
let[@def] is_fate : tables @ immutable total -> (side -> (int -> int -> bool) @ total stateless) @ total stateless = fun t s i v -> v = ((fate t) s) i

let (lowest_of @ total) (t : tables) (room : {p : int iarray | Columns.has_room t p}) : {r : int iarray | Iarray.length r = Iarray.length t.works && Fill.every (is_lowest t) r 0 (Iarray.length t.works)} =
  let n = Iarray.length t.work_villages in let m = Iarray.length t.works in
  let ones = Columns.column room t Columns.Work_villages_one n in
  let twos = Columns.column room t Columns.Work_villages_two n in
  let b = Keyed.bests false ones twos twos (Keyed.space room (m + 1)) in
  Fill.tabulate (is_lowest t) m (fun k ->
    let l = Keyed.known (((((Keyed.is_best false) ones) twos) twos) n) b (m + 1) (k + 1) in
    ghost_ (Keyed.is_best_def false ones twos twos n (k + 1) l; lowest_def t k;
      Keyed.same_best false (item ones) (item twos) (item twos) (pair_one t.work_villages) (pair_two t.work_villages) (pair_two t.work_villages) (k + 1) n
        (fun i -> Columns.at t Columns.Work_villages_one ones i; Columns.at t Columns.Work_villages_two twos i));
    let v = if l < 0 then 0 else pair_two t.work_villages l in
    ghost_ (is_lowest_def t k v); v) (Keyed.space room m)

let (fate_of @ total) (t : tables) (s : side)
    (lows : {r : int iarray | Iarray.length r = Iarray.length t.works && Fill.every (is_lowest t) r 0 (Iarray.length t.works)}) :
    {r : int iarray | Iarray.length r = Iarray.length t.works && Fill.every ((is_fate t) s) r 0 (Iarray.length t.works)} =
  let n = Iarray.length t.works in
  Fill.tabulate ((is_fate t) s) n (fun i ->
    let y = work_year t i in
    let v =
      if y = -1 then 0
      else if y < t.a.first_year || t.a.last_year < y then 1
      else if work_category t i = 0 && t.a.unknown = 2 then 2
      else
        let low = Keyed.known (is_lowest t) lows n i in
        ghost_ (is_lowest_def t i low);
        if (match s with Watersheds -> work_watershed t i <> 0 | Villages -> low <> 0) then 4 else 3 in
    ghost_ (fate_def t s i; placed_def t s i; is_fate_def t s i v); v) lows

let[@def] is_with : tables @ immutable total -> (side -> (int -> int -> bool) @ total stateless) @ total stateless = fun t s f v ->
  v = By_key.count ((fate t) s) f (Iarray.length t.works)

let (numbers_of @ total) (t : tables) (room : {p : int iarray | Columns.has_room t p}) (s : side)
    (fates : {r : int iarray | Iarray.length r = Iarray.length t.works && Fill.every ((is_fate t) s) r 0 (Iarray.length t.works)}) :
    {r : numbers | is_numbers t s r} =
  let n = Iarray.length t.works in
  ghost_ (works_with_def t s 0; works_with_def t s 1; works_with_def t s 2; works_with_def t s 3; works_with_def t s 4);
  let r =
    if t.a.have = 0 then { undated = -1; other_years = -1; left_out = -1; outside = -1; counted = -1 }
    else begin
      let ones = Columns.column room t Columns.One n in
      let c = By_key.sums_as ((is_with t) s) fates ones (Keyed.space room 5) (fun k v ->
        is_with_def t s k v; By_key.count_def ((fate t) s) k n;
        By_key.same_sum (item fates) (item ones) ((fate t) s) By_key.one k n (fun i ->
          let x = Keyed.known ((is_fate t) s) fates n i in is_fate_def t s i x; Columns.at t Columns.One ones i)) in
      let c0 = Keyed.known ((is_with t) s) c 5 0 in let c1 = Keyed.known ((is_with t) s) c 5 1 in let c2 = Keyed.known ((is_with t) s) c 5 2 in
      let c3 = Keyed.known ((is_with t) s) c 5 3 in let c4 = Keyed.known ((is_with t) s) c 5 4 in
      ghost_ (is_with_def t s 0 c0; is_with_def t s 1 c1; is_with_def t s 2 c2; is_with_def t s 3 c3; is_with_def t s 4 c4);
      { undated = c0; other_years = c1; left_out = c2; outside = c3; counted = c4 }
    end in
  ghost_ (is_numbers_def t s r); r

(* {1 The table of works}  A flat array with 800 places for a region, 8 for each of 100 years. *)

(* The place of a link, or -1 when it does not count. *)
let[@def] slot (t : tables) (s : side) (l : int) =
  let i : int = ((link_work t) s) l in
  if ((fate t) s) i = 4 && ((link_region t) s) l <> 0 then 800 * ((link_region t) s) l + 8 * (work_year t i - t.a.first_year) + category t i else -1

let[@def] is_slot : tables @ immutable total -> (side -> (int -> int -> bool) @ total stateless) @ total stateless = fun t s l v -> v = slot t s l

let (slots_of @ total) (t : {t : tables | fine t}) (room : {p : int iarray | Columns.has_room t p}) (s : side)
    (lows : {r : int iarray | Iarray.length r = Iarray.length t.works && Fill.every (is_lowest t) r 0 (Iarray.length t.works)})
    (fates : {r : int iarray | Iarray.length r = Iarray.length t.works && Fill.every ((is_fate t) s) r 0 (Iarray.length t.works)}) :
    {r : int iarray | Iarray.length r = links t s && Fill.every ((is_slot t) s) r 0 (links t s)} =
  let n = Iarray.length t.works in
  let m = match s with Watersheds -> Iarray.length t.works | Villages -> Iarray.length t.work_villages in
  ghost_ (links_def t s);
  Fill.tabulate ((is_slot t) s) m (fun l ->
    ghost_ (link_at t s l; link_work_def t s l; link_region_def t s l; slot_def t s l);
    let i = match s with Watersheds -> l | Villages -> pair_one t.work_villages l - 1 in
    let f = Keyed.known ((is_fate t) s) fates n i in
    let low = Keyed.known (is_lowest t) lows n i in
    ghost_ (is_fate_def t s i f; is_lowest_def t i low; category_def t i);
    let region = match s with
      | Watersheds -> work_watershed t l
      | Villages -> let two = pair_two t.work_villages l in if t.a.shared = 1 || two = low then two else 0 in
    let v =
      if f = 4 && region <> 0 then
        let c = work_category t i in
        800 * region + 8 * (work_year t i - t.a.first_year) + (if c = 0 && t.a.unknown = 1 then 7 else c)
      else -1 in
    ghost_ (is_slot_def t s l v); v) (Keyed.space room m)

(* A place of the flat array has one region, one year and one category. *)
let (one_place @ total) (t : {t : tables | fine t}) (s : side) (l : {l : int | 0 <= l && l < links t s})
    (region : {r : int | 1 <= r && r <= 10_000}) (j : {j : int | 0 <= j && j < 800}) :
    {u : unit | here t s region (t.a.first_year + eighth j) (mod8 j) l = (if slot t s l = 800 * region + j then 1 else 0)} =
  let i = ((link_work t) s) l in
  link_at t s l; fine_def t; args_right_def t.a; within_def 1900 2200 t.a.first_year; within_def 1900 2200 t.a.last_year;
  regions_def t s; villages_right_def t; watersheds_right_def t; within_def 1 10_000 (Iarray.length t.watersheds);
  here_def t s region (t.a.first_year + eighth j) (mod8 j) l; slot_def t s l; fate_def t s i;
  Bounds.work_at t i; category_def t i; eighth_def j; mod8_def j

let rec (counted_here @ total) (t : {t : tables | fine t}) (s : side) (slots : int iarray) (ones : int iarray)
    (region : {r : int | 1 <= r && r <= 10_000}) (j : {j : int | 0 <= j && j < 800}) (n : {n : int | 0 <= n && n <= links t s})
    (fact : ((l : {l : int | 0 <= l && l < n}) -> {u : unit | item slots l = slot t s l && item ones l = 1}) @ total) :
    {u : unit | By_key.sum (item slots) (item ones) (800 * region + j) n = works_in t s region (t.a.first_year + eighth j) (mod8 j) n} =
  By_key.sum_def (item slots) (item ones) (800 * region + j) n; works_in_def t s region (t.a.first_year + eighth j) (mod8 j) n;
  if n = 0 then () else begin
    fact (n - 1); one_place t s (n - 1) region j; counted_here t s slots ones region j (n - 1) (fun l -> fact l)
  end
[@@decreases let n : int = n in n]

let rec (works_in_range @ total) (t : tables) (s : side) (region : int) (year : int) (c : int) (n : {n : int | 0 <= n && n <= 1_000_000}) :
    {u : unit | 0 <= works_in t s region year c n && works_in t s region year c n <= n} =
  works_in_def t s region year c n;
  if n = 0 then () else begin here_def t s region year c (n - 1); works_in_range t s region year c (n - 1) end
[@@decreases let n : int = n in n]

(* {1 Totals of a region} *)

let rec (added_up_range @ total) (cells : int iarray) (n : {n : int | 0 <= n && n <= 800})
    (fact : ((j : {j : int | 0 <= j && j < n}) -> {u : unit | 0 <= item cells j && item cells j <= 1_000_000}) @ total) :
    {u : unit | 0 <= added_up cells n && added_up cells n <= 1_000_000 * n} =
  added_up_def cells n; if n = 0 then () else begin fact (n - 1); added_up_range cells (n - 1) (fun j -> fact j) end
[@@decreases let n : int = n in n]

let rec (over_years_range @ total) (cells : int iarray) (c : {c : int | 0 <= c && c < 8}) (n : {n : int | 0 <= n && n <= 100})
    (fact : ((j : {j : int | 0 <= j && j < 8 * n}) -> {u : unit | 0 <= item cells j && item cells j <= 1_000_000}) @ total) :
    {u : unit | 0 <= over_years cells c n && over_years cells c n <= 1_000_000 * n} =
  over_years_def cells c n; if n = 0 then () else begin fact (8 * (n - 1) + c); over_years_range cells c (n - 1) (fun j -> fact j) end
[@@decreases let n : int = n in n]

let rec (add_all @ total) (cells : int iarray) (n : {n : int | 0 <= n && n <= Iarray.length cells}) (i : {i : int | 0 <= i && i <= n})
    (s : {s : int | s = added_up cells i}) : {s : int | s = added_up cells n} =
  if i = n then s else begin ghost_ (added_up_def cells (i + 1)); add_all cells n (i + 1) (s + get cells i) end
[@@decreases let n : int = n in let i : int = i in n - i]

let rec (add_years @ total) (cells : int iarray) (c : {c : int | 0 <= c && c < 8}) (n : {n : int | 0 <= n && n <= 100}) (i : {i : int | 0 <= i && i <= n})
    (s : {s : int | s = over_years cells c i}) : {s : int | s = over_years cells c n} =
  if i = n then s else begin ghost_ (over_years_def cells c (i + 1)); add_years cells c n (i + 1) (s + get cells (8 * i + c)) end
[@@decreases let n : int = n in let i : int = i in n - i]

let (regions_of @ total) (t : {t : tables | fine t}) (room : {p : int iarray | Columns.has_room t p}) (s : side) (like : {a : region iarray | regions t s <= Iarray.length a})
    (slots : {r : int iarray | Iarray.length r = links t s && Fill.every ((is_slot t) s) r 0 (links t s)}) :
    {r : region iarray | Iarray.length r = regions t s && Fill.every ((is_region t) s) r 0 (regions t s)} =
  let m = match s with Watersheds -> Iarray.length t.watersheds | Villages -> Iarray.length t.villages in
  let n = Iarray.length slots in
  let width = 8 * (t.a.last_year - t.a.first_year + 1) in
  ghost_ (regions_def t s; links_def t s; fine_def t; args_right_def t.a; within_def 1900 2200 t.a.first_year; within_def 1900 2200 t.a.last_year;
    years_def t; villages_right_def t; watersheds_right_def t; within_def 1 10_000 (Iarray.length t.watersheds); links_few t s);
  let ones = Columns.column room t Columns.One n in
  let flat = By_key.sums slots ones (Keyed.space room (if t.a.have = 0 then 0 else 800 * (m + 1))) in
  let row = Keyed.space room width in
  let eight = Keyed.space room 8 in
  Fill.tabulate ((is_region t) s) m (fun i ->
    let region = i + 1 in
    let cells = Fill.tabulate (((is_cell t) s) region) width (fun j ->
      ghost_ (is_cell_def t s region j (-1); cell_def t s region (t.a.first_year + eighth j) (mod8 j));
      if t.a.have = 0 then -1
      else begin
        let v = Keyed.known (((By_key.is_sum slots) ones) n) flat (800 * (m + 1)) (800 * region + j) in
        ghost_ (By_key.is_sum_def slots ones n (800 * region + j) v; is_cell_def t s region j v;
          counted_here t s slots ones region j n (fun l ->
            let x = Keyed.known ((is_slot t) s) slots n l in is_slot_def t s l x; Columns.at t Columns.One ones l; By_key.one_def l));
        v
      end) row in
    let (cell_small @ total) (j : {j : int | 0 <= j && j < width && t.a.have <> 0}) : {u : unit | 0 <= item cells j && item cells j <= 1_000_000} =
      let v = Keyed.known (((is_cell t) s) region) cells width j in
      is_cell_def t s region j v; cell_def t s region (t.a.first_year + eighth j) (mod8 j);
      works_in_range t s region (t.a.first_year + eighth j) (mod8 j) n in
    ghost_ (added_up_def cells 0; if t.a.have = 0 then () else added_up_range cells width (fun j -> cell_small j));
    let total = if t.a.have = 0 then -1 else add_all cells width 0 0 in
    let years = t.a.last_year - t.a.first_year + 1 in
    let shares = Fill.tabulate (((is_category_share cells) years) total) 8 (fun c ->
      ghost_ (over_years_def cells c 0; is_category_share_def cells years total c (-1));
      if total = -1 then -1
      else begin
        ghost_ (over_years_range cells c years (fun j -> cell_small j));
        let q = Carry.share (add_years cells c years 0 0) total in
        ghost_ (is_category_share_def cells years total c q); q
      end) eight in
    let r = { cells; total; shares } in
    ghost_ (is_region_def t s i r); r)
    (Vox_iarray.sub like 0 m)

let (low_of @ total) (room : int iarray) (least : int) (works : {w : region iarray | Iarray.length w <= Iarray.length room}) :
    {r : int iarray | Iarray.length r = Iarray.length works && Fill.every ((is_low least) works) r 0 (Iarray.length works)} =
  Fill.tabulate ((is_low least) works) (Iarray.length works) (fun i ->
    let r = Iarray.Refined.get works i in
    let v = if r.total = -1 then -1 else if r.total < least then 1 else 0 in
    ghost_ (Vox_iarray.at_get works i; is_low_def least works i v); v) (Keyed.space room (Iarray.length works))
