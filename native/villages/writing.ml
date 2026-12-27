(* The code that makes the lines of the output from the results. *)
open Borrow_iarray
open Tables
open Results
open Format

(* {1 The regions one after another} *)

let rec (part_keeps @ total) (l : int iarray) (k : {k : int | 0 <= k && k <= Iarray.length l}) (x : int iarray)
    (j : {j : int | j <= Iarray.length x && Fill.every ((stands l) k) x j (Iarray.length x)}) (p : {p : int | p < k + j}) (v : int) :
    {u : unit | Fill.every ((stands (Vox_iarray.updated l p v)) k) x j (Iarray.length x)} =
  let l' = Vox_iarray.updated l p v in
  Fill.every_def ((stands l) k) x j (Iarray.length x); Fill.every_def ((stands l') k) x j (Iarray.length x);
  if 0 <= j && j < Iarray.length x then begin
    Vox_iarray.at_get x j; let y = Iarray.Refined.get x j in
    stands_def l k j y; stands_def l' k j y; Vox_iarray.updated_length l p v; Vox_iarray.updated_read l p v (k + j); Keyed.reads l (k + j); Keyed.reads l' (k + j);
    part_keeps l k x (j + 1) p v
  end else ()
[@@decreases let j : int = j in let n : int = Iarray.length x in if 0 <= j && j < n then n - j else 0]

(* A place of the line before [k] has no part in the regions from [k] on. *)
let rec (keeps @ total) (a : region iarray) (shares : bool) (l : int iarray) (i : int) (k : {k : int | 0 <= k && k <= Iarray.length l && one_by_one a shares l i k}) (p : {p : int | p < k}) (v : int) :
    {u : unit | one_by_one a shares (Vox_iarray.updated l p v) i k} =
  let l' = Vox_iarray.updated l p v in
  one_by_one_def a shares l i k; one_by_one_def a shares l' i k; Vox_iarray.updated_length l p v;
  if 0 <= i && i < Iarray.length a then begin
    Vox_iarray.at_get a i; let x = part shares (Iarray.Refined.get a i) in
    part_keeps l k x 0 p v; keeps a shares l (i + 1) (k + Iarray.length x) p v
  end else ()
[@@decreases let i : int = i in let n : int = Iarray.length a in if 0 <= i && i < n then n - i else 0]

(* Writes the numbers of one part from the last to the first. *)
let rec (write_part @ total) (a : region iarray) (shares : bool) (n : int) (i : {i : int | 0 <= i && i < Iarray.length a})
    (k : {k : int | 0 <= k}) (x : {x : int iarray | (match Vox_iarray.at a i with Some y -> x === part shares y | None -> false) && Iarray.length x <= n - k})
    (j : {j : int | 0 <= j && j <= Iarray.length x})
    (l : {l : int Owned_array.t | (let c = Owned_array.contents l in Iarray.length c = n && one_by_one a shares c (i + 1) (k + Iarray.length x)
      && Fill.every ((stands c) k) x j (Iarray.length x))} @ unique) :
    {r : int Owned_array.t | (let c = Owned_array.contents r in Iarray.length c = n && one_by_one a shares c i k)} @ unique =
  if j = 0 then begin ghost_ (one_by_one_def a shares (Owned_array.contents (borrow_ l)) i k); l end
  else begin
    let q = j - 1 in let v = Iarray.Refined.get x q in
    let before = ghost_ (Owned_array.contents (borrow_ l)) in
    ghost_ (let after = Vox_iarray.updated before (k + q) v in
      keeps a shares before (i + 1) (k + Iarray.length x) (k + q) v; part_keeps before k x j (k + q) v;
      Vox_iarray.updated_length before (k + q) v; Vox_iarray.updated_read before (k + q) v (k + q); Keyed.reads after (k + q);
      Vox_iarray.at_get x q; stands_def after k q v; Fill.every_def ((stands after) k) x q (Iarray.length x));
    write_part a shares n i k x q (Owned_array.set l (k + q) v)
  end
[@@decreases let j : int = j in j]

let (part_of @ total) (shares : bool) (x : region) : {p : int iarray | p === part shares x} = ghost_ (part_def shares x); if shares then x.shares else x.cells

(* How many numbers the regions from place [i] on have. *)
let[@def] rec total (a : region iarray) (shares : bool) (i : int) =
  if 0 <= i && i < Iarray.length a then
    (match Vox_iarray.at a i with Some x -> Iarray.length (part shares x) | None -> 0) + total a shares (i + 1)
  else 0
[@@decreases let i : int = i in let n : int = Iarray.length a in if 0 <= i && i < n then n - i else 0]

let rec (total_of @ total) (a : {a : region iarray | Iarray.length a <= 10_000}) (shares : bool)
    (few : ((i : {i : int | 0 <= i && i < Iarray.length a}) -> {u : unit | match Vox_iarray.at a i with Some x -> Iarray.length (part shares x) <= 800 | None -> false}) @ total)
    (i : {i : int | 0 <= i && i <= Iarray.length a}) : {s : int | s = total a shares i && 0 <= s && s <= 800 * (Iarray.length a - i)} =
  ghost_ (total_def a shares i);
  if i = Iarray.length a then 0
  else begin
    ghost_ (few i; Vox_iarray.at_get a i);
    Iarray.length (part_of shares (Iarray.Refined.get a i)) + total_of a shares (fun i -> few i) (i + 1)
  end
[@@decreases let i : int = i in let n : int = Iarray.length a in n - i]

let rec (total_least @ total) (a : region iarray) (shares : bool) (i : {i : int | 0 <= i && i <= Iarray.length a})
    (few : ((i : {i : int | 0 <= i && i < Iarray.length a}) -> {u : unit | match Vox_iarray.at a i with Some x -> Iarray.length (part shares x) <= 800 | None -> false}) @ total) :
    {u : unit | Iarray.length a > 10_000 || (0 <= total a shares i && total a shares i <= 800 * (Iarray.length a - i))} =
  total_def a shares i;
  if i < Iarray.length a && Iarray.length a <= 10_000 then begin few i; total_least a shares (i + 1) (fun i -> few i) end else ()
[@@decreases let i : int = i in let n : int = Iarray.length a in n - i]

let rec (write_regions @ total) (a : {a : region iarray | Iarray.length a <= 10_000}) (shares : bool)
    (few : ((i : {i : int | 0 <= i && i < Iarray.length a}) -> {u : unit | match Vox_iarray.at a i with Some x -> Iarray.length (part shares x) <= 800 | None -> false}) @ total)
    (i : {i : int | 0 <= i && i <= Iarray.length a}) (k : {k : int | 0 <= k && k <= 800 * i})
    (l : {l : int Owned_array.t | Iarray.length (Owned_array.contents l) = k + total a shares i} @ unique) :
    {r : int Owned_array.t | Iarray.length (Owned_array.contents r) = k + total a shares i && one_by_one a shares (Owned_array.contents r) i k} @ unique =
  ghost_ (total_def a shares i);
  if i = Iarray.length a then begin ghost_ (one_by_one_def a shares (Owned_array.contents (borrow_ l)) i k); l end
  else begin
    ghost_ (few i; Vox_iarray.at_get a i; total_least a shares i (fun i -> few i); total_least a shares (i + 1) (fun i -> few i));
    let x = part_of shares (Iarray.Refined.get a i) in let m = Iarray.length x in
    let l = write_regions a shares (fun i -> few i) (i + 1) (k + m) l in
    ghost_ (Fill.every_def ((stands (Owned_array.contents (borrow_ l))) k) x m m);
    write_part a shares (k + m + total a shares (i + 1)) i k x m l
  end
[@@decreases let i : int = i in let n : int = Iarray.length a in n - i]

(* {1 The lines} *)

let (flat @ total) (room : int iarray) (a : {a : region iarray | Iarray.length a <= 10_000 && 800 * Iarray.length a + 800 <= Iarray.length room}) (shares : bool)
    (few : ((i : {i : int | 0 <= i && i < Iarray.length a}) -> {u : unit | match Vox_iarray.at a i with Some x -> Iarray.length (part shares x) <= 800 | None -> false}) @ total) :
    {l : int iarray | one_by_one a shares l 0 0} =
  let n = total_of a shares (fun i -> few i) 0 in
  Owned_array.into_iarray (write_regions a shares (fun i -> few i) 0 0 (Owned_array.of_iarray (Keyed.space room n)))

(* The regions of a side have 8 numbers for each year, and 8 shares. *)
let (parts_few @ total) (t : {t : tables | args_right t.a}) (s : Figures.side) (a : {a : region iarray | Fill.every ((is_region t) s) a 0 (Iarray.length a)})
    (shares : bool) (i : {i : int | 0 <= i && i < Iarray.length a}) : {u : unit | match Vox_iarray.at a i with Some x -> Iarray.length (part shares x) <= 800 | None -> false} =
  let x = Iarray.Refined.get a i in
  Vox_iarray.at_get a i; Fill.every_at ((is_region t) s) a i 0 (Iarray.length a); is_region_def t s i x; part_def shares x; years_def t; args_right_def t.a;
  within_def 1900 2200 t.a.first_year; within_def 1900 2200 t.a.last_year

let (copy @ total) (room : int iarray) (a : {a : int iarray | Iarray.length a <= Iarray.length room}) :
    {l : int iarray | Iarray.length l = Iarray.length a && Fill.every (same_cell a) l 0 (Iarray.length l)} =
  Fill.tabulate (same_cell a) (Iarray.length a) (fun i -> let v = Values.get a i in ghost_ (same_cell_def a i v); v) (Keyed.space room (Iarray.length a))

let (totals @ total) (room : int iarray) (a : {a : region iarray | Iarray.length a <= Iarray.length room}) :
    {l : int iarray | Iarray.length l = Iarray.length a && Fill.every (total_cell a) l 0 (Iarray.length l)} =
  Fill.tabulate (total_cell a) (Iarray.length a) (fun i ->
    let v = (Iarray.Refined.get a i).total in ghost_ (Vox_iarray.at_get a i; total_cell_def a i v); v) (Keyed.space room (Iarray.length a))

let (five @ total) (n : numbers) (room : {r : int iarray | 5 <= Iarray.length r}) : {l : int iarray | Iarray.length l = 5 && Fill.every (numbers_cell n) l 0 5} =
  Fill.tabulate (numbers_cell n) 5 (fun i ->
    let v = match i with 0 -> n.undated | 1 -> n.other_years | 2 -> n.left_out | 3 -> n.outside | _ -> n.counted in
    ghost_ (numbers_cell_def n i v); v) (Keyed.space room 5)

let (line_of @ total) (t : {t : tables | status t = 0}) (r : {r : results | is_results t r}) (room : {p : int iarray | Columns.has_room t p})
    (line : {l : int | 1 <= l && l <= 35}) : {l : int iarray | is_result_line r line l} =
  ghost_ (status_def t; is_results_def t r; watersheds_right_def t; villages_right_def t; within_def 1 10_000 (Iarray.length t.watersheds));
  let regions (s : Figures.side) (shares : bool)
      (a : {a : region iarray | Iarray.length a <= 10_000 && 800 * Iarray.length a + 800 <= Iarray.length room && Fill.every ((is_region t) s) a 0 (Iarray.length a)}) :
      {l : int iarray | one_by_one a shares l 0 0} = flat room a shares (fun i -> parts_few t s a shares i) in
  let l =
    if line <= 11 then begin
      let a = r.watersheds in
      Fill.tabulate ((watershed_cell a) line) (Iarray.length a) (fun i ->
        let w = Iarray.Refined.get a i in
        let v = match line with
          | 1 -> w.main | 2 -> w.opened | 3 -> w.doubled | 4 -> w.folk.people | 5 -> w.folk.literate | 6 -> w.folk.sc | 7 -> w.folk.st
          | 8 -> w.folk.literate_share | 9 -> w.folk.sc_share | 10 -> w.folk.st_share | _ -> w.gaps in
        ghost_ (Vox_iarray.at_get a i; watershed_cell_def a line i v; of_watershed_def line w); v) (Keyed.space room (Iarray.length a))
    end
    else if line = 12 then regions Figures.Watersheds false r.watershed_works
    else if line = 13 then totals room r.watershed_works
    else if line = 14 then regions Figures.Watersheds true r.watershed_works
    else if line = 15 then copy room r.low
    else if line = 16 then copy room r.overlap_shares
    else if line <= 26 then begin
      let a = r.villages in
      Fill.tabulate ((village_cell a) line) (Iarray.length a) (fun i ->
        let x = Iarray.Refined.get a i in
        let v = match line with
          | 17 -> x.home | 18 -> x.living.people | 19 -> x.living.literate | 20 -> x.living.sc | 21 -> x.living.st
          | 22 -> x.living.literate_share | 23 -> x.living.sc_share | 24 -> x.living.st_share | 25 -> x.both_share | _ -> x.rest in
        ghost_ (Vox_iarray.at_get a i; village_cell_def a line i v; of_village_def line x); v) (Keyed.space room (Iarray.length a))
    end
    else if line = 27 then regions Figures.Villages false r.village_works
    else if line = 28 then totals room r.village_works
    else if line = 29 then regions Figures.Villages true r.village_works
    else if line = 30 then five r.watershed_numbers room
    else if line = 31 then five r.village_numbers room
    else if line <= 34 then begin
      let a = r.bodies in
      Fill.tabulate ((body_cell a) line) (Iarray.length a) (fun i ->
        let x = Iarray.Refined.get a i in
        let v = match line with 32 -> x.in_watersheds | 33 -> x.in_villages | _ -> x.point in
        ghost_ (Vox_iarray.at_get a i; body_cell_def a line i v; of_body_def line x); v) (Keyed.space room (Iarray.length a))
    end
    else copy room r.points in
  ghost_ (is_result_line_def r line l);
  l

let (single @ total) (n : int) : {l : int iarray | Iarray.length l = 1 && Values.item l 0 = n} =
  let l = [: n :] in ghost_ (Values.item_def l 0); l

(* The output of an outcome. *)
let (write @ total) (t : tables) (o : {o : outcome | is_outcome t o}) (room : {p : int iarray | Columns.has_room t p})
    (like : {a : int iarray iarray | Iarray.length a = 36}) : {l : int iarray iarray | is_output o l} =
  ghost_ (is_outcome_def t o);
  let lines = match o with
    | Refused s -> Fill.tabulate (is_line o) 1 (fun i -> let l = single s in ghost_ (is_line_def o i l); l) (Vox_iarray.sub like 0 1)
    | Accepted r -> Fill.tabulate (is_line o) 36 (fun i ->
        let l = if i = 0 then single 0 else line_of t r room i in ghost_ (is_line_def o i l); l) like in
  ghost_ (is_output_def o lines);
  lines
