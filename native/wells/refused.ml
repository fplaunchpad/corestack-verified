(* What is refused, said for each number of the input. An input is accepted when every number is fine,
   and for one that is not accepted there is a place where a number is not. *)
open Values
open Exact
open Borrow_iarray
open Rule

type size = {n : int | 0 <= n}

(* {1 One number}  [k], [c] and [l] are any places. A place outside a list is fine. *)

let[@def] ranged (low : int) (high : int) (v : int option) = match v with None -> true | Some v -> not (v < low || high < v)
let[@def] ranged_or_missing (low : int) (high : int) (v : int option) = match v with None -> true | Some v -> v = -1_000_000_000_000 || not (v < low || high < v)
let[@def] apart (a : column) (c : int) (l : int) = not (0 <= c && c < l && l < Iarray.length a) || item a c <> item a l

let[@def] fine_head (i : input) =
  let y = Int.Refined.div i.days 365 in
  i.day = 1 && i.month = 7 && 1900 <= i.year && i.year <= 2100 && 1 <= y && y <= 40 && i.days = Calendar.july (i.year + y) - Calendar.july i.year
  && 0 < i.cells && i.cells <= 1_000_000 && 0 < i.sheds && i.sheds <= 100_000
  && 0 < i.need && i.need < 25 && -24 < i.start && i.start < 24 && (i.strict = 0 || i.strict = 1) && (i.gaps = 0 || i.gaps = 1) && (i.low = 0 || i.low = 1)
  && (i.gap = 0 || i.gap = 1) && (i.weight = 0 || i.weight = 1) && (i.each = 0 || i.each = 1) && 0 <= i.part && i.part <= 10_000 && 0 < i.n && i.n < 21

let[@def] fine_lengths (i : input) =
  Iarray.length i.hours <= 100_000_000_000 && Iarray.length i.id <= 100_000_000_000
  && Iarray.length i.hours = Iarray.length i.rates && Iarray.length i.id = Iarray.length i.cell && i.sheds = Iarray.length i.covered && i.sheds = Iarray.length i.yield && i.sheds = Iarray.length i.known
  && Iarray.length i.first = Iarray.length i.last

(* A row has its number of values, each in its range or missing. *)
let[@def] fine_row (width : int) (low : int) (high : int) (r : column option) (c : int) =
  match r with None -> true | Some r -> Iarray.length r = width && ranged_or_missing low high (Vox_iarray.at r c)

let[@def] fine_map (i : input) (k : int) (c : int) (l : int) =
  apart i.hours c l && fine_row i.cells 0 400_000 (Vox_iarray.at i.rates k) c
  && ranged 0 i.sheds (Vox_iarray.at i.id k) && ranged 0 i.cells (Vox_iarray.at i.cell k)
  && ranged 0 1 (Vox_iarray.at i.covered k) && ranged_or_missing 0 1_000_000_000 (Vox_iarray.at i.yield k) && ranged_or_missing 0 10_000 (Vox_iarray.at i.known k)
  && (match Vox_iarray.at i.first k with None -> true | Some from -> 0 <= from && from < item i.last k && not (i.days < item i.last k))

(* [Once.among] says that a number is in a list: see [Once.among_at] and [Once.where]. *)
let[@def] fine_lists (size : int) (centre : column) (touched : column) (share : column) (c : int) (l : int) =
  Iarray.length centre <= 1_000_000 && Iarray.length touched <= 1_000_000 && Iarray.length touched = Iarray.length share
  && ranged 0 (size - 1) (Vox_iarray.at centre c) && ranged 0 (size - 1) (Vox_iarray.at touched c) && ranged 1 1_000_000 (Vox_iarray.at share c)
  && Bigint.( <= ) (Front.added (item share) 0 (Iarray.length share)) 1_000_000Z
  && apart centre c l && apart touched c l && (not (0 <= c && c < Iarray.length centre) || Once.among touched (item centre c) (Iarray.length touched))

let[@def] fine_grids (sheds : int) (g : grids) (k : int) (c : int) (l : int) =
  0 < g.size && g.size <= 1_000_000 && Iarray.length g.at = Iarray.length g.values && Iarray.length g.centre = sheds && Iarray.length g.touched = sheds && Iarray.length g.share = sheds
  && apart g.at c l && fine_row g.size (-200_000_000) 200_000_000 (Vox_iarray.at g.values k) c
  && (match Vox_iarray.at g.centre k, Vox_iarray.at g.touched k, Vox_iarray.at g.share k with Some a, Some b, Some s -> fine_lists g.size a b s c l | _ -> true)

let[@def] fine (i : input) (k : int) (c : int) (l : int) = fine_head i && fine_lengths i && fine_map i k c l && fine_grids i.sheds i.daily k c l && fine_grids i.sheds i.monthly k c l

(* {1 Lists} *)

type place = { k : int; c : int; l : int }

let (within_says @ total) (low : int) (high : int) (a : column) (k : int) : {j : int | (not (Accept.all_within low high a) || ranged low high (Vox_iarray.at a k)) && (Accept.all_within low high a || not (ranged low high (Vox_iarray.at a j)))} =
  Accept.all_within_def low high a; ranged_def low high (Vox_iarray.at a k); Vox_iarray.at_outside a k;
  if Accept.all_within low high a then begin
    (if 0 <= k && k < Iarray.length a then begin Vox_iarray.at_get a k; Fill.every_at ((Accept.within low) high) a k 0 (Iarray.length a); Accept.within_def low high k (Iarray.Refined.get a k) end else ()); 0 end
  else begin
    let j = Fill.place ((Accept.within low) high) a 0 in Vox_iarray.at_get a j; Accept.within_def low high j (Iarray.Refined.get a j); ranged_def low high (Vox_iarray.at a j); j end

let (between_says @ total) (low : int) (high : int) (a : column) (k : int) :
    {j : int | (not (Accept.all_between low high a) || ranged_or_missing low high (Vox_iarray.at a k)) && (Accept.all_between low high a || not (ranged_or_missing low high (Vox_iarray.at a j)))} =
  Accept.all_between_def low high a; ranged_or_missing_def low high (Vox_iarray.at a k); Vox_iarray.at_outside a k;
  if Accept.all_between low high a then begin
    (if 0 <= k && k < Iarray.length a then begin Vox_iarray.at_get a k; Fill.every_at ((Accept.between low) high) a k 0 (Iarray.length a); Accept.between_def low high k (Iarray.Refined.get a k) end else ()); 0 end
  else begin
    let j = Fill.place ((Accept.between low) high) a 0 in Vox_iarray.at_get a j; Accept.between_def low high j (Iarray.Refined.get a j); ranged_or_missing_def low high (Vox_iarray.at a j); j end

let (once_says @ total) (a : column) (c : int) (l : int) : {p : Once.pair | (not (Once.once a (Iarray.length a)) || apart a c l) && (Once.once a (Iarray.length a) || not (apart a p.early p.late))} =
  apart_def a c l;
  if Once.once a (Iarray.length a) then begin (if 0 <= c && c < l && l < Iarray.length a then Once.differ a c l (Iarray.length a) else ()); { Once.early = 0; late = 0 } end
  else begin let p = Once.twice a (Iarray.length a) in apart_def a p.early p.late; p end

let (table_says @ total) (t : Accept.table) (a : rows) (k : int) (c : int) :
    {p : place | (not (Accept.table_ok t a) || fine_row t.width t.low t.high (Vox_iarray.at a k) c) && (Accept.table_ok t a || not (fine_row t.width t.low t.high (Vox_iarray.at a p.k) p.c))} =
  Accept.table_ok_def t a; fine_row_def t.width t.low t.high (Vox_iarray.at a k) c; Vox_iarray.at_outside a k;
  if Accept.table_ok t a then begin
    (if 0 <= k && k < Iarray.length a then begin
      Vox_iarray.at_get a k; Fill.every_at (Accept.row_ok t) a k 0 (Iarray.length a); let r = Iarray.Refined.get a k in Accept.row_ok_def t k r; let _j = between_says t.low t.high r c in () end else ());
    { k = 0; c = 0; l = 0 } end
  else begin
    let k = Fill.place (Accept.row_ok t) a 0 in Vox_iarray.at_get a k; let r = Iarray.Refined.get a k in
    Accept.row_ok_def t k r; let c = between_says t.low t.high r 0 in fine_row_def t.width t.low t.high (Vox_iarray.at a k) c; { k; c; l = 0 } end

let (lists_say @ total) (size : int) (centre : column) (touched : column) (share : column) (c : int) (l : int) :
    {p : place | (not (Accept.lists_ok size centre touched share) || fine_lists size centre touched share c l) && (Accept.lists_ok size centre touched share || not (fine_lists size centre touched share p.c p.l))} =
  Accept.lists_ok_def size centre touched share; Accept.shares_def share (Iarray.length share); Front.sum_from_front (item share) 0 (Iarray.length share); fine_lists_def size centre touched share c l;
  let a = within_says 0 (size - 1) centre c in let b = within_says 0 (size - 1) touched c in let s = within_says 1 1_000_000 share c in
  let p = once_says centre c l in let q = once_says touched c l in
  let nc = Iarray.length centre in
  if Accept.lists_ok size centre touched share then begin
    (if 0 <= c && c < nc then begin let j = Once.within_at centre touched c nc in Once.among_at touched j (Iarray.length touched) end else ()); { k = 0; c = 0; l = 0 } end
  else begin
    let at = if not (Accept.all_within 0 (size - 1) centre) then { k = 0; c = a; l = 0 } else if not (Accept.all_within 0 (size - 1) touched) then { k = 0; c = b; l = 0 }
      else if not (Accept.all_within 1 1_000_000 share) then { k = 0; c = s; l = 0 } else if not (Once.once centre nc) then { k = 0; c = p.early; l = p.late }
      else if not (Once.once touched (Iarray.length touched)) then { k = 0; c = q.early; l = q.late }
      else if not (Once.within centre touched nc) then { k = 0; c = Once.not_within centre touched nc; l = 0 } else { k = 0; c = 0; l = 0 } in
    fine_lists_def size centre touched share at.c at.l; at end

let (grids_say @ total) (sheds : size) (g : grids) (k : int) (c : int) (l : int) :
    {p : place | (not (Accept.grids_ok sheds g) || fine_grids sheds g k c l) && (Accept.grids_ok sheds g || not (fine_grids sheds g p.k p.c p.l))} =
  let t = { Accept.width = g.size; low = -200_000_000; high = 200_000_000 } in
  Accept.grids_ok_def sheds g; fine_grids_def sheds g k c l;
  let v = table_says t g.values k c in let p = once_says g.at c l in
  Vox_iarray.at_outside g.centre k; Vox_iarray.at_outside g.touched k; Vox_iarray.at_outside g.share k;
  if Accept.grids_ok sheds g then begin
    (if 0 <= k && k < sheds then begin
      Vox_iarray.at_get g.centre k; Vox_iarray.at_get g.touched k; Vox_iarray.at_get g.share k; Fill.every_at (Accept.zone_ok g) g.centre k 0 sheds;
      let a = Iarray.Refined.get g.centre k in Accept.zone_ok_def g k a; let _p = lists_say g.size a (Iarray.Refined.get g.touched k) (Iarray.Refined.get g.share k) c l in () end else ());
    { k = 0; c = 0; l = 0 } end
  else if Accept.table_ok t g.values && Once.once g.at (Iarray.length g.at) && Iarray.length g.centre = sheds && Iarray.length g.touched = sheds && Iarray.length g.share = sheds && not (Fill.every (Accept.zone_ok g) g.centre 0 sheds) then begin
    let k = Fill.place (Accept.zone_ok g) g.centre 0 in
    Vox_iarray.at_get g.centre k; Vox_iarray.at_get g.touched k; Vox_iarray.at_get g.share k;
    let a = Iarray.Refined.get g.centre k in Accept.zone_ok_def g k a;
    let p = lists_say g.size a (Iarray.Refined.get g.touched k) (Iarray.Refined.get g.share k) 0 0 in
    fine_grids_def sheds g k p.c p.l; { k; c = p.c; l = p.l } end
  else begin
    let at = if not (Accept.table_ok t g.values) then { k = v.k; c = v.c; l = 0 } else { k = 0; c = p.early; l = p.late } in
    fine_grids_def sheds g at.k at.c at.l; at end

(* {1 The input} *)

let (head_says @ total) (i : input) : {u : unit | fine_head i = (Accept.date_ok i && Accept.days_ok i && Accept.counts_ok i && Accept.arguments_ok i) && fine_lengths i = Accept.lengths_ok i} =
  fine_head_def i; fine_lengths_def i; Accept.date_ok_def i; Accept.days_ok_def i; Accept.counts_ok_def i; Accept.arguments_ok_def i; Accept.lengths_ok_def i; years_def i; pixels_def i; Calendar.years_in_def i.days;
  Accept.switch_def i.strict; Accept.switch_def i.gaps; Accept.switch_def i.low; Accept.switch_def i.gap; Accept.switch_def i.weight; Accept.switch_def i.each;
  let y = years i in if 1 <= y && y <= 40 && 1900 <= i.year && i.year <= 2100 then Calendar.year_says i.year y else ()

let (periods_say @ total) (i : input) (k : int) : {j : int | let ok = Fill.every (Accept.period_ok i) i.first 0 (Iarray.length i.first) in
    let good (k : int) = match Vox_iarray.at i.first k with None -> true | Some from -> 0 <= from && from < item i.last k && not (i.days < item i.last k) in (not ok || good k) && (ok || not (good j))} =
  Vox_iarray.at_outside i.first k;
  if Fill.every (Accept.period_ok i) i.first 0 (Iarray.length i.first) then begin
    (if 0 <= k && k < Iarray.length i.first then begin Vox_iarray.at_get i.first k; Fill.every_at (Accept.period_ok i) i.first k 0 (Iarray.length i.first); Accept.period_ok_def i k (Iarray.Refined.get i.first k) end else ()); 0 end
  else begin let j = Fill.place (Accept.period_ok i) i.first 0 in Vox_iarray.at_get i.first j; Accept.period_ok_def i j (Iarray.Refined.get i.first j); j end

(* Both directions: accepted, then every place is fine; and not accepted, then the place that is given is not. *)
let (accepted_says @ total) (i : input) (k : int) (c : int) (l : int) : {p : place | (not (Accept.accepted i) || fine i k c l) && (Accept.accepted i || not (fine i p.k p.c p.l))} =
  let t = { Accept.width = i.cells; low = 0; high = 400_000 } in
  Accept.accepted_def i; Accept.hours_ok_def i; Accept.counts_ok_def i; head_says i; fine_def i k c l; fine_map_def i k c l;
  let h = once_says i.hours c l in let r = table_says t i.rates k c in let x = within_says 0 i.sheds i.id k in let z = within_says 0 i.cells i.cell k in
  let v = within_says 0 1 i.covered k in let y = between_says 0 1_000_000_000 i.yield k in let n = between_says 0 10_000 i.known k in let p = periods_say i k in
  if Accept.accepted i then begin let _d = grids_say i.sheds i.daily k c l in let _m = grids_say i.sheds i.monthly k c l in { k = 0; c = 0; l = 0 } end
  else begin
    let (bad @ total) (k : int) (c : int) (l : int) (no : {u : unit | not (fine_head i && fine_lengths i && fine_map i k c l && fine_grids i.sheds i.daily k c l && fine_grids i.sheds i.monthly k c l)}) :
        {p : place | not (fine i p.k p.c p.l)} = no; fine_def i k c l; { k; c; l } in
    if not (Accept.lengths_ok i && fine_head i) then bad 0 0 0 ()
    else if not (Once.once i.hours (Iarray.length i.hours)) then begin fine_map_def i 0 h.early h.late; bad 0 h.early h.late () end
    else if not (Accept.table_ok t i.rates) then begin fine_map_def i r.k r.c 0; bad r.k r.c 0 () end
    else if not (Accept.all_within 0 i.sheds i.id) then begin fine_map_def i x 0 0; bad x 0 0 () end
    else if not (Accept.all_within 0 i.cells i.cell) then begin fine_map_def i z 0 0; bad z 0 0 () end
    else if not (Accept.all_within 0 1 i.covered) then begin fine_map_def i v 0 0; bad v 0 0 () end
    else if not (Accept.all_between 0 1_000_000_000 i.yield) then begin fine_map_def i y 0 0; bad y 0 0 () end
    else if not (Accept.all_between 0 10_000 i.known) then begin fine_map_def i n 0 0; bad n 0 0 () end
    else if not (Fill.every (Accept.period_ok i) i.first 0 (Iarray.length i.first)) then begin fine_map_def i p 0 0; bad p 0 0 () end
    else if not (Accept.grids_ok i.sheds i.daily) then begin let g = grids_say i.sheds i.daily 0 0 0 in bad g.k g.c g.l () end
    else begin let g = grids_say i.sheds i.monthly 0 0 0 in bad g.k g.c g.l () end end

(* The runoff of a day: a number of the row is the smallest one of 32 bits, or from 0 to 10,000,000. *)
let (row_says @ total) (i : input) (row : {r : column | Iarray.length r = pixels i}) (x : int) :
    {j : int | let good (x : int) = match Vox_iarray.at row x with None -> true | Some v -> v = -2_147_483_648 || not (v < 0 || 10_000_000 < v) in
      (not (Accept.row_accepted i row) || good x) && (Accept.row_accepted i row || not (good j))} =
  Accept.row_accepted_def i row; Vox_iarray.at_outside row x;
  if Accept.row_accepted i row then begin
    (if 0 <= x && x < Iarray.length row then begin Vox_iarray.at_get row x; Fill.every_at Accept.is_runoff row x 0 (Iarray.length row); Accept.is_runoff_def x (Iarray.Refined.get row x) end else ()); 0 end
  else begin let j = Fill.place Accept.is_runoff row 0 in Vox_iarray.at_get row j; Accept.is_runoff_def j (Iarray.Refined.get row j); j end
