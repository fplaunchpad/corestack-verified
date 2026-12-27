(* The parts of a watershed: pixels with the same class, soil code and gradient put
   together, with an area for each year. The parts are kept in a search tree. The proofs do
   not need its order: a pixel that is put into the tree adds its area once, wherever it
   goes. *)
open Stages
open Land_spec

type part = { land_ : land_; areas : int list }

type tree = Leaf | Node of tree * part * tree [@@inductive]

(* The area of year [j]. A year that is not in the list has none. *)
let[@def] rec area_in (areas : int list) (j : int) =
  match areas with
  | [] -> 0
  | a :: rest -> if j = 0 then a else area_in rest (j - 1)

let[@def] rec add (areas : int list) (j : int) (p : int) : int list =
  match areas with
  | [] -> if j <= 0 then [p] else 0 :: add [] (j - 1) p
  | a :: rest -> if j <= 0 then (a + p) :: rest else a :: add rest (j - 1) p
[@@decreases let j : int = j in if 0 < j then j else 0]

let[@def] before (a : land_) (b : land_) =
  a.kind < b.kind || (a.kind = b.kind && (a.soil < b.soil || (a.soil = b.soil && a.gradient < b.gradient)))

let[@def] same (a : land_) (b : land_) = a.kind = b.kind && a.soil = b.soil && a.gradient = b.gradient

(* Adds land [l] of area [p] in year [j]. No part gets more than 200 km2. More land of the
   same kind makes another part. *)
let[@def] rec insert (t : tree) (l : land_) (j : int) (p : int) : tree =
  match t with
  | Leaf -> Node (Leaf, { land_ = l; areas = add [] j p }, Leaf)
  | Node (a, q, b) ->
    if same l q.land_ && area_in q.areas j + p <= 2_000_000_000_000 then
      Node (a, { land_ = q.land_; areas = add q.areas j p }, b)
    else if before l q.land_ then Node (insert a l j p, q, b)
    else Node (a, q, insert b l j p)

(* {1 Pixels to parts} *)

(* The pixels of row [r] from [c] on. *)
let[@def] rec row_parts (t : tree) (x : pixels) (row : Zone.row) (r : int) (p : int) (j : int) (c : int) : tree =
  if 0 <= c && c < Iarray.length row then
    let t : tree = if counts (Zone.pixel row c) then insert t (land_at x row r c) j p else t in
    row_parts t x row r p j (c + 1)
  else t
[@@decreases let c : int = c in if 0 <= c && c < Iarray.length row then Iarray.length row - c else 0]

(* The rows from [r] on. *)
let[@def] rec rows_parts (t : tree) (x : pixels) (z : Zone.rows) (j : int) (r : int) : tree =
  if 0 <= r && r < Iarray.length z then
    let i : {i : int | 0 <= i && i < Iarray.length z} = r in
    let row : Zone.row = Iarray.Refined.get z i in
    rows_parts (row_parts t x row r (Zone.area_at x.ground r) j 0) x z j (r + 1)
  else t
[@@decreases let r : int = r in if 0 <= r && r < Iarray.length z then Iarray.length z - r else 0]

(* The years from [j] on. *)
let[@def] rec years_parts (t : tree) (x : pixels) (j : int) : tree =
  if 0 <= j && j < Iarray.length x.maps then
    let i : {i : int | 0 <= i && i < Iarray.length x.maps} = j in
    let z : Zone.rows = Iarray.Refined.get x.maps i in
    years_parts (rows_parts t x z j 0) x (j + 1)
  else t
[@@decreases let j : int = j in if 0 <= j && j < Iarray.length x.maps then Iarray.length x.maps - j else 0]

(* {1 The parts add up to the pixels} *)

let[@def] of_part (m : measure) (q : part) (j : int) = Arith.times (weight m q.land_) (area_in q.areas j)

let[@def] rec tree_sum (m : measure) (t : tree) (j : int) =
  match t with
  | Leaf -> 0
  | Node (a, q, b) -> tree_sum m a j + of_part m q j + tree_sum m b j

let[@def] rec bounded (areas : int list) =
  match areas with [] -> true | a :: rest -> 0 <= a && a <= 2_000_000_000_000 && bounded rest

let[@def] rec all_bounded (t : tree) =
  match t with Leaf -> true | Node (a, q, b) -> all_bounded a && bounded q.areas && all_bounded b

type year = {j : int | 0 <= j}

let rec (area_range @ total) (areas : {l : int list | bounded l}) (j : int) :
    {u : unit | 0 <= area_in areas j && area_in areas j <= 2_000_000_000_000} =
  bounded_def areas; area_in_def areas j;
  match areas with [] -> () | _ :: rest -> if j = 0 then () else area_range rest (j - 1)

let rec (add_adds @ total) (areas : int list) (j : year) (p : int) (k : int) :
    {u : unit | area_in (add areas j p) k = area_in areas k + (if j = k then p else 0)} =
  add_def areas j p; area_in_def areas k; area_in_def (add areas j p) k;
  match areas with
  | [] -> if j = 0 then area_in_def [] (k - 1) else begin add_adds [] (j - 1) p (k - 1); area_in_def [] (k - 1) end
  | _ :: rest -> if j = 0 then () else add_adds rest (j - 1) p (k - 1)
[@@decreases let j : int = j in j]

let rec (add_bounded @ total) (areas : {l : int list | bounded l}) (j : year)
    (p : {p : Zone.pixel_area | area_in areas j + p <= 2_000_000_000_000}) :
    {u : unit | bounded (add areas j p)} =
  add_def areas j p; area_in_def areas j; bounded_def areas; bounded_def (add areas j p);
  match areas with
  | [] -> if j = 0 then bounded_def [] else begin area_in_def [] (j - 1); add_bounded [] (j - 1) p end
  | _ :: rest -> if j = 0 then () else add_bounded rest (j - 1) p
[@@decreases let j : int = j in j]

let rec (insert_bounded @ total) (t : {t : tree | all_bounded t}) (l : land_) (j : year) (p : Zone.pixel_area) :
    {u : unit | all_bounded (insert t l j p)} =
  insert_def t l j p; all_bounded_def t; all_bounded_def (insert t l j p);
  match t with
  | Leaf -> bounded_def []; area_in_def [] j; add_bounded [] j p; all_bounded_def Leaf
  | Node (a, q, b) ->
    if same l q.land_ && area_in q.areas j + p <= 2_000_000_000_000 then add_bounded q.areas j p
    else if before l q.land_ then insert_bounded a l j p
    else insert_bounded b l j p

(* A pixel adds its area once, to its own year. *)
let rec (insert_adds @ total) (m : measure) (t : {t : tree | all_bounded t}) (l : land_) (j : year)
    (p : Zone.pixel_area) (k : int) :
    {u : unit | tree_sum m (insert t l j p) k
      = tree_sum m t k + (if j = k then Arith.times (weight m l) p else 0)} =
  insert_def t l j p; all_bounded_def t; tree_sum_def m t k; tree_sum_def m (insert t l j p) k;
  match t with
  | Leaf ->
    let q : part = { land_ = l; areas = add [] j p } in
    of_part_def m q k; add_adds [] j p k; area_in_def [] k; tree_sum_def m Leaf k;
    Arith.times_def (weight m l) 0
  | Node (a, q, b) ->
    if same l q.land_ && area_in q.areas j + p <= 2_000_000_000_000 then begin
      let n : part = { land_ = q.land_; areas = add q.areas j p } in
      same_def l q.land_; of_part_def m q k; of_part_def m n k; add_adds q.areas j p k;
      area_range q.areas k;
      if j = k then Arith.split (weight m l) (area_in q.areas k) p else ()
    end
    else if before l q.land_ then insert_adds m a l j p k
    else insert_adds m b l j p k

let (some @ total) (a : Zone.areas) (r : int) : {p : Zone.pixel_area | p = Zone.area_at a r} =
  Zone.area_at_range a r; Zone.area_at a r

let rec (row_adds @ total) (m : measure) (t : {t : tree | all_bounded t}) (x : pixels) (row : Zone.row) (r : int)
    (p : Zone.pixel_area) (j : year) (c : {c : int | 0 <= c && c <= Iarray.length row}) (k : int) :
    {u : unit | all_bounded (row_parts t x row r p j c)
      && tree_sum m (row_parts t x row r p j c) k + (if j = k then row_sum m x row r p c else 0)
        = tree_sum m t k + (if j = k then row_sum m x row r p (Iarray.length row) else 0)} =
  row_parts_def t x row r p j c;
  if c = Iarray.length row then ()
  else begin
    row_sum_def m x row r p (c + 1);
    if counts (Zone.pixel row c) then begin
      let l = land_at x row r c in
      insert_bounded t l j p; insert_adds m t l j p k;
      row_adds m (insert t l j p) x row r p j (c + 1) k
    end else row_adds m t x row r p j (c + 1) k
  end
[@@decreases let c : int = c in Iarray.length row - c]

let rec (rows_add @ total) (m : measure) (t : {t : tree | all_bounded t}) (x : pixels) (z : Zone.rows) (j : year)
    (r : {r : int | 0 <= r && r <= Iarray.length z}) (k : int) :
    {u : unit | all_bounded (rows_parts t x z j r)
      && tree_sum m (rows_parts t x z j r) k + (if j = k then rows_sum m x z r else 0)
        = tree_sum m t k + (if j = k then rows_sum m x z (Iarray.length z) else 0)} =
  rows_parts_def t x z j r;
  if r = Iarray.length z then ()
  else begin
    let row : Zone.row = Iarray.Refined.get z r in
    let p = some x.ground r in
    rows_sum_def m x z (r + 1); in_row_def m x z r;
    row_sum_def m x row r p 0;
    row_adds m t x row r p j 0 k;
    rows_add m (row_parts t x row r p j 0) x z j (r + 1) k
  end
[@@decreases let r : int = r in Iarray.length z - r]

(* The parts of all years from [j] on have, in each of these years, what the pixels
   have. *)
let rec (years_add @ total) (m : measure) (t : {t : tree | all_bounded t}) (x : pixels)
    (j : {j : int | 0 <= j && j <= Iarray.length x.maps}) (k : int) :
    {u : unit | all_bounded (years_parts t x j)
      && tree_sum m (years_parts t x j) k
        = tree_sum m t k + (if j <= k then sum m x k else 0)} =
  years_parts_def t x j; sum_def m x k;
  if j = Iarray.length x.maps then ()
  else begin
    let z : Zone.rows = Iarray.Refined.get x.maps j in
    rows_sum_def m x z 0;
    rows_add m t x z j 0 k;
    years_add m (rows_parts t x z j 0) x (j + 1) k
  end
[@@decreases let j : int = j in Iarray.length x.maps - j]

(* {1 The parts in a row} *)

(* The parts of the tree in front of those in [rest]. *)
let[@def] rec listed (t : tree) (rest : part list) : part list =
  match t with
  | Leaf -> rest
  | Node (a, q, b) -> listed a (q :: listed b rest)

let[@def] rec list_sum (m : measure) (qs : part list) (j : int) =
  match qs with [] -> 0 | q :: rest -> list_sum m rest j + of_part m q j

let rec (listed_adds @ total) (m : measure) (t : tree) (rest : part list) (j : int) :
    {u : unit | list_sum m (listed t rest) j = tree_sum m t j + list_sum m rest j} =
  listed_def t rest; tree_sum_def m t j;
  match t with
  | Leaf -> ()
  | Node (a, q, b) ->
    let right = listed b rest in
    let here : part list = q :: right in
    list_sum_def m here j;
    listed_adds m b rest j; listed_adds m a here j

let[@def] parts (x : pixels) : part list = listed (years_parts Leaf x 0) []

(* The parts have, for each year and each measure, the sum over the pixels. *)
let (parts_add @ total) (m : measure) (x : pixels) (j : {j : int | 0 <= j}) :
    {u : unit | list_sum m (parts x) j = sum m x j} =
  parts_def x; all_bounded_def Leaf; tree_sum_def m Leaf j; list_sum_def m [] j;
  years_add m Leaf x 0 j; listed_adds m (years_parts Leaf x 0) [] j
