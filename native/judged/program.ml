(* The program, from the bytes of the input file to those of OUT and to the characters of the page. *)
open Place
open Input_spec
open Input
open Rule_spec
open Output_spec
open Cells
open Sums
open Keep

(* {1 What is asked for}  [Go] has the numbers of the file and the sizes of the two arrays that are needed, and [Stop] is for a refused file. *)

type size = { g_ : int; wide : int; many : int }
let[@def] is_size (b : bytes) (z : size) = z.g_ = side b && z.wide = across b && z.many = cells b
type plan = Stop of reason | Go of job * size
let[@def] plan_right (b : bytes) (p : plan) : bool @ ghost = ghost_ (
  match refused b, p with Some why, Stop said -> why === said | None, Go (j, z) -> is_job b j && is_size b z && 0 < j.h && 0 < z.many | _ -> false)

let (plan @ total) (s : string) : {p : plan | plan_right (View.contents s) p} =
  let j = job_of s in
  match refused_of s j with
  | Some why -> ghost_ (plan_right_def (View.contents s) (Stop why)); Stop why
  | None ->
    ghost_ (let b = View.contents s in is_job_def b j; accepted_is b; side_def b; side_is b; cells_is b; down_def b; across_def b; cells_def b);
    let g = Int.Refined.div (root (Bigint.of_int (10_000 * j.hectares)) 100_000) 25 in
    let down = nearest_of g (j.h - 1) + 1 in let wide = nearest_of g (j.w - 1) + 1 in
    let z = { g_ = g; wide; many = whole (Bigint.mul (Bigint.of_int down) (Bigint.of_int wide)) } in
    ghost_ (is_size_def (View.contents s) z; plan_right_def (View.contents s) (Go (j, z)));
    Go (j, z)

type rooms = { of_rows : int iarray; of_cells : int iarray }
let[@def] has_room (p : plan) (r : rooms) = match p with Stop _ -> true | Go (j, z) -> Iarray.length r.of_rows = j.h && Iarray.length r.of_cells = z.many

(* How long the two arrays have to be. The runner makes them, as Vox has no total function that makes an array. Everything here is total. *)
let[@def] rows_asked (p : plan) = match p with Stop _ -> 0 | Go (j, _) -> j.h
let[@def] cells_asked (p : plan) = match p with Stop _ -> 0 | Go (_, z) -> z.many
let (plan_asks @ total) (b : bytes) (p : {p : plan | plan_right b p}) : {u : unit | 0 <= rows_asked p && 0 <= cells_asked p} = plan_right_def b p; rows_asked_def p; cells_asked_def p
let (rooms_of @ total) (p : plan) (of_rows : {a : int iarray | Iarray.length a = rows_asked p}) (of_cells : {a : int iarray | Iarray.length a = cells_asked p}) : {r : rooms | has_room p r} =
  let r = { of_rows; of_cells } in ghost_ (has_room_def p r; rows_asked_def p; cells_asked_def p); r

(* {1 The answer} *)

type made = { j : job; h : shape; sizes : int iarray; numbers : int iarray; counted : int iarray; lost : int iarray; expected : int iarray; found_in : int; kept_in_all : int; d : district }
let[@def] is_made (b : bytes) (m : made) : bool @ ghost = ghost_ (
  refused b === None && is_job b m.j && is_shape b m.h && has_sizes b m.sizes && has_numbers b m.numbers && summed { b; w = Counts; i = pixels b } m.counted && summed { b; w = Losses; i = pixels b } m.lost
  && summed { b; w = Densities; i = pixels b } m.expected && m.found_in = found b (cells b) && m.kept_in_all = kept_in b (cells b) && is_district b m.d (pixels b))
type answer = Refused of reason | Made of made
let[@def] right (b : bytes) (a : answer) : bool @ ghost = ghost_ (match a with Refused why -> refused b === Some why | Made m -> is_made b m)

let (shape_of @ total) (b : accepted @ ghost) (j : {j : job | is_job b j}) (z : {z : size | is_size b z}) (room : {a : int iarray | Iarray.length a = rows b}) : {h : shape | is_shape b h} =
  ghost_ (is_job_def b j; is_size_def b z; accepted_is b; side_is b; cells_is b);
  let bases = Made.table is_base (ghost_ b) j.h (fun r ->
    let v = whole (Bigint.mul (Bigint.of_int (nearest_of z.g_ r)) (Bigint.of_int z.wide)) in
    ghost_ (nearest_is (side b) r; spot_def (across b) (nearest (side b) r) 0; is_base_def b r v); v) room in
  let h = { g = z.g_; across_ = z.wide; cells_ = z.many; bases } in ghost_ (is_shape_def b h); h

let (answer_of @ total) (s : string) (p : {p : plan | plan_right (View.contents s) p}) (r : {r : rooms | has_room p r}) : {a : answer | right (View.contents s) a} =
  ghost_ (plan_right_def (View.contents s) p; has_room_def p r);
  match p with
  | Stop why -> ghost_ (right_def (View.contents s) (Refused why)); Refused why
  | Go (j, z) ->
    let b = ghost_ (View.contents s) in
    ghost_ (is_job_def b j; is_size_def b z; accepted_is b; side_is b; cells_is b);
    let h = shape_of (ghost_ b) j z r.of_rows in
    let sizes = sums_of s (ghost_ b) j h Sizes r.of_cells in
    ghost_ (has_sizes_def b sizes; largest_def b 0; found_def b 0; kept_in_def b 0; square_def (side b); Exact.grows (Bigint.of_int z.g_) 4_000Z (Bigint.of_int z.g_); Exact.grows (Bigint.of_int z.g_) 4_000Z 4_000Z);
    let t = tops_of (ghost_ b) sizes z.many 0 0 0 in
    let full = whole (Bigint.mul (Bigint.of_int z.g_) (Bigint.of_int z.g_)) in
    ghost_ (whole_def (Bigint.mul (Bigint.of_int z.g_) (Bigint.of_int z.g_)));
    let k = kept_all (ghost_ b) j.uncut t.top_ full sizes z.many 0 0 in
    let numbers = numbers_of (ghost_ b) j.uncut t.top_ full sizes z.many k r.of_cells in
    let counted = sums_of s (ghost_ b) j h Counts r.of_cells in let lost = sums_of s (ghost_ b) j h Losses r.of_cells in let expected = sums_of s (ghost_ b) j h Densities r.of_cells in
    let none = { unjudged = 0; eligible = 0; seen = 0; predicted = 0 } in
    ghost_ (is_district_def b none 0; total_def b Unjudged 0; total_def b Eligible 0; total_def b Seen 0; total_def b Predicted 0);
    let d = district_of s (ghost_ b) j j.n 0 none in
    let m = { j; h; sizes; numbers; counted; lost; expected; found_in = t.found_; kept_in_all = k; d } in
    ghost_ (is_made_def b m; right_def b (Made m)); Made m

(* {1 The page, one line at a time} *)

(* The lines that are left from a place on. *)
let[@def] left (b : bytes) (q : place) : line list = match q with Head k -> head_from b k | Cells c -> cells_from b c | Residuals c -> residuals_from b c | District k -> district_from b k | End -> []
let[@def] is_place (b : bytes) (q : place) = match q with Head k -> 0 <= k && k < 3 | Cells c | Residuals c -> 0 <= c && c <= cells b | District k -> 0 <= k && k < 8 | End -> true

let rec (numbers_out @ total) (l : Bigint.t list) (after : int list) : {t : int list | t === numbers_text l after} =
  ghost_ (numbers_text_def l after); match l with [] -> 10 :: after | v :: later -> 32 :: Digits.write v (numbers_out later after)
let (line_out @ total) (l : line) : {t : int list | t === line_text l []} = ghost_ (line_text_def l []); Words.append (name l.word) (numbers_out l.numbers [])

(* A line, the characters for it, and the place after it. *)
type step = { line : line; chars : int list; later : place }
let[@def] is_step (b : bytes) (q : place) (t : step) : bool @ ghost = ghost_ (t.chars === line_text t.line [] && left b q === t.line :: left b t.later && is_place b t.later)
let[@inline] (say @ total) (line : line) (later : place) : {t : step | t.line === line && t.later === later && t.chars === line_text line []} = { line; chars = line_out line; later }

let (head_out @ total) (b : accepted @ ghost) (m : {m : made | is_made b m}) (k : {k : int | 0 <= k && k < 3}) : {t : step | is_step b (Head k) t} =
  ghost_ (is_made_def b m; is_shape_def b m.h; head_line_def b k; head_from_def b k; head_from_def b (k + 1); left_def b (Head k); cells_is b);
  let line = if k = 0 then one Side m.h.g else if k = 1 then one Found m.found_in else one Kept m.kept_in_all in
  let later = if k < 2 then Head (k + 1) else Cells 0 in
  let t = say line later in ghost_ (left_def b later; is_place_def b later; is_step_def b (Head k) t); t

let (district_out @ total) (b : accepted @ ghost) (m : {m : made | is_made b m}) (k : {k : int | 0 <= k && k < 8}) : {t : step | is_step b (District k) t} =
  ghost_ (is_made_def b m; is_district_def b m.d (pixels b); sum_def b Rule_spec.Unjudged; sum_def b Rule_spec.Eligible; sum_def b Seen; sum_def b Rule_spec.Predicted;
    difference_def b; error_def b; observed_share_def b; predicted_share_def b; district_line_def b k; district_from_def b k; district_from_def b (k + 1); left_def b (District k));
  let d = m.d in let observed = area d.seen in let eligible = area d.eligible in
  let line = if k = 0 then one Unjudged d.unjudged else if k = 1 then one Eligible eligible else if k = 2 then one Observed observed else if k = 3 then one Predicted d.predicted else if k = 4 then one Difference (d.predicted - observed)
    else if k = 5 then { word = Error; numbers = [Quotient.millionths (d.predicted - observed) observed] } else if k = 6 then { word = Observed_share; numbers = [Quotient.millionths observed eligible] }
    else { word = Predicted_share; numbers = [Quotient.millionths d.predicted eligible] } in
  let later = if k < 7 then District (k + 1) else End in
  let t = say line later in ghost_ (left_def b later; is_place_def b later; is_step_def b (District k) t); t

(* The next kept cell from [c] on, and after the last one the district. *)
let rec (residual_out @ total) (b : accepted @ ghost) (m : {m : made | is_made b m}) (n : {n : int | n = cells b}) (c : {c : int | 0 <= c && c <= n}) : {t : step | is_step b (Residuals c) t} =
  ghost_ (is_made_def b m; residuals_from_def b c; left_def b (Residuals c); left_def b (Residuals (c + 1)); left_def b (District 0); cells_is b; accepted_is b);
  if c = n then begin let t = district_out (ghost_ b) m 0 in ghost_ (is_step_def b (District 0) t; is_step_def b (Residuals c) t); t end
  else begin
    ghost_ (number_is b c; residual_line_def b c; of_cell_def Counts c; of_cell_def Losses c; of_cell_def Densities c; is_place_def b (Residuals (c + 1)));
    let k = number_of (ghost_ b) m.numbers c in
    if 0 < k then begin
      let counted = item (ghost_ b) (ghost_ Counts) m.counted c in let actual = area (item (ghost_ b) (ghost_ Losses) m.lost c) in let predicted = item (ghost_ b) (ghost_ Densities) m.expected c in
      let t = say { word = Residual; numbers = [Bigint.of_int k; Bigint.of_int counted; Bigint.of_int actual; Bigint.of_int predicted; Bigint.of_int (predicted - actual)] } (Residuals (c + 1)) in
      ghost_ (is_step_def b (Residuals c) t); t end
    else begin let t = residual_out (ghost_ b) m n (c + 1) in ghost_ (is_step_def b (Residuals (c + 1)) t; is_step_def b (Residuals c) t); t end end
[@@decreases let n : int = n in let c : int = c in n - c]

let rec (cell_out @ total) (b : accepted @ ghost) (m : {m : made | is_made b m}) (n : {n : int | n = cells b}) (c : {c : int | 0 <= c && c <= n}) : {t : step | is_step b (Cells c) t} =
  ghost_ (is_made_def b m; is_shape_def b m.h; cells_from_def b c; left_def b (Cells c); left_def b (Cells (c + 1)); left_def b (Residuals 0); cells_is b; accepted_is b);
  if c = n then begin let t = residual_out (ghost_ b) m n 0 in ghost_ (is_step_def b (Residuals 0) t; is_step_def b (Cells c) t); t end
  else begin
    ghost_ (number_is b c; cell_line_def b c; is_place_def b (Cells (c + 1)));
    let k = number_of (ghost_ b) m.numbers c in
    if 0 < k then begin
      let a = row m.h.across_ c in let e = col m.h.across_ c in
      let t = say { word = Cell; numbers = [Bigint.of_int k; Bigint.of_int a; Bigint.of_int e; Bigint.of_int (size_of (ghost_ b) m.sizes c)] } (Cells (c + 1)) in
      ghost_ (is_step_def b (Cells c) t); t end
    else begin let t = cell_out (ghost_ b) m n (c + 1) in ghost_ (is_step_def b (Cells (c + 1)) t; is_step_def b (Cells c) t); t end end
[@@decreases let n : int = n in let c : int = c in n - c]

(* A place in what is written. It is used up by asking for what stands there, which comes with the place after it. *)
type told = { q : place @@ aliased }
type spoken = Nothing | Says of int list @@ aliased * told
let (first_line @ total) (b : bytes @ ghost) : {t : told | t.q === Head 0 && is_place b t.q} @ unique = ghost_ (is_place_def b (Head 0)); { q = Head 0 }
let (next_line @ total) (b : accepted @ ghost) (m : {m : made | is_made b m}) (t : {t : told | is_place b t.q} @ unique) :
    {r : spoken | match r with
      | Nothing -> left b t.q === []
      | Says (chars, later) -> is_place b later.q && (match left b t.q with [] -> false | line :: lines -> chars === line_text line [] && lines === left b later.q)} @ unique =
  let q = t.q in
  ghost_ (is_place_def b q; left_def b q; is_made_def b m; is_shape_def b m.h);
  match q with
  | End -> Nothing
  | _ ->
    let t = (match q with Head k -> head_out (ghost_ b) m k | Cells c -> cell_out (ghost_ b) m m.h.cells_ c | Residuals c -> residual_out (ghost_ b) m m.h.cells_ c | District k -> district_out (ghost_ b) m k | End -> say { word = Side; numbers = [] } End) in
    ghost_ (is_step_def b q t);
    Says (t.chars, { q = t.later })

(* {1 OUT, one number at a time} *)

type spot = { i : int }
type bytes_out = Done | Bytes of int list @@ aliased * spot
let[@def] is_spot (b : bytes) (t : spot) = 0 <= t.i && t.i <= 2 * pixels b
let (first_number @ total) (b : accepted @ ghost) : {t : spot | is_spot b t && t.i = 0} @ unique = ghost_ (accepted_is b; is_spot_def b { i = 0 }); { i = 0 }

let (item_of @ total) (s : string) (b : {b : accepted | b === View.contents s} @ ghost) (m : {m : made | is_made b m}) (i : {i : int | 0 <= i && i < 2 * pixels b}) : {v : int | v = Output_spec.item b i} =
  ghost_ (is_made_def b m; Output_spec.item_def b i; accepted_is b; is_job_def b m.j);
  let n = m.j.n in
  if i < n then begin
    ghost_ (number_at_def b i; inside_def b i);
    if value_of s m.j 0 i = 1 then number_of (ghost_ b) m.numbers (cell_at (ghost_ b) m.j m.h i) else 0 end
  else begin
    let p = i - n in ghost_ (code_at_def b p; first_def b p; early_def b p; late_def b p);
    code (value_of s m.j 1 p) (value_of s m.j 3 p) (value_of s m.j 4 p) end

let (next_number @ total) (s : string) (b : {b : accepted | b === View.contents s} @ ghost) (m : {m : made | is_made b m}) (t : {t : spot | is_spot b t} @ unique) :
    {r : bytes_out | match r with
      | Done -> t.i = 2 * pixels b
      | Bytes (l, later) -> t.i < 2 * pixels b && l === four (Output_spec.item b t.i) && later.i = t.i + 1 && is_spot b later} @ unique =
  let i = t.i in
  ghost_ (is_spot_def b t; is_spot_def b { i = i + 1 }; accepted_is b; is_made_def b m; is_job_def b m.j);
  if i < 2 * m.j.n then Bytes (four (item_of s (ghost_ b) m i), { i = i + 1 }) else Done
