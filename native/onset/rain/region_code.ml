(* The code for the regions: one walk over the rows to the south, which keeps the codes of each row, and one back, which writes the lines. *)
open Numbers
open Common_spec
open Region_spec
open Region_read
open Region_own
open Outline_spec
open Region_near

(* {1 To the south} *)

(* What is kept of a row: its codes by step 1, and the last cell with a code above each of its cells. *)
type kept = { codes : int list; up : seen list }
(* The rows before row [r], the last of them first. *)
let[@def] rec stack (m : map) (r : int) (l : kept list) : bool =
  match l with [] -> r <= 0 | k :: later -> 0 < r && owns m (r - 1) 0 k.codes && aboves m (r - 1) 0 k.up && stack m (r - 1) later

let rec (owns_are @ total) (m : map) (r : int) (b : int) (o : {o : int list | codes_are (grid m.j) m.tehsils (m.j.row + r) m.j.col b m.j.across o}) : {u : unit | owns m r b o} =
  codes_are_def (grid m.j) m.tehsils (m.j.row + r) m.j.col b m.j.across o; owns_def m r b o; own_def m r b;
  match o with [] -> () | _ :: later -> owns_are m r (b + 1) later

let rec (south @ total) (m : part) (g : {g : Outline_spec.grid | g === grid m.j}) (e : {e : ready list | all_ready g m.tehsils e}) (r : {r : int | 0 <= r && r <= m.j.down}) (up : {l : seen list | aboves m (r - 1) 0 l})
    (before : {l : kept list | stack m r l}) : {l : kept list | stack m m.j.down l} =
  if r = m.j.down then before
  else begin
    let codes = row_codes g m.tehsils e (m.j.row + r) m.j.col m.j.across in
    ghost_ (owns_are m r 0 codes);
    let here = go_south m r (ghost_ 0) codes up in
    let k = { codes; up = here } in
    ghost_ (stack_def m (r + 1) (k :: before));
    south m g e (r + 1) here (k :: before)
  end
[@@decreases let r : int = r in let n : int = m.j.down in n - r]

(* {1 Whether a cell has a code} *)

let rec (some_in @ total) (m : map @ ghost) (r : int) (b : {b : int | 0 <= b}) (l : {l : int list | owns m r b l}) : {t : bool | t = some_along m r b} =
  ghost_ (owns_def m r b l; some_along_def m r b);
  match l with [] -> false | v :: later -> if v <> 0 then true else some_in m r (b + 1) later
let rec (some_kept @ total) (m : map @ ghost) (r : {r : int | 0 <= r && r <= m.j.down}) (l : {l : kept list | stack m r l}) (rest : {t : bool | t = some_code m r}) : {t : bool | t = some_code m 0} =
  ghost_ (stack_def m r l; some_code_def m (r - 1));
  match l with [] -> rest | k :: later -> some_kept m (r - 1) later (some_in m (r - 1) 0 k.codes || rest)

(* {1 India} *)

let[@def] rec all_ones (l : area list) = match l with [] -> true | a :: later -> a.code = 1 && all_ones later
let rec (outlines_one @ total) (b : bytes) (i : int) (n : int) : {u : unit | match outlines b i n with Broken -> true | Areas (l, _) -> all_ones l} =
  outlines_def b i n;
  if 0 < n then
    (match parts b (i + 1) (num b i) with
     | Broken_outline -> ()
     | Parts (o, next) -> outlines_one b next (n - 1); (match outlines b next (n - 1) with Broken -> () | Areas (l, _) -> all_ones_def ({ code = 1; outline = o } :: l)))
  else all_ones_def []
[@@decreases let n : int = n in if 0 < n then n else 0]
let (country_ones @ total) (b : bytes) : {u : unit | match input b with Unread -> true | Map m -> all_ones m.country} =
  input_def b; let j = job_of b in
  match areas b (9 + j.lands) j.areas with Broken -> () | Areas (_, next) -> outlines_one b next j.mainland
let rec (some_is @ total) (g : Outline_spec.grid) (l : {l : area list | all_ones l}) (r : int) (c : int) (so_far : {v : int | v = 0 || v = 1}) :
    {u : unit | last_code g l r c so_far = (if so_far = 1 || in_some g l r c then 1 else 0)} =
  all_ones_def l; last_code_def g l r c so_far; in_some_def g l r c;
  match l with [] -> () | a :: later -> some_is g later r c (if belongs g a.outline r c then 1 else so_far)

(* {1 Back to the north} *)

let rec (cells_of @ total) (s : string) (m : {m : part | input (View.contents s) === Map m}) (r : {r : int | 0 <= r && r < m.j.down}) (g : Outline_spec.grid @ ghost) (up : {l : seen list | aboves m r 0 l})
    (low : {l : seen list | belows m r 0 l}) (c : {c : int | 0 <= c}) (codes : {o : int list | owns m r c o})
    (india : {o : int list | g === grid m.j && codes_are g m.country (m.j.row + r) m.j.col c m.j.across o}) (from : {f : int | f = 9 + r * m.j.across}) (rest : line list) :
    {l : line list | l === row_lines (View.contents s) m r c rest} =
  let b = ghost_ (View.contents s) in
  ghost_ (row_lines_def b m r c rest; owns_def m r c codes; codes_are_def g m.country (m.j.row + r) m.j.col c m.j.across india);
  match codes, india with
  | v :: codes, i :: india ->
    ghost_ (cell_line_def b m r c; land_at_def b m r c; in_india_def b m r c; region_def m r c; country_ones b; some_is g m.country (m.j.row + r) (m.j.col + c) 0);
    let on_land = num_of s (from + c) = 1 in
    let region = if not on_land then 0 else if v <> 0 then v else nearest_code m r c m.j.down up low in
    let line = Numbers [Bigint.of_int region; (if on_land && i <> 0 then 1Z else 0Z)] in
    line :: cells_of s m r g up low (c + 1) codes india from rest
  | _ -> rest

let rec (north @ total) (s : string) (m : {m : part | input (View.contents s) === Map m}) (g : {g : Outline_spec.grid | g === grid m.j}) (e : {e : ready list | all_ready g m.country e}) (r : {r : int | 0 <= r && r <= m.j.down})
    (low : {l : seen list | belows m r 0 l}) (l : {l : kept list | stack m r l}) (rest : {l : line list | l === all_lines (View.contents s) m r}) : {l : line list | l === all_lines (View.contents s) m 0} =
  ghost_ (stack_def m r l);
  match l with
  | [] -> rest
  | k :: later ->
    let i = r - 1 in
    let low = go_north m i (ghost_ 0) k.codes low in
    let india = row_codes g m.country e (m.j.row + i) m.j.col m.j.across in
    ghost_ (all_lines_def (View.contents s) m i);
    north s m g e i low later (cells_of s m i (ghost_ g) k.up low 0 k.codes india (9 + i * m.j.across) rest)

let (grid_of @ total) (j : job) : {g : Outline_spec.grid | g === grid j} = ghost_ (grid_def j); grid j

let (lines @ total) (s : string) : {l : line list | l === answer (View.contents s)} =
  let b = ghost_ (View.contents s) in
  ghost_ (answer_def b);
  match input_of s with
  | Unread -> [Refused 0]
  | Map m ->
    match early s m with
    | Some why -> [Refused why]
    | None ->
      ghost_ (on_grid_def m.j.row m.j.col m.j.down m.j.across; stack_def m 0 []; some_code_def m m.j.down; all_lines_def b m m.j.down);
      let g = grid_of m.j in
      let l = south m g (prepare g m.tehsils) 0 (all_none m true m.j.across m.j.down 0) [] in
      if not (some_kept m m.j.down l false) then [Refused 5]
      else north s m g (prepare g m.country) m.j.down (all_none m false m.j.across m.j.down 0) l []
