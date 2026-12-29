(* Section 17, entry 306: the answer of surface_spec.ml is right by surface_plain.ml. *)
open Bigint
open Word_spec
open Cell_spec
open Rows_spec
open Grid_spec
open Surface_spec
open Plain
open Rows_plain
open Grid_plain
open Surface_plain
open Place_laws
open Rows_laws
open Grid_laws

(* {1 The latest year} *)

let rec (filled_is @ total) (l : word list) (p : t) (n : t) (c : {c : cell list | in_column l p (surface_size l) n c}) : {u : unit | Latest_spec.some_filled (number_at l 5Z) c === some_filled_at l p n && Latest_spec.no_layer c === no_layer_at l p n} =
  in_column_def l p (surface_size l) n c; Latest_spec.some_filled_def (number_at l 5Z) c; some_filled_at_def l p n; Latest_spec.no_layer_def c; no_layer_at_def l p n; has_surface_def l p;
  match c with [] -> () | x :: more -> num_is l p x; filled_is l (p + surface_size l) (n - 1Z) more
type surface_line = { l : word list; c : cell list; w : t; y : t; size : t }
let[@def] is_surface (q : surface_line) : bool @ ghost = ghost_ (
  let l = q.l in stand l 7Z q.c && q.w = number_at l 2Z && q.y = number_at l 3Z && 1Z <= q.y && q.size = 1Z + 4Z * q.y && count q.c = q.size * q.w && 1Z <= number_at l 4Z && number_at l 4Z <= q.w)
let (sizes @ total) (q : {q : surface_line | is_surface q}) : {u : unit | surface_size q.l = 2Z * q.size && q.size <= count q.c && count q.c = q.size + q.size * (q.w - 1Z)} =
  is_surface_def q; surface_size_def q.l; watershed_size_def q.l 1Z 4Z; one_less q.size q.w; not_less q.size (q.w - 1Z)
let (year_column @ total) (q : {q : surface_line | is_surface q}) (y : {y : t | 1Z <= y && y <= q.y}) (s : {s : t | 1Z <= s && s <= 4Z}) : {u : unit | in_column q.l (surface_at y s) (surface_size q.l) q.w (in_year q.size q.w s y q.c)} =
  is_surface_def q; sizes q; surface_at_def y s; in_year_def q.size q.w s y q.c; pick_stands q.l 7Z (4Z * (y - 1Z) + s) q.size q.w q.c

let[@def transparent] tables_of (q : surface_line) (y : t) : Latest_spec.table list = whole_tables (number_at q.l 4Z) (number_at q.l 5Z) q.size q.w q.y y q.c
let rec (table_is @ total) (q : {q : surface_line | is_surface q}) (j : {j : t | 1Z <= j}) (i : {i : t | 1Z <= i && j + i - 1Z <= q.y}) :
    {u : unit | let x = Latest_spec.table_in (tables_of q j) i in let y = j + i - 1Z in x.Latest_spec.full === some_filled_at q.l (surface_at y 4Z) q.w && x.Latest_spec.absent === no_layer_at q.l (surface_at y 4Z) q.w && is_at q.l (own_surface q.l y) x.Latest_spec.own} =
  is_surface_def q; let l = q.l in whole_tables_def (number_at l 4Z) (number_at l 5Z) q.size q.w q.y j q.c; Latest_spec.table_in_def (tables_of q j) i;
  if i = 1Z then begin let c = in_year q.size q.w 4Z j q.c in year_column q j 4Z; filled_is l (surface_at j 4Z) q.w c; own_surface_def l j; cell_in_column l (surface_at j 4Z) (surface_size l) q.w c (number_at l 4Z) end
  else table_is q (j + 1Z) (i - 1Z)
[@@decreases i]
let (at_year_is @ total) (q : {q : surface_line | is_surface q}) (y : {y : t | 1Z <= y && y <= q.y}) :
    {u : unit | let x = Latest_spec.at_year (tables_of q 1Z) q.y 1Z y in x.Latest_spec.full === some_filled_at q.l (surface_at y 4Z) q.w && x.Latest_spec.absent === no_layer_at q.l (surface_at y 4Z) q.w && is_at q.l (own_surface q.l y) x.Latest_spec.own} =
  Latest_spec.at_year_def (tables_of q 1Z) q.y 1Z y; table_is q 1Z y
(* The last year is the one found from [y] on, or else the one found in front of [y]. *)
let rec (latest_is @ total) (q : {q : surface_line | is_surface q}) (y : {y : t | 1Z <= y && y <= q.y + 1Z}) :
    {u : unit | let t_ = tables_of q 1Z in let later = latest_from q.l y in Latest_spec.own_year t_ q.y 1Z q.y = (if later <> 0Z then later else Latest_spec.own_year t_ q.y 1Z (y - 1Z)) && 0Z <= later && later <= q.y} =
  is_surface_def q; let t_ = tables_of q 1Z in latest_from_def q.l y; if q.y < y then () else begin latest_is q (y + 1Z); Latest_spec.own_year_def t_ q.y 1Z y; at_year_is q y end
[@@decreases q.y - y + 1Z]
let rec (never_is @ total) (q : {q : surface_line | is_surface q}) (y : {y : t | 1Z <= y && y <= q.y + 1Z}) :
    {u : unit | let t_ = tables_of q 1Z in Latest_spec.never_there t_ q.y 1Z q.y === (never_a_layer q.l y && Latest_spec.never_there t_ q.y 1Z (y - 1Z))} =
  is_surface_def q; let t_ = tables_of q 1Z in never_a_layer_def q.l y; if q.y < y then () else begin never_is q (y + 1Z); Latest_spec.never_there_def t_ q.y 1Z y; at_year_is q y end
[@@decreases q.y - y + 1Z]

(* {1 Shares} *)

let (share_put @ total) (l : word list) (r : row) (e : {e : pair list | stands l r 1Z e}) (b : t option list) (items : {i : item list | is_written b i}) : {u : unit | is_written (put (share_of (number_at l 6Z) e) b) (share_item l r :: items)} =
  let gaps = number_at l 6Z in share_of_def gaps e; share_item_def l r; ratio_is l r gaps e; rounded_put 1_000_000Z (ratio_of gaps e) (or_else (row_why l r gaps) (no_answer_if (weights l r 1Z <= 0Z))) (worths l r 1Z) (weights l r 1Z) b items
let rec (years_put @ total) (q : {q : surface_line | is_surface q}) (y : {y : t | 1Z <= y}) : {u : unit | is_written (put_years (number_at q.l 6Z) q.size q.w q.y y q.c) (year_items q.l y)} =
  is_surface_def q; let l = q.l in let gaps = number_at l 6Z in put_years_def gaps q.size q.w q.y y q.c; year_items_def l y; is_written_def [] [];
  if q.y < y then () else begin
    years_put q (y + 1Z); let whole = in_year q.size q.w 4Z y q.c in year_column q y 4Z;
    let part (s : {s : t | 1Z <= s && s <= 3Z}) : {u : unit | stands l (all_in_year l y s) 1Z (beside (in_year q.size q.w s y q.c) whole)} =
      let r = all_in_year l y s in all_in_year_def l y s; surface_at_def y 4Z; x_at_def r 1Z; y_at_def r 1Z; year_column q y s; beside_is l r 1Z (in_year q.size q.w s y q.c) whole in
    let e1 = beside (in_year q.size q.w 1Z y q.c) whole in let e2 = beside (in_year q.size q.w 2Z y q.c) whole in let e3 = beside (in_year q.size q.w 3Z y q.c) whole in part 1Z; part 2Z; part 3Z;
    let b3 = put_years gaps q.size q.w q.y (y + 1Z) q.c in let i3 = year_items l (y + 1Z) in share_put l (all_in_year l y 3Z) e3 b3 i3; let b2 = put (share_of gaps e3) b3 in let i2 = share_item l (all_in_year l y 3Z) :: i3 in
    share_put l (all_in_year l y 2Z) e2 b2 i2; share_put l (all_in_year l y 1Z) e1 (put (share_of gaps e2) b2) (share_item l (all_in_year l y 2Z) :: i2) end
[@@decreases if q.y < y then 0Z else q.y - y + 1Z]
let (surface_put @ total) (q : {q : surface_line | is_surface q}) : {u : unit | is_written (put_surface (number_at q.l 4Z) (number_at q.l 5Z) (number_at q.l 6Z) q.size q.w q.y q.c) (surface_items q.l)} =
  is_surface_def q; sizes q; let l = q.l in let own = number_at l 4Z in let filled = number_at l 5Z in let gaps = number_at l 6Z in put_surface_def own filled gaps q.size q.w q.y q.c; surface_items_def l;
  let t_ = tables_of q 1Z in latest_is q 1Z; never_is q 1Z; Latest_spec.own_year_def t_ q.y 1Z 0Z; Latest_spec.never_there_def t_ q.y 1Z 0Z; let year = latest_from l 1Z in let surface = Latest_spec.column_figure t_ q.y 1Z year in
  Latest_spec.column_figure_def t_ q.y 1Z year; surface_reason_def l year; surface_value_def l year; missing_def 1Z; missing_def 5Z; let r = surface_reason l year in let v = surface_value l year in
  (if year = 0Z then () else begin at_year_is q year; is_at_def l (own_surface l year) surface end);
  over_def r v; missing_def r; known_def v; num_def surface;
  let before = q.size * (own - 1Z) in not_less q.size (own - 1Z); let _ : {u : unit | q.size * (q.w - 1Z) = before + q.size * (q.w - own) && 0Z <= q.size * (q.w - own)} = () in
  parted l 7Z q.c before; let mine = cells_behind before q.c in let a = own_area l in own_area_def l; let area = Latest_spec.cell_in mine 1Z in Latest_spec.cell_in_def mine 1Z; stand_def l a mine; count_def mine; num_is l a area; num_def area; is_at_def l a area;
  let mean (s : {s : t | 1Z <= s && s <= 3Z}) : {u : unit | stands l (own_season l s) 1Z (all_with (pick s 4Z q.y mine) area)} =
    let r = own_season l s in own_season_def l s; x_at_def r 1Z; pick_stands l a s 4Z q.y mine; all_with_is l r 1Z (pick s 4Z q.y mine) area in mean 2Z; mean 3Z;
  years_put q 1Z; let b4 = put_years gaps q.size q.w q.y 1Z q.c in let i4 = year_items l 1Z in let zaid = all_with (pick 3Z 4Z q.y mine) area in share_put l (own_season l 3Z) zaid b4 i4;
  let b3 = put (share_of gaps zaid) b4 in let i3 = share_item l (own_season l 3Z) :: i4 in let rabi = all_with (pick 2Z 4Z q.y mine) area in share_put l (own_season l 2Z) rabi b3 i3;
  let b2 = put (share_of gaps rabi) b3 in let i2 = share_item l (own_season l 2Z) :: i3 in
  let e = { x = surface; y = area } in let one = [ e ] in share_of_def gaps one; ratio_of_def gaps one; why_pairs_def gaps one; first_gap_of_def one; first_gap_of_def []; used_pairs_def one; used_pairs_def []; gap_of_def e; x_sum_def one; x_sum_def []; y_sum_def one; y_sum_def [];
  one_if_def true; one_if_def false; let why_ = or_else r (why l a) in or_else_def r (why l a); let d = number_at l a in answered_is (why_pairs gaps one) (0Z < y_sum one) (x_sum one) (y_sum one); let s = or_else why_ (no_answer_if (d <= 0Z)) in no_answer_if_def (d <= 0Z); or_else_def why_ (no_answer_if (d <= 0Z));
  or_else_def (why_pairs gaps one) (no_answer_if (not (0Z < y_sum one))); no_answer_if_def (not (0Z < y_sum one));
  rounded_put 1_000_000Z (ratio_of gaps one) s v d b2 i2; let b1 = put (share_of gaps one) b2 in let i1 = Figure (s, 1_000_000Z * v, d) :: i2 in whole_put r v surface b1 i1; number_put year (put surface b1) (Figure (r, v, 1Z) :: i1)

let (surface_told @ total) (l : word list) : {u : unit | let a = surface_reply l in settled (grid_question l 7Z 1Z 4Z) (surface_argument l) (yearly_size l) (surface_range l) (surface_says l a) a} =
  let a = surface_reply l in settled_def (grid_question l 7Z 1Z 4Z) (surface_argument l) (yearly_size l) (surface_range l) (surface_says l a) a;
  surface_reply_def l; grid_question_def l 7Z 1Z 4Z; surface_argument_def l; yearly_size_def l; surface_range_def l; surface_says_def l a; answer_is a; watershed_size_def l 1Z 4Z;
  amount_up l; rest_at_def l 0Z; step l 0Z; step l 1Z; step l 2Z; step l 3Z; step l 4Z; step l 5Z; step l 6Z;
  match l with
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest ->
    word_is l 2Z; word_is l 3Z; amount_rest l 7Z; amount_up rest; let w = number_at l 2Z in let y = number_at l 3Z in is_grid_def 1Z 4Z w y rest; has_years_def w y; outside_def 1Z w 100_000Z; outside_def 1Z y 100Z;
    argument_is l 4Z 1Z w; argument_is l 5Z 0Z 1Z; argument_is l 6Z 0Z 1Z;
    if grid_question l 7Z 1Z 4Z && not (surface_argument l) && not (yearly_size l) then begin
      let size = 1Z + 4Z * y in not_less size w; let cells = cells_of rest in cells_are l 7Z (size * w) 0Z 100_000_000_000_000Z;
      if surface_range l then () else begin
        let q = { l; c = cells; w; y; size } in is_surface_def q; surface_put q; size_def a; size_up (tail a 1Z); written_shows a 1Z (surface_items l) end end
    else ()
  | _ -> ()
let (surface_one @ total) (l : word list) (a : {a : t option list | gives a 0Z 0Z && surface_says l a}) (b : {b : t option list | gives b 0Z 0Z && surface_says l b}) : {u : unit | a === b} =
  surface_says_def l a; surface_says_def l b; same_before_def a b 0Z; one_more a b 0Z 0Z; one_shown a b 1Z (surface_items l)
