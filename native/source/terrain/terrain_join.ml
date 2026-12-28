(* The program: from the files to the labels, by the parts that are proved elsewhere. *)
open Outline_spec
open Values
open Shared_sums
open Shared_terrain
open Terrain_source

(* {1 Maps as [Terrain_zone] reads them} *)

let (filled_at @ total) (z : Zone.rows) (at : (place -> int) @ total) (row : int) (col : int) (width : {n : int | 0 <= n})
    (n : {n : int | n = Iarray.length z && rows_are z at row col width n}) (i : {i : int | 0 <= i && i < n}) :
    {u : unit | Terrain_zone.width z i = width} =
  rows_place z at row col width n i; Outline_map.item_def z i; Terrain_zone.width_def z i

let (filled_place @ total) (z : Zone.rows) (at : (place -> int) @ total) (row : int) (col : int) (width : {n : int | 0 <= n})
    (n : {n : int | n = Iarray.length z && rows_are z at row col width n}) (i : {i : int | 0 <= i && i < n})
      (j : {j : int | 0 <= j && j < width}) :
    {u : unit | Terrain_zone.at z i j = at { r = row + i; c = col + j }} =
  rows_place z at row col width n i; Outline_map.item_def z i; Terrain_zone.at_def z i j;
  row_place (Iarray.Refined.get z i) at (row + i) col width j

let (mapped_at @ total) (g : grid) (o : region) (f : file) (w : {w : Outline_answer.window | Outline_answer.window_right g o w})
    (z : {z : Zone.rows | map_of g o f w z}) (i : {i : int | 0 <= i && i < w.height}) :
    {u : unit | Terrain_zone.width z i = w.width} =
  Outline_answer.window_right_def g o w; map_of_def g o f w z; Outline_map.row_is g o (raster_of f) z w.row w.col w.width 0 i;
  Outline_map.item_def z i; Terrain_zone.width_def z i

let (mapped_place @ total) (g : grid) (o : region) (f : file) (w : {w : Outline_answer.window | Outline_answer.window_right g
    o w})
    (z : {z : Zone.rows | map_of g o f w z}) (i : {i : int | 0 <= i && i < w.height}) (j : {j : int | 0 <= j && j < w.width}) :
    {u : unit | Terrain_zone.at z i j = code_of g o f { r = w.row + i; c = w.col + j }} =
  at_place g o f w z i j; map_of_def g o f w z; Outline_map.item_def z i; Terrain_zone.at_def z i j

(* {1 The landform under each pixel} *)

let (column_of @ total) (s : source) (f : {f : grid | f === own_grid s}) (g : {g : grid | g === grid s}) (c : int) :
    {v : Zone.pixel_area | v = (column_next s) c} =
  ghost_ (column_next_def s c; column_under_def f g c; Grid_spec.under_def First (columns f)
    (columns g) c (column_under f g c); columns_def f);
  Place.under_of First (columns_of f) (columns_of g) c + 1
let (row_of @ total) (s : source) (f : {f : grid | f === own_grid s}) (g : {g : grid | g === grid s}) (r : int) :
    {v : Zone.pixel_area | v = (row_next s) r} =
  ghost_ (row_next_def s r; row_under_def f g r; Grid_spec.under_def First (lines f) (lines g) r (row_under f g r); lines_def f);
  Place.under_of First (lines_of f) (lines_of g) r + 1

(* Number [i] of a list that has [at from], [at (from + 1)] and so on, or that value itself beyond the list. *)
let[@inline] (listed @ total) (at : (int -> int) @ total) (value : ((r : int) -> {v : Zone.pixel_area | v = at r}) @ total)
    (from : int)
    (l : {l : Zone.areas | cells_are l at from (Iarray.length l)}) (i : int) : {v : int | v = at i} =
  let j = i - from in
  if 0 <= j && j < Iarray.length l then begin
    ghost_ (cells_place l at from (Iarray.length l) j; Zone.area_at_def l j); Iarray.Refined.get l j
  end else value i

let (landform_of @ total) (s : source) (p : place) : {v : int | v = landform s p} =
  ghost_ (landform_def s p);
  match s.landforms with
  | Raster f -> ghost_ (value_of_def f p; raster_of_def f); Outline_map.value_at (raster_of f) p.r p.c
  | Map m ->
    if m.top <= p.r && p.r <= m.top + 40_000 && m.left <= p.c && p.c <= m.left + 40_000 then
      Terrain_zone.value m.codes (p.r - m.top) (p.c - m.left)
    else 14

(* {1 What the finished pipeline takes} *)

type parts = {
  w : Outline_answer.window; own : Outline_answer.window; m : Terrain_zone.maps; plains : Zone.rows; slopes : Zone.rows }

let[@def] made (r : Terrain_spec.rule) (s : source) (ground : (int -> int) @ total) (own : (int -> int) @ total) (p : parts) =
  let g : grid = grid s in let o : region = region s in let w : Outline_answer.window = p.w in
    let v : Outline_answer.window = p.own in
  let m : Terrain_zone.maps = p.m in
  Outline_answer.window_right g o w && Outline_answer.window_right (own_grid s) o v
  && map_of g o s.a w m.a && map_of g o s.b w m.b && map_of g o s.c w m.c
  && Iarray.length m.relief = w.height && rows_are m.relief (relief_at s) w.row w.col w.width w.height
  && Iarray.length m.forms = v.height && rows_are m.forms (form_at s) v.row v.col v.width v.height
  && weights s.number m.ground ground w.row w.height && weights s.number m.forms_ground own v.row v.height
  && Iarray.length p.plains = w.height && rows_are p.plains (side_at s Plains r.tie) w.row w.col w.width w.height
  && Iarray.length p.slopes = w.height && rows_are p.slopes (side_at s Slopes r.tie) w.row w.col w.width w.height

let (agrees @ total) (r : Terrain_spec.rule) (s : source) (ground : (int -> int) @ total) (own : (int -> int) @ total)
    (p : {p : parts | made r s ground own p}) (i : {i : int | 0 <= i
    && i < p.w.height})
    (j : {j : int | 0 <= j && j < p.w.width}) :
    {u : unit | Terrain_zone.agree p.m i j
      && Terrain_zone.wanted Plains r.tie p.m i j = (side_at s Plains r.tie) { r = p.w.row + i; c = p.w.col + j }
      && Terrain_zone.wanted Slopes r.tie p.m i j = (side_at s Slopes r.tie) { r = p.w.row + i; c = p.w.col + j }} =
  let g = grid s in let o = region s in let w = p.w in let m = p.m in let q = { r = w.row + i; c = w.col + j } in
  made_def r s ground own p; Outline_answer.window_right_def g o w; let inside = belongs g o q.r q.c in
  mapped_place g o s.a w m.a i j; mapped_place g o s.b w m.b i j; mapped_place g o s.c w m.c i j;
  filled_place m.relief (relief_at s) w.row w.col w.width w.height i j;
  code_of_def g o s.a q; code_of_def g o s.b q; code_of_def g o s.c q; relief_at_def s q;
  Zone.meaning_def inside (value_of s.a q); Zone.meaning_def inside (value_of s.b q); Zone.meaning_def inside (value_of s.c q);
  Zone.meaning_def inside (landform_under s q);
  Terrain_zone.agree_def m i j; Terrain_zone.wanted_def Plains r.tie m i j; Terrain_zone.wanted_def Slopes r.tie m i j;
  side_at_def s Plains r.tie q; side_at_def s Slopes r.tie q

let rec (row_agrees @ total) (r : Terrain_spec.rule) (s : source) (ground : (int -> int) @ total) (own : (int -> int) @ total)
    (p : {p : parts | made r s ground own p}) (i : {i : int | 0 <= i
    && i < p.w.height})
    (n : {n : int | 0 <= n && n <= p.w.width}) :
    {u : unit | Terrain_zone.row_agrees p.m i n && Terrain_zone.row_holds Plains r.tie p.m p.plains i n
      && Terrain_zone.row_holds Slopes r.tie p.m p.slopes i n} =
  Terrain_zone.row_agrees_def p.m i n; Terrain_zone.row_holds_def Plains r.tie p.m p.plains i n;
    Terrain_zone.row_holds_def Slopes r.tie p.m p.slopes i n;
  if n = 0 then () else begin
    let j = n - 1 in let w = p.w in
    row_agrees r s ground own p i j; agrees r s ground own p i j; made_def r s ground own p;
    Outline_answer.window_right_def (grid s) (region s) w;
    filled_place p.plains (side_at s Plains r.tie) w.row w.col w.width w.height i j;
    filled_place p.slopes (side_at s Slopes r.tie) w.row w.col w.width w.height i j
  end
[@@decreases let n : int = n in n]

let rec (rows_agree @ total) (r : Terrain_spec.rule) (s : source) (ground : (int -> int) @ total) (own : (int -> int) @ total)
    (p : {p : parts | made r s ground own p}) (n : {n : int | 0 <= n
    && n <= p.w.height}) :
    {u : unit | Terrain_zone.rows_agree p.m n && Terrain_zone.rows_hold Plains r.tie p.m p.plains n
      && Terrain_zone.rows_hold Slopes r.tie p.m p.slopes n} =
  Terrain_zone.rows_agree_def p.m n; Terrain_zone.rows_hold_def Plains r.tie p.m p.plains n;
    Terrain_zone.rows_hold_def Slopes r.tie p.m p.slopes n;
  if n = 0 then () else begin
    let i = n - 1 in let w = p.w in let g = grid s in let o = region s in let m = p.m in
    rows_agree r s ground own p i; made_def r s ground own p; Outline_answer.window_right_def g o w;
    row_agrees r s ground own p i w.width;
    mapped_at g o s.a w m.a i; mapped_at g o s.b w m.b i; mapped_at g o s.c w m.c i;
    filled_at m.relief (relief_at s) w.row w.col w.width w.height i;
    filled_at p.plains (side_at s Plains r.tie) w.row w.col w.width w.height i;
    filled_at p.slopes (side_at s Slopes r.tie) w.row w.col w.width w.height i
  end
[@@decreases let n : int = n in n]

(* The finished pipeline finds nothing to refuse in these maps, but for the size. *)
let (all_agree @ total) (r : Terrain_spec.rule) (s : source) (ground : (int -> int) @ total) (own : (int -> int) @ total)
    (p : {p : parts | made r s ground own p}) :
    {u : unit | Terrain_zone.shaped p.m && Terrain_zone.holds Plains r.tie p.m p.plains
      && Terrain_zone.holds Slopes r.tie p.m p.slopes} =
  made_def r s ground own p; rows_agree r s ground own p p.w.height; map_of_def (grid s) (region s) s.a p.w p.m.a;
  map_of_def (grid s)
    (region s) s.b p.w p.m.b;
  map_of_def (grid s) (region s) s.c p.w p.m.c;
  weights_def s.number p.m.ground ground p.w.row p.w.height; weights_def s.number p.m.forms_ground own p.own.row p.own.height;
  Terrain_zone.shaped_def p.m; Terrain_zone.holds_def Plains r.tie p.m p.plains; Terrain_zone.holds_def Slopes r.tie p.m p.slopes

(* The answer of the finished pipeline has zones of its own, and says that they hold the codes. Any such zone has the codes of
   the places. *)
let rec (row_told @ total) (r : Terrain_spec.rule) (s : source) (ground : (int -> int) @ total) (own : (int -> int) @ total)
    (p : {p : parts | made r s ground own p}) (side : Terrain_spec.side)
    (z : {z : Zone.rows | Terrain_zone.holds side r.tie p.m z}) (i : {i : int | 0 <= i && i < p.w.height})
      (a : {a : Zone.row | Outline_map.item z i === Some a})
    (n : {n : int | 0 <= n && n <= p.w.width && Terrain_zone.row_holds side r.tie p.m z i n}) :
    {u : unit | row_is a (side_at s side r.tie) (p.w.row + i) p.w.col n} =
  let at = side_at s side r.tie in Outline_map.item_def z i;
  row_is_def a at (p.w.row + i) p.w.col n; Terrain_zone.row_holds_def side r.tie p.m z i n;
  if n = 0 then () else begin row_told r s ground own p side z i a (n - 1); agrees r s ground own p i (n - 1);
  Terrain_zone.at_def z i (n - 1) end
[@@decreases let n : int = n in n]

let rec (rows_told @ total) (r : Terrain_spec.rule) (s : source) (ground : (int -> int) @ total) (own : (int -> int) @ total)
    (p : {p : parts | made r s ground own p}) (side : Terrain_spec.side)
    (z : {z : Zone.rows | Terrain_zone.holds side r.tie p.m z}) (n : {n : int | 0 <= n && n <= p.w.height}) :
    {u : unit | Iarray.length z = p.w.height && rows_are z (side_at s side r.tie) p.w.row p.w.col p.w.width n} =
  let w = p.w in made_def r s ground own p; Terrain_zone.holds_def side r.tie p.m z;
  Outline_answer.window_right_def (grid s) (region s) w;
  rows_are_def z (side_at s side r.tie) w.row w.col w.width n;
  if n = 0 then () else begin
    let i = n - 1 in
    rows_told r s ground own p side z i; Terrain_zone.row_of side r.tie p.m z w.height i;
    filled_at p.m.relief (relief_at s) w.row w.col w.width w.height i;
    Terrain_zone.width_def z i; Outline_map.item_def z i; row_told r s ground own p side z i (Iarray.Refined.get z i) w.width
  end
[@@decreases let n : int = n in n]

(* {1 Its areas are those of the plane} *)

let (forms_outside @ total) (s : source) (w : {w : Outline_answer.window | Outline_answer.window_right (own_grid s) (region s) w})
    (r : int) (c : {c : int | out w.row w.height w.col w.width r c}) : {u : unit | (form_at s) { r; c } = 15} =
  let p = { r; c } in
  beyond (own_grid s) (region s) w r c; form_at_def s p; Zone.meaning_def false (landform s p)

let (covers_outside @ total) (s : source) (w : {w : Outline_answer.window | Outline_answer.window_right (grid s) (region s) w})
    (side : Terrain_spec.side) (tie : Terrain_spec.tie) (r : int) (c : {c : int | out w.row w.height w.col w.width r c}) :
    {u : unit | (relief_at s) { r; c } = 15 && (side_at s side tie) { r; c } = 15} =
  let p = { r; c } in let g = grid s in let o = region s in
  beyond g o w r c; relief_at_def s p; Zone.meaning_def false (landform_under s p); side_at_def s side tie p;
  Terrain_spec.code_def side tie false (relief_at s p) (code_of g o s.a p) (code_of g o s.b p) (code_of g o s.c p)

let (form_sum @ total) (r : Terrain_spec.rule) (s : source) (ground : (int -> int) @ total) (own : (int -> int) @ total)
    (p : {p : parts | made r s ground own p}) (k : {k : int | k <> 15}) :
    {u : unit | let at = form_at s in Zone.area p.m.forms p.m.forms_ground k p.own.height = amount s.number at own k
      && Laws.below p.m.forms p.m.forms_ground 15 p.own.height = amount s.number at own 15} =
  let w = p.own in
  made_def r s ground own p; Outline_answer.window_right_def (own_grid s) (region s) w;
  let at = form_at s in
  let (outside @ total) (i : int) (c : {c : int | out w.row w.height w.col w.width i c}) : {u : unit | at { r = i; c } = 15} =
    forms_outside s w i c in
  plane_amount s.number at own p.m.forms p.m.forms_ground k w.row w.col w.width w.height outside

(* All pixels of both grids, for the ground area and for what shares count. *)
let (sizes_sum @ total) (r : Terrain_spec.rule) (s : source) (ground : (int -> int) @ total) (own : (int -> int) @ total)
    (p : {p : parts | made r s ground own p})
    (area : {a : Zone.areas | Iarray.length a = p.w.height && cells_are a ground p.w.row p.w.height})
    (own_area : {a : Zone.areas | Iarray.length a = p.own.height && cells_are a own p.own.row p.own.height}) :
    {u : unit | Laws.below p.m.relief area 15 p.w.height = size s ground
      && Laws.below p.m.forms own_area 15 p.own.height = own_size s own
      && Laws.below p.m.relief p.m.ground 15 p.w.height = cover_area s ground 15} =
  let w = p.w in let v = p.own in
  made_def r s ground own p; Outline_answer.window_right_def (grid s) (region s) w;
  Outline_answer.window_right_def (own_grid s) (region s) v; size_def s ground; own_size_def s own; cover_area_def s ground 15;
  let at = relief_at s in let form = form_at s in
  let (outside @ total) (i : int) (c : {c : int | out w.row w.height w.col w.width i c}) : {u : unit | at { r = i; c } = 15} =
    covers_outside s w Plains r.tie i c in
  let (own_outside @ total) (i : int) (c : {c : int | out v.row v.height v.col v.width i c}) :
      {u : unit | form { r = i; c } = 15} = forms_outside s v i c in
  plane at ground p.m.relief area 1 w.row w.col w.width w.height outside;
  plane form own p.m.forms own_area 1 v.row v.col v.width v.height own_outside;
  plane_amount s.number at ground p.m.relief p.m.ground 1 w.row w.col w.width w.height outside

let (side_sum @ total) (r : Terrain_spec.rule) (s : source) (ground : (int -> int) @ total) (own : (int -> int) @ total)
    (p : {p : parts | made r s ground own p}) (side : Terrain_spec.side)
    (z : {z : Zone.rows | Terrain_zone.holds side r.tie p.m z}) (k : {k : int | k <> 15}) :
    {u : unit | let at = side_at s side r.tie in Zone.area z p.m.ground k p.w.height = amount s.number at ground k} =
  let w = p.w in
  made_def r s ground own p; Outline_answer.window_right_def (grid s) (region s) w;
  let at = side_at s side r.tie in
  let (outside @ total) (i : int) (c : {c : int | out w.row w.height w.col w.width i c}) : {u : unit | at { r = i; c } = 15} =
    covers_outside s w side r.tie i c in
  rows_told r s ground own p side z w.height;
  plane_amount s.number at ground z p.m.ground k w.row w.col w.width w.height outside

let rec (kind_sum @ total) (r : Terrain_spec.rule) (s : source) (ground : (int -> int) @ total) (own : (int -> int) @ total)
    (p : {p : parts | made r s ground own p}) (k : int)
    (g : {g : int | 0 <= g && g <= 15}) :
    {u : unit | Terrain_spec.kind_area p.m.forms p.m.forms_ground p.own.height k g
      = (let at = form_at s in kind_total s.number at own k g)} =
  let at = form_at s in
  Terrain_spec.kind_area_def p.m.forms p.m.forms_ground p.own.height k g; kind_total_def s.number at own k g;
  if g = 0 then () else begin kind_sum r s ground own p k (g - 1); form_sum r s ground own p (g - 1) end
[@@decreases let g : int = g in g]

let (terrain_is @ total) (r : Terrain_spec.rule) (c : Terrain_spec.centres) (s : source) (ground : (int -> int) @ total)
    (own : (int -> int) @ total) (p : {p : parts | made r s ground own p})
    (f : {f : Terrain_labels.figures | Terrain_spec.terrain_parts p.m.forms p.m.forms_ground f.parts f.whole
      && f.total = Laws.below p.m.forms p.m.forms_ground 15 (Iarray.length p.m.forms)
        && Terrain_labels.figured false c.of_terrain true true true f}) :
    {u : unit | let at = form_at s in terrain_right c s.number at own (form_area s own 15) f} =
  let at = form_at s in
  form_area_def s own 15; made_def r s ground own p; Terrain_spec.terrain_parts_def p.m.forms p.m.forms_ground f.parts f.whole;
  form_sum r s ground own p 0; kind_sum r s ground own p 0 15; kind_sum r s ground own p 1 15; kind_sum r s ground own p 2 15;
  kind_sum r s ground own p 3 15; kind_sum r s ground own p 4 15;
  terrain_right_def c s.number at own (form_area s own 15) f

let (side_is @ total) (r : Terrain_spec.rule) (s : source) (ground : (int -> int) @ total) (own : (int -> int) @ total)
    (p : {p : parts | made r s ground own p && Laws.below p.m.relief p.m.ground 15 p.w.height = cover_area s ground 15})
    (side : Terrain_spec.side) (centres : Terrain_spec.points) (list : int iarray) (size_ : {n : int | n = size s ground})
    (label : int) (sure : bool) (z : Zone.rows)
    (f : {f : Terrain_labels.figures | Terrain_labels.side_right side r centres list p.m size_ label sure z f}) :
    {u : unit | let at = side_at s side r.tie in
      side_right r s.number at ground (cover_area s ground 15) (size s ground) side centres list label sure f} =
  let at = side_at s side r.tie in
  made_def r s ground own p; Terrain_labels.side_right_def side r centres list p.m size_ label sure z f;
  Terrain_zone.holds_def side r.tie p.m z; Terrain_spec.side_parts_def r.own r.empty z p.m.ground f.parts f.whole;
  let sum (k : {k : int | k <> 15}) : {u : unit | Zone.area z p.m.ground k p.w.height = amount s.number at ground k} =
    side_sum r s ground own p side z k in
  sum 1; sum 2; sum 3; sum 4; sum 5; sum 6; sum 7; sum 8; sum 9; sum 11; sum 12; sum 13;
  side_right_def r s.number at ground (cover_area s ground 15) (size s ground) side centres list label sure f

(* {1 Filling the maps} *)

(* What the pixels of the rows count. [cells] has their areas. *)
let counted (number : bool) (ground : (int -> int) @ total) (row : int) (n : few)
    (cells_ : {a : Zone.areas | Iarray.length a = n && cells_are a ground row n}) :
    {a : Zone.areas | weights number a ground row n} =
  let (value @ total) (r : int) : {v : Zone.pixel_area | v = one r} = ghost_ (one_def r); 1 in
  let a = if number then cells one value row n else cells_ in
  ghost_ (weights_def number a ground row n); a

let fill (r : Terrain_spec.rule) (s : {s : source | whole_files s}) (ground : (int -> int) @ total)
    (own : (int -> int) @ total) (g : {g : grid | g === grid s})
    (f : {f : grid | f === own_grid s}) (o : {o : region | o === region s})
    (w : {w : Outline_answer.window | Outline_answer.window_right g o w})
      (v : {v : Outline_answer.window | Outline_answer.window_right f o v})
    (area : {a : Zone.areas | Iarray.length a = w.height && cells_are a ground w.row w.height})
    (own_area : {a : Zone.areas | Iarray.length a = v.height && cells_are a own v.row v.height}) :
    {p : parts | made r s ground own p && p.w === w && p.own === v} =
  ghost_ (whole_files_def s; Outline_answer.window_right_def g o w; Outline_answer.window_right_def f o v);
  let a = map g o s.a w in let b = map g o s.b w in let c = map g o s.c w in
  (* Only the outline is read from this map, for which any raster serves. *)
  let shown = map f o s.a v in
  let at_form = form_at s in
  let (form @ total) (p : place) : {x : Zone.code | x = at_form p} =
    let k = look f o s.a v shown p in
    ghost_ (form_at_def s p; code_of_def f o s.a p; Zone.meaning_def (belongs f o p.r p.c) (value_of s.a p);
      Zone.meaning_def (belongs f o p.r p.c) (landform s p));
    if k = 15 then 15 else begin let x = landform_of s p in if 1 <= x && x <= 13 then x else 14 end in
  let forms : {z : Zone.rows | Iarray.length z = v.height && rows_are z at_form v.row v.col v.width v.height} = rows at_form
    form v.row v.col v.width v.height in
  let at_column = column_next s in let at_row = row_next s in
  let (next_column @ total) (i : int) : {x : Zone.pixel_area | x = at_column i} = column_of s f g i in
  let (next_row @ total) (i : int) : {x : Zone.pixel_area | x = at_row i} = row_of s f g i in
  let columns = cells at_column next_column w.col w.width in let lines = cells at_row next_row w.row w.height in
  let at_relief = relief_at s in
  let (under @ total) (p : place) : {x : Zone.code | x = at_relief p} =
    let k = look g o s.a w a p in
    ghost_ (relief_at_def s p; code_of_def g o s.a p; Zone.meaning_def (belongs g o p.r p.c) (value_of s.a p);
      Zone.meaning_def (belongs g o p.r p.c) (landform_under s p));
    if k = 15 then 15 else begin
      let j = listed at_column next_column w.col columns p.c - 1 in let i = listed at_row next_row w.row lines p.r - 1 in
      ghost_ (landform_under_def s p; column_next_def s p.c; row_next_def s p.r);
      let x = if 0 <= i && 0 <= j then landform_of s { r = i; c = j } else 14 in if 1 <= x && x <= 13 then x else 14
    end in
  let relief : {z : Zone.rows | Iarray.length z = w.height && rows_are z at_relief w.row w.col w.width w.height} = rows
    at_relief under w.row w.col w.width w.height in
  let side (d : Terrain_spec.side) : {z : Zone.rows | Iarray.length z = w.height
      && rows_are z (side_at s d r.tie) w.row w.col w.width w.height} =
    let at = side_at s d r.tie in
    let (value @ total) (p : place) : {x : Zone.code | x = at p} =
      let l = under p in let x = look g o s.a w a p in let y = look g o s.b w b p in let z = look g o s.c w c p in
      ghost_ (side_at_def s d r.tie p; relief_at_def s p; Zone.meaning_def (belongs g o p.r p.c) (landform_under s p));
      Terrain_zone.code_of d r.tie (l <> 15) l x y z in
    rows at value w.row w.col w.width w.height in
  let plains = side Plains in let slopes = side Slopes in
  let m : Terrain_zone.maps = { forms; forms_ground = counted s.number own v.row v.height own_area; relief; a; b; c;
    ground = counted s.number ground w.row w.height area } in
  let p = { w; own = v; m; plains; slopes } in
  ghost_ (made_def r s ground own p); p

(* {1 Pixels that a map does not reach} *)

(* A pixel of the land cover, in the window [w] of the outline, whose landform the map does not have. [z] tells which pixels are
   in the outline. *)
let find_unreached (s : source) (g : {g : grid | g === grid s}) (f : {f : grid | f === own_grid s})
    (o : {o : region | o === region s})
    (w : {w : Outline_answer.window | Outline_answer.window_right g o w}) (z : {z : Zone.rows | map_of g o s.a w z}) :
    {a : place option | match a with None -> (let at = unreached s in some at = false) | Some q -> (unreached s) q} =
  let at = unreached s in
  ghost_ (Outline_answer.window_right_def g o w);
  let at_column = column_next s in let at_row = row_next s in
  let (next_column @ total) (i : int) : {x : Zone.pixel_area | x = at_column i} = column_of s f g i in
  let (next_row @ total) (i : int) : {x : Zone.pixel_area | x = at_row i} = row_of s f g i in
  let columns = cells at_column next_column w.col w.width in let lines = cells at_row next_row w.row w.height in
  let (value @ total) (q : place) : {b : bool | b = at q} =
    ghost_ (unreached_def s q; code_of_def g o s.a q; Zone.meaning_def (belongs g o q.r q.c) (value_of s.a q));
    match s.landforms with
    | Raster _ -> false
    | Map _ ->
      let r = listed at_row next_row w.row lines q.r in let c = listed at_column next_column w.col columns q.c in
      (r < 1 || c < 1 || unmapped s { r = r - 1; c = c - 1 }) && look g o s.a w z q <> 15 in
  let a = find at value w.row w.height w.col w.width in
  ghost_ (match a with
    | Some _ -> ()
    | None ->
      let (no @ total) (q : place) : {u : unit | at q = false} =
        unreached_def s q; out_def w.row w.height w.col w.width q.r q.c;
        if at q then begin
          (if out w.row w.height w.col w.width q.r q.c then beyond g o w q.r q.c else ());
          rows_have at w.row w.height w.col w.width (q.r - w.row) (q.c - w.col)
        end else () in
      there_is_none at no);
  a

let find_own_unreached (s : source) (f : {f : grid | f === own_grid s}) (o : {o : region | o === region s})
    (v : {v : Outline_answer.window | Outline_answer.window_right f o v}) (z : {z : Zone.rows | map_of f o s.a v z}) :
    {a : place option | match a with None -> (let at = own_unreached s in some at = false) | Some p -> (own_unreached s) p} =
  let at = own_unreached s in
  ghost_ (Outline_answer.window_right_def f o v);
  let (value @ total) (p : place) : {b : bool | b = at p} =
    ghost_ (own_unreached_def s p; code_of_def f o s.a p; Zone.meaning_def (belongs f o p.r p.c) (value_of s.a p));
    unmapped s p && look f o s.a v z p <> 15 in
  let a = find at value v.row v.height v.col v.width in
  ghost_ (match a with
    | Some _ -> ()
    | None ->
      let (no @ total) (p : place) : {u : unit | at p = false} =
        own_unreached_def s p; out_def v.row v.height v.col v.width p.r p.c;
        if at p then begin
          (if out v.row v.height v.col v.width p.r p.c then beyond f o v p.r p.c else ());
          rows_have at v.row v.height v.col v.width (p.r - v.row) (p.c - v.col)
        end else () in
      there_is_none at no);
  a

(* {1 All of it} *)

(* What is wrong with the input, before any pixel is looked at. *)
let checked (r : Terrain_spec.rule) (c : Terrain_spec.centres) (s : source) :
    {a : refusal option | match a with
      | None -> accepted c s
      | Some x -> right r c s (Refused x) && (match x with Numbers | Years | Grids | Bytes | Centres -> true | _ -> false)} =
  ghost_ (accepted_def c s; right_def r c s (Refused Numbers); right_def r c s (Refused Years); right_def r c s (Refused Grids);
          right_def r c s (Refused Bytes); right_def r c s (Refused Centres));
  if not (numbers s) then Some Numbers
  else if not (in_order s) then Some Years
  else if not (one_grid s) then Some Grids
  else if not (whole_files s) then Some Bytes
  else if not (Terrain_labels.check_centres c) then Some Centres
  else None

(* The figures of accepted input, or one of the reasons that are left, with any area for each row. *)
let[@def] outcome (r : Terrain_spec.rule) (c : Terrain_spec.centres) (s : source) (ground : (int -> int) @ total)
    (own : (int -> int) @ total) (a : answer) =
  match a with
  | Figures x -> figures_right r c s ground own x
  | Refused Large -> not (small s ground own)
  | Refused Unseen -> not (seen s ground own)
  | Refused (Unreached q) -> (unreached s) q
  | Refused (Own_unreached p) -> (own_unreached s) p
  | _ -> false

(* [area] and [own_area] are the areas of the rows of the smallest windows. *)
let figures (r : Terrain_spec.rule) (c : Terrain_spec.centres) (s : {s : source | accepted c s}) (ground : (int -> int) @ total)
    (own : (int -> int) @ total) (w : {w : Outline_answer.window | Outline_answer.window_right (grid s) (region s) w})
    (v : {v : Outline_answer.window | Outline_answer.window_right (own_grid s) (region s) v})
    (area : {a : Zone.areas | Iarray.length a = w.height && cells_are a ground w.row w.height})
    (own_area : {a : Zone.areas | Iarray.length a = v.height && cells_are a own v.row v.height}) :
    {a : answer | outcome r c s ground own a} =
  let refuse (x : {x : refusal | outcome r c s ground own (Refused x)}) : {a : answer | outcome r c s ground own a} = Refused x in
  let g = grid s in let f = own_grid s in let o = region s in
  ghost_ (accepted_def c s; whole_files_def s; Outline_answer.window_right_def g o w; Outline_answer.window_right_def f o v;
    outcome_def r c s ground own (Refused Large); outcome_def r c s ground own (Refused Unseen));
  match find_unreached s g f o w (map g o s.a w), find_own_unreached s f o v (map f o s.a v) with
  | Some q, _ -> ghost_ (outcome_def r c s ground own (Refused (Unreached q))); refuse (Unreached q)
  | None, Some q -> ghost_ (outcome_def r c s ground own (Refused (Own_unreached q))); refuse (Own_unreached q)
  | None, None ->
    let p = fill r s ground own g f o w v area own_area in let m = p.m in
    ghost_ (made_def r s ground own p; all_agree r s ground own p; sizes_sum r s ground own p area own_area;
      seen_def s ground own; reached_def s);
    let size_ = (Terrain_labels.measure m.relief area).all in
    let own_size_ = (Terrain_labels.measure m.forms own_area).all in
    let x = Terrain_labels.labels_from r c m size_ p.plains p.slopes in
    ghost_ (Terrain_labels.right_def r c m size_ x; Terrain_labels.accepted_def c m;
      Terrain_labels.small_def m.forms m.forms_ground; Terrain_labels.small_def m.relief m.ground;
      form_sum r s ground own p 0; form_area_def s own 15; small_def s ground own);
    if 0 < size_ && own_size_ <= 0 then refuse Unseen
    else if x.status = 0 && size_ <= Terrain_labels.most_ground () && own_size_ <= Terrain_labels.most_ground () then begin
      let y = { terrain = x.terrain; plains = x.plains; slopes = x.slopes } in
      ghost_ (terrain_is r c s ground own p x.terrain;
        side_is r s ground own p Plains c.of_plains c.with_plains size_ x.terrain.label x.terrain.safe x.plains_zone x.plains;
        side_is r s ground own p Slopes c.of_slopes c.with_slopes size_ x.terrain.label x.terrain.safe x.slopes_zone x.slopes;
        figures_right_def r c s ground own y; outcome_def r c s ground own (Figures y));
      Figures y
    end else refuse Large

(* No pixel of the watershed is in a row with 1, when the rows of both windows have 0. *)
let (covers @ total) (s : source) (w : {w : Outline_answer.window | Outline_answer.window_right (grid s) (region s) w})
    (v : {w : Outline_answer.window | Outline_answer.window_right (own_grid s) (region s) w}) (lack : (int -> int) @ total)
    (own_lack : (int -> int) @ total) (has : ((r : {r : int | w.row <= r && r < w.row + w.height}) ->
      {u : unit | lack r = 0}) @ total)
    (own_has : ((r : {r : int | v.row <= r && r < v.row + v.height}) -> {u : unit | own_lack r = 0}) @ total) :
    {u : unit | everywhere (relief_at s) lack 15 = 0 && everywhere (form_at s) own_lack 15 = 0} =
  let relief = relief_at s in let form = form_at s in
  let (outside @ total) (r : int) (c : {c : int | out w.row w.height w.col w.width r c}) : {u : unit | relief { r; c } = 15} =
    covers_outside s w Plains Lowest r c in
  let (own_outside @ total) (r : int) (c : {c : int | out v.row v.height v.col v.width r c}) : {u : unit | form { r; c } = 15} =
    forms_outside s v r c in
  window_lacks_none relief lack w.row w.height w.col w.width has outside;
  window_lacks_none form own_lack v.row v.height v.col v.width own_has own_outside

(* The lists have an area for each row of the smallest windows, or why not. *)
let without_ground (r : Terrain_spec.rule) (c : Terrain_spec.centres) (s : source)
    (w : {w : Outline_answer.window | Outline_answer.right (grid s) (region s) (Outline w)})
    (v : {v : Outline_answer.window | Outline_answer.right (own_grid s) (region s) (Outline v)}) :
    {a : refusal option | match a with
      | None -> grounded s | Some x -> right r c s (Refused x) && (match x with Ground _ | Own_ground _ -> true | _ -> false)} =
  ghost_ (let g = grid s in let f = own_grid s in let o = region s in Outline_answer.right_def g o (Outline w);
  bare_def g o s.ground w; right_def r c s (Refused (Ground w));
    Outline_answer.right_def f o (Outline v); bare_def f o s.own_ground v; right_def r c s (Refused (Own_ground v));
    Outline_answer.window_right_def g o w; Outline_answer.window_right_def f o v);
  if not (has_ground s.ground w.row w.height) then Some (Ground w)
  else if not (has_ground s.own_ground v.row v.height) then Some (Own_ground v)
  else begin
    ghost_ (
      let x = lacks s.ground in let y = lacks s.own_ground in
      let (has @ total) (i : {i : int | w.row <= i && i < w.row + w.height}) : {u : unit | x i = 0} =
        row_has_ground s.ground w.row w.height (i - w.row) in
      let (own_has @ total) (i : {i : int | v.row <= i && i < v.row + v.height}) : {u : unit | y i = 0} =
        row_has_ground s.own_ground v.row v.height (i - v.row) in
      covers s w v x y has own_has; grounded_def s; all_have_ground_def (relief_at s) s.ground;
      all_have_ground_def (form_at s) s.own_ground);
    None
  end

let labels (r : Terrain_spec.rule) (c : Terrain_spec.centres) (s : source) : {a : answer | right r c s a} =
  let refuse (x : {x : refusal | right r c s (Refused x)}) : {a : answer | right r c s a} = Refused x in
  match checked r c s with
  | Some x -> refuse x
  | None ->
    let g = grid s in let f = own_grid s in let o = region s in
    let found = Outline_kernel.outline g o in let own = Outline_kernel.outline f o in
    match found, own with
    | Outline w, Outline v ->
      ghost_ (Outline_answer.right_def g o found; Outline_answer.right_def f o own; Outline_answer.window_right_def g o w;
        Outline_answer.window_right_def f o v);
      (match without_ground r c s w v with
       | Some x -> refuse x
       | None ->
         let at = ground_at s.ground in let own_at = ground_at s.own_ground in
         let a = figures r c s at own_at w v (part_of_ground s.ground w.row w.height)
           (part_of_ground s.own_ground v.row v.height) in
         ghost_ (outcome_def r c s at own_at a; right_def r c s a); a)
    | Outline _, _ -> ghost_ (shows_def f o own; right_def r c s (Refused (Own_outline own))); refuse (Own_outline own)
    | _ -> ghost_ (shows_def g o found; right_def r c s (Refused (Outline found))); refuse (Outline found)
