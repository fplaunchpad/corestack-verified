(* Why an input is refused: section 5, one place at a time. Every reason has a name and the place
   where it holds. An accepted input has none ([no_fault]), and for a refused one [find_fault] gives
   one. So an input is accepted exactly when it breaks no condition anywhere. Bodies and watersheds
   are numbered as in the rule, years, pixels and entries from 0. *)
open Values
open Water_spec
open Water_valid
open Water_laws
open Water_accept
open Water_second

type crop_kind = One_kharif | One_other | Two | Three
type layer_kind = Published | Share of season

let[@def] crop_of (i : input) (k : crop_kind) : table =
  match k with
  | One_kharif -> i.cropped.only_kharif | One_other -> i.cropped.only_other
  | Two -> i.cropped.double | Three -> i.cropped.triple

let[@def] layer_of (l : layer) (k : layer_kind) : table =
  match k with Published -> l.area | Share Kharif -> l.k | Share Rabi -> l.kr | Share Zaid -> l.krz

type fault =
  | Years | Watersheds | Arguments
  | List_length of int  (* the body *)
  | Entry of int * int  (* body and entry *)
  | Twice of int * int * int  (* body and two entries *)
  | Crop_years of crop_kind
  | Crop_line of crop_kind * int  (* the year *)
  | Crop_area of crop_kind * int * int  (* year and watershed *)
  | Columns  (* the tables of the pixels, or the extents and total areas of a layer *)
  | Class_years
  | Class_line of int  (* the year *)
  | Pixel of int
  | Holder of int  (* the pixel *)
  | No_pixel of int  (* the body *)
  | Too_much_land
  | Split_layer
  | Layer_years of layer_kind
  | Layer_line of layer_kind * int  (* the year *)
  | Extent_range of int  (* the body *)
  | Whole_range of int
  | Layer_range of layer_kind * int * int  (* year and body *)
  | Order of int * int  (* year and body *)
  | Difference of int * int

let[@def] rec all_land (a : int iarray) (k : int) : number =
  if 0 < k then Bigint.add (Bigint.of_int (item a (k - 1))) (all_land a (k - 1)) else 0Z
[@@decreases let k : int = k in if 0 < k then k else 0]

(* The extents of the bodies up to [b]. *)
let[@def] rec all_extents (i : input) (b : int) : number =
  if 0 < b then
    let e = body_again i b Extent in
    if more e 0Z then Bigint.add e (all_extents i (b - 1)) else all_extents i (b - 1)
  else 0Z
[@@decreases let b : int = b in if 0 < b then b else 0]

let[@def transparent] a_body (i : input) (b : int) = 1 <= b && b <= Iarray.length i.lists
let[@def transparent] a_year (i : input) (y : int) = 0 <= y && y < i.years

let[@def] line_length (t : table) (y : int) (n : int) =
  match line t y with None -> false | Some l -> Iarray.length l = n

let[@def] common_fault (i : input) (f : fault) =
  match f with
  | Years -> i.years < 1 || 100 < i.years
  | Watersheds -> i.watersheds < 1
  | Arguments ->
    i.gaps < 0 || 1 < i.gaps || i.split < 0 || 1 < i.split || i.base < 0 || 1 < i.base || i.bare < 0 || 1 < i.bare
  | List_length b -> a_body i b
    && (match list_of i b with None -> false | Some l -> Iarray.length l = 0 || 100 < Iarray.length l)
  | Entry (b, e) -> a_body i b
    && (match list_of i b with None -> false
        | Some l -> 0 <= e && e < Iarray.length l && (item l e < 0 || i.watersheds < item l e))
  | Twice (b, e, d) -> a_body i b
    && (match list_of i b with None -> false
        | Some l -> 0 <= e && e < d && d < Iarray.length l && item l e = item l d && item l e <> 0)
  | Crop_years k -> Iarray.length (crop_of i k) <> i.years
  | Crop_line (k, y) -> a_year i y && not (line_length (crop_of i k) y i.watersheds)
  | Crop_area (k, y, w) -> a_year i y && 1 <= w && w <= i.watersheds
    && (let v = cell (crop_of i k) y (w - 1) in v < -1 || (0 < v && v < 10_000) || 100_000_000_000_000 < v)
  | _ -> false

let[@def] pixel_fault (i : input) (x : pixels) (f : fault) =
  let n = Iarray.length x.body in
  match f with
  | Columns -> Iarray.length x.ground <> n || Iarray.length x.holder <> n
  | Class_years -> Iarray.length x.classes <> i.years
  | Class_line y -> a_year i y && not (line_length x.classes y n)
  | Pixel p -> 0 <= p && p < n
    && (item x.ground p < 10_000 || 2_000_000_000 < item x.ground p || item x.body p < 1
        || Iarray.length i.lists < item x.body p || item x.holder p < 0 || i.watersheds < item x.holder p)
  | Holder p -> 0 <= p && p < n && item x.holder p <> 0
    && (match list_of i (item x.body p) with
        | None -> true
        | Some l -> not (more (entries l (item x.holder p) (Iarray.length l)) 0Z))
  | No_pixel b -> a_body i b
    && (let r = tally i.years x b Everywhere (Area (Kharif, 0)) n in not (more (Bigint.add r.seen r.unseen) 0Z))
  | Too_much_land -> more (all_land x.ground n) 100_000_000_000_000Z
  | _ -> false

let[@def] layer_fault (i : input) (l : layer) (f : fault) =
  let n = Iarray.length i.lists in
  match f with
  | Split_layer -> i.split = 1
  | Columns -> Iarray.length l.given <> n || Iarray.length l.whole <> n
  | Layer_years k -> Iarray.length (layer_of l k) <> i.years
  | Layer_line (k, y) -> a_year i y && not (line_length (layer_of l k) y n)
  | Extent_range b -> a_body i b && (item l.given (b - 1) < -1 || 100_000_000_000_000 < item l.given (b - 1))
  | Whole_range b -> a_body i b && (item l.whole (b - 1) < -1 || 100_000_000_000_000 < item l.whole (b - 1))
  | Layer_range (k, y, b) -> a_year i y && a_body i b
    && (let v = cell (layer_of l k) y (b - 1) in
        v < -1 || (match k with Published -> 100_000_000_000_000 | Share _ -> 1_000_000) < v)
  | Order (y, b) -> a_year i y && a_body i b
    && 0 <= cell l.k y (b - 1) && 0 <= cell l.kr y (b - 1) && 0 <= cell l.krz y (b - 1)
    && (cell l.k y (b - 1) < cell l.kr y (b - 1) || cell l.kr y (b - 1) < cell l.krz y (b - 1))
  | Difference (y, b) -> a_year i y && a_body i b
    && 0 <= cell l.k y (b - 1) && 0 <= cell l.kr y (b - 1) && 0 <= cell l.krz y (b - 1)
    && 0 < item l.given (b - 1) && 0 <= cell l.area y (b - 1)
    && (let d = Bigint.mul 1_000_000Z (Bigint.sub (body_again i b (Area (Kharif, y))) (Bigint.of_int (cell l.area y (b - 1)))) in
        let most = Bigint.of_int (1_000_000 + item l.given (b - 1)) in
        more d most || more (Bigint.sub 0Z most) d)
  | Too_much_land -> more (all_extents i n) 100_000_000_000_000Z
  | _ -> false

(* Reason [f] to refuse the input holds. *)
let[@def] at_fault (i : input) (f : fault) =
  common_fault i f || (match i.source with Pixels x -> pixel_fault i x f | Layer l -> layer_fault i l f)

(* {2 An accepted input has none} *)

let rec (all_land_is @ total) (a : int iarray) (k : count) : {u : unit | all_land a k === whole_area a k} =
  all_land_def a k; whole_area_def a k;
  if k = 0 then () else all_land_is a (k - 1)
[@@decreases let k : int = k in k]

let rec (all_extents_is @ total) (i : {i : input | 0 <= i.years}) (l : {l : layer | i.source === Layer l}) (b : count) :
    {u : unit | all_extents i b === extents i.years l b} =
  all_extents_def i b; extents_def i.years l b;
  if b = 0 then () else begin
    all_extents_is i l (b - 1); layer_is i l b Extent; layer_total_def i.years l b Extent; extent_is i.years l b;
    extent_sign i.years l b
  end
[@@decreases let b : int = b in b]

let (crop_table_of @ total) (i : {i : input | good_common i}) (k : crop_kind) : {u : unit | crop_table i (crop_of i k)} =
  good_common_def i; good_crops_def i; crop_of_def i k

let (layer_table_of @ total) (i : input) (l : {l : layer | good_layer i l}) (k : layer_kind) :
    {u : unit | layer_table i (layer_of l k) (match k with Published -> 100_000_000_000_000 | Share _ -> 1_000_000)} =
  good_layer_def i l; layer_of_def l k

let (no_common_fault @ total) (i : {i : input | accepted i}) (f : fault) : {u : unit | not (common_fault i f)} =
  common_fault_def i f; arguments_ok i; accepted_def i;
  match f with
  | List_length b -> if a_body i b then (let _ = list_ok i b in ()) else ()
  | Entry (b, e) ->
    if a_body i b then begin
      let l = list_ok i b in
      if 0 <= e && e < Iarray.length l then at l 0 i.watersheds (Iarray.length l) e else ()
    end else ()
  | Twice (b, e, d) ->
    if a_body i b then begin
      let l = list_ok i b in
      if 0 <= e && e < d && d < Iarray.length l && item l e = item l d then no_repeat l (Iarray.length l) d e else ()
    end else ()
  | Crop_years k -> let t = crop_of i k in crop_table_of i k; crop_table_def i t; shape_def t i.years i.watersheds
  | Crop_line (k, y) ->
    let t = crop_of i k in
    crop_table_of i k; crop_table_def i t; shape_def t i.years i.watersheds; line_length_def t y i.watersheds;
    if a_year i y then (let _ = line_there t i.watersheds i.years y in ()) else ()
  | Crop_area (k, y, w) ->
    crop_table_of i k; if a_year i y && 1 <= w && w <= i.watersheds then table_ok i (crop_of i k) w y else ()
  | _ -> ()

let (no_pixel_fault @ total) (i : {i : input | accepted i}) (x : {x : pixels | i.source === Pixels x}) (f : fault) :
    {u : unit | not (pixel_fault i x f)} =
  let k : count = Iarray.length x.body in
  pixel_fault_def i x f; arguments_ok i; accepted_def i; good_pixels_def i x; size_def x;
  full_def x.ground (size x) 10_000 2_000_000_000; full_def x.holder (size x) 0 i.watersheds;
  shape_def x.classes i.years (size x);
  match f with
  | Class_line y ->
    line_length_def x.classes y k; if a_year i y then (let _ = tables_ok i x y in ()) else ()
  | Pixel p -> if 0 <= p && p < k then pixel_ok i x p else ()
  | Holder p ->
    if 0 <= p && p < k && item x.holder p <> 0 then begin
      pixel_ok i x p;
      match list_of i (item x.body p) with None -> () | Some l -> entries_are l (item x.holder p) (Iarray.length l)
    end else ()
  | No_pixel b -> if a_body i b then begin all_have i x 1 b; tally_unseen i.years x b Kharif 0 k end else ()
  | Too_much_land -> all_land_is x.ground k
  | _ -> ()

let (no_layer_fault @ total) (i : {i : input | accepted i}) (l : {l : layer | i.source === Layer l}) (f : fault) :
    {u : unit | not (layer_fault i l f)} =
  let n = Iarray.length i.lists in
  layer_fault_def i l f; arguments_ok i; accepted_def i; good_layer_def i l;
  full_def l.given n (-1) 100_000_000_000_000; full_def l.whole n (-1) 100_000_000_000_000;
  match f with
  | Layer_years k ->
    let high = match k with Published -> 100_000_000_000_000 | Share _ -> 1_000_000 in
    let t = layer_of l k in layer_table_of i l k; layer_table_def i t high; shape_def t i.years n
  | Layer_line (k, y) ->
    let high = match k with Published -> 100_000_000_000_000 | Share _ -> 1_000_000 in
    let t = layer_of l k in
    layer_table_of i l k; layer_table_def i t high; shape_def t i.years n; line_length_def t y n;
    if a_year i y then (let _ = line_there t n i.years y in ()) else ()
  | Extent_range b -> if a_body i b then at l.given (-1) 100_000_000_000_000 n (b - 1) else ()
  | Whole_range b -> if a_body i b then at l.whole (-1) 100_000_000_000_000 n (b - 1) else ()
  | Layer_range (k, y, b) ->
    let high = match k with Published -> 100_000_000_000_000 | Share _ -> 1_000_000 in
    layer_table_of i l k; if a_year i y && a_body i b then cell_ok i (layer_of l k) high b y else ()
  | Order (y, b) -> if a_year i y && a_body i b then layer_ok i l b y else ()
  | Difference (y, b) ->
    if a_year i y && a_body i b then begin
      layer_ok i l b y; body_at i l n b; year_at i l b i.years y; good_year_def i l b y; three_shares_def l b y;
      layer_is i l b (Area (Kharif, y)); layer_extent_def i.years l b; big_def l.area y (b - 1);
      let v = layer_total i.years l b (Area (Kharif, y)) in let a = big l.area y (b - 1) in
      close_def (layer_extent i.years l b) v a; distance_def v a
    end else ()
  | Too_much_land -> all_extents_is i l n
  | _ -> ()

(* An accepted input breaks no condition of section 5 anywhere. *)
let (no_fault @ total) (i : {i : input | accepted i}) (f : fault) : {u : unit | not (at_fault i f)} =
  at_fault_def i f; no_common_fault i f;
  match i.source with Pixels x -> no_pixel_fault i x f | Layer l -> no_layer_fault i l f

(* {2 A refused input has one}  And this finds it. *)

let rec (bad_item @ total) (a : int iarray) (low : int) (high : int) (k : {k : int | not (within a low high k)}) :
    {j : int | 0 <= j && j < k && (item a j < low || high < item a j)} =
  ghost_ (within_def a low high k);
  if low <= get a (k - 1) && get a (k - 1) <= high then bad_item a low high (k - 1) else k - 1
[@@decreases let k : int = k in if 0 < k then k else 0]

let rec (bad_line @ total) (t : table) (n : int) (k : {k : int | not (lines t n k)}) :
    {y : int | 0 <= y && y < k && not (line_length t y n)} =
  ghost_ (lines_def t n k; line_length_def t (k - 1) n);
  if line_length t (k - 1) n then bad_line t n (k - 1) else k - 1
[@@decreases let k : int = k in if 0 < k then k else 0]

let rec (bad_number @ total) (t : table) (n : int) (low : int) (high : int)
    (k : {k : int | lines t n k && not (lines_within t low high k)}) :
    {q : int * int | (let (y, j) = q in 0 <= y && y < k && 0 <= j && j < n && (cell t y j < low || high < cell t y j))} =
  ghost_ (lines_def t n k; lines_within_def t low high k);
  match line t (k - 1) with
  | None -> unreachable_ ()
  | Some l ->
    if within l low high (Iarray.length l) then bad_number t n low high (k - 1)
    else begin
      let j = bad_item l low high (Iarray.length l) in
      ghost_ (in_line t (k - 1) j l); (k - 1, j)
    end
[@@decreases let k : int = k in if 0 < k then k else 0]

let rec (bad_land @ total) (l : int iarray) (k : {k : int | not (crop_line l k)}) :
    {j : int | 0 <= j && j < k && not (crop_area (item l j))} =
  ghost_ (crop_line_def l k);
  if crop_area (get l (k - 1)) then bad_land l (k - 1) else k - 1
[@@decreases let k : int = k in if 0 < k then k else 0]

let rec (bad_crop @ total) (t : table) (n : int) (k : {k : int | lines t n k && not (crop_lines t k)}) :
    {q : int * int | (let (y, j) = q in 0 <= y && y < k && 0 <= j && j < n && not (crop_area (cell t y j)))} =
  ghost_ (lines_def t n k; crop_lines_def t k);
  match line t (k - 1) with
  | None -> unreachable_ ()
  | Some l ->
    if crop_line l (Iarray.length l) then bad_crop t n (k - 1)
    else begin
      let j = bad_land l (Iarray.length l) in
      ghost_ (in_line t (k - 1) j l); (k - 1, j)
    end
[@@decreases let k : int = k in if 0 < k then k else 0]

let rec (repeated @ total) (l : int iarray) (m : {m : int | not (once l m)}) :
    {q : int * int | (let (e, d) = q in 0 <= e && e < d && d < m && item l e = item l d && item l e <> 0)} =
  ghost_ (once_def l m);
  if get l (m - 1) <> 0 && listed l (get l (m - 1)) (m - 1) then (entry l (get l (m - 1)) (m - 1), m - 1)
  else repeated l (m - 1)
[@@decreases let m : int = m in if 0 < m then m else 0]

let rec (bad_list @ total) (i : input) (b : {b : int | not (good_lists i b) && b <= Iarray.length i.lists}) :
    {f : fault | common_fault i f} =
  ghost_ (good_lists_def i b; list_of_def i b);
  match list_of i b with
  | None -> unreachable_ ()
  | Some l ->
    ghost_ (good_list_def l i.watersheds);
    let m = Iarray.length l in
    if m = 0 || 100 < m then begin let f = List_length b in ghost_ (common_fault_def i f); f end
    else if not (within l 0 i.watersheds m) then begin
      let f = Entry (b, bad_item l 0 i.watersheds m) in ghost_ (common_fault_def i f); f
    end else if not (once l m) then begin
      let (e, d) = repeated l m in let f = Twice (b, e, d) in ghost_ (common_fault_def i f); f
    end else bad_list i (b - 1)
[@@decreases let b : int = b in if 0 < b then b else 0]

let (bad_table @ total) (i : input) (k : {k : crop_kind | not (crop_table i (crop_of i k))}) : {f : fault | common_fault i f} =
  let t = crop_of i k in
  ghost_ (crop_table_def i t; shape_def t i.years i.watersheds);
  if Iarray.length t <> i.years then begin let f = Crop_years k in ghost_ (common_fault_def i f); f end
  else if not (lines t i.watersheds i.years) then begin
    let f = Crop_line (k, bad_line t i.watersheds i.years) in ghost_ (common_fault_def i f); f
  end else begin
    let (y, j) = bad_crop t i.watersheds i.years in
    let f = Crop_area (k, y, j + 1) in
    ghost_ (crop_area_def (cell t y j); common_fault_def i f); f
  end

let (find_common @ total) (i : {i : input | not (good_common i)}) : {f : fault | common_fault i f} =
  ghost_ (good_common_def i; good_crops_def i; zero_or_one_def i.gaps; zero_or_one_def i.split; zero_or_one_def i.base;
          zero_or_one_def i.bare; common_fault_def i Years; common_fault_def i Watersheds; common_fault_def i Arguments;
          crop_of_def i One_kharif; crop_of_def i One_other; crop_of_def i Two; crop_of_def i Three);
  if i.years < 1 || 100 < i.years then Years
  else if i.watersheds < 1 then Watersheds
  else if common_fault i Arguments then Arguments
  else if not (good_lists i (Iarray.length i.lists)) then bad_list i (Iarray.length i.lists)
  else if not (crop_table i i.cropped.only_kharif) then bad_table i One_kharif
  else if not (crop_table i i.cropped.only_other) then bad_table i One_other
  else if not (crop_table i i.cropped.double) then bad_table i Two
  else bad_table i Three

let rec (bad_holder @ total) (i : input) (x : pixels) (k : {k : int | not (holders_listed i x k) && k <= Iarray.length x.body}) :
    {p : int | pixel_fault i x (Holder p)} =
  ghost_ (holders_listed_def i x k; pixel_fault_def i x (Holder (k - 1));
          match list_of i (item x.body (k - 1)) with None -> ()
          | Some l -> entries_are l (item x.holder (k - 1)) (Iarray.length l));
  if 0 < k && pixel_fault i x (Holder (k - 1)) then k - 1 else bad_holder i x (k - 1)
[@@decreases let k : int = k in if 0 < k then k else 0]

let rec (empty_body @ total) (i : input) (x : pixels) (b : {b : int | 1 <= b && not (all_have_pixels i x b)}) :
    {c : int | a_body i c && not (some i.years x c Exists (size x))} =
  ghost_ (all_have_pixels_def i x b);
  if some i.years x b Exists (size x) then empty_body i x (b + 1) else b
[@@decreases let b : int = b in let n : int = Iarray.length i.lists in if b <= n then n + 1 - b else 0]

let (find_pixel @ total) (i : {i : input | good_common i && not (accepted i)}) (x : {x : pixels | i.source === Pixels x}) :
    {f : fault | pixel_fault i x f} =
  let n : count = Iarray.length x.body in
  ghost_ (accepted_def i; good_common_def i; good_pixels_def i x; size_def x; full_def x.ground n 10_000 2_000_000_000;
          full_def x.body n 1 (Iarray.length i.lists); full_def x.holder n 0 i.watersheds; shape_def x.classes i.years n;
          pixel_fault_def i x Columns; pixel_fault_def i x Class_years; pixel_fault_def i x Too_much_land; all_land_is x.ground n);
  if Iarray.length x.ground <> n || Iarray.length x.holder <> n then Columns
  else if Iarray.length x.classes <> i.years then Class_years
  else if not (lines x.classes n i.years) then begin
    let f = Class_line (bad_line x.classes n i.years) in ghost_ (pixel_fault_def i x f); f
  end else if not (within x.ground 10_000 2_000_000_000 n) then begin
    let f = Pixel (bad_item x.ground 10_000 2_000_000_000 n) in ghost_ (pixel_fault_def i x f); f
  end else if not (within x.body 1 (Iarray.length i.lists) n) then begin
    let f = Pixel (bad_item x.body 1 (Iarray.length i.lists) n) in ghost_ (pixel_fault_def i x f); f
  end else if not (within x.holder 0 i.watersheds n) then begin
    let f = Pixel (bad_item x.holder 0 i.watersheds n) in ghost_ (pixel_fault_def i x f); f
  end else if not (holders_listed i x n) then Holder (bad_holder i x n)
  else if more (whole_area x.ground n) 100_000_000_000_000Z then Too_much_land
  else begin
    let b = empty_body i x 1 in
    let f = No_pixel b in
    ghost_ (pixel_fault_def i x f; tally_unseen i.years x b Kharif 0 n); f
  end

let (bad_layer_table @ total) (i : input) (l : layer)
    (k : {k : layer_kind | not (layer_table i (layer_of l k) (match k with Published -> 100_000_000_000_000 | Share _ -> 1_000_000))}) :
    {f : fault | layer_fault i l f} =
  let t = layer_of l k in let n = Iarray.length i.lists in
  let high = match k with Published -> 100_000_000_000_000 | Share _ -> 1_000_000 in
  ghost_ (layer_table_def i t high; shape_def t i.years n);
  if Iarray.length t <> i.years then begin let f = Layer_years k in ghost_ (layer_fault_def i l f); f end
  else if not (lines t n i.years) then begin
    let f = Layer_line (k, bad_line t n i.years) in ghost_ (layer_fault_def i l f); f
  end else begin
    let (y, j) = bad_number t n (-1) high i.years in
    let f = Layer_range (k, y, j + 1) in ghost_ (layer_fault_def i l f); f
  end

let rec (bad_year @ total) (i : input) (l : layer) (b : int) (n : {n : int | not (good_years i l b n)}) :
    {y : int | 0 <= y && y < n && not (good_year i l b y)} =
  ghost_ (good_years_def i l b n);
  if good_year i l b (n - 1) then bad_year i l b (n - 1) else n - 1
[@@decreases let n : int = n in if 0 < n then n else 0]

let rec (bad_body @ total) (i : input) (l : layer) (b : {b : int | not (good_bodies i l b)}) :
    {c : int | 1 <= c && c <= b && not (good_years i l c i.years)} =
  ghost_ (good_bodies_def i l b);
  if good_years i l b i.years then bad_body i l (b - 1) else b
[@@decreases let b : int = b in if 0 < b then b else 0]

let (find_layer @ total) (i : {i : input | good_common i && not (accepted i)}) (l : {l : layer | i.source === Layer l}) :
    {f : fault | layer_fault i l f} =
  let n = Iarray.length i.lists in
  ghost_ (accepted_def i; good_common_def i; zero_or_one_def i.split; good_layer_def i l;
          full_def l.given n (-1) 100_000_000_000_000; full_def l.whole n (-1) 100_000_000_000_000;
          layer_fault_def i l Split_layer; layer_fault_def i l Columns; layer_fault_def i l Too_much_land; all_extents_is i l n;
          layer_of_def l Published; layer_of_def l (Share Kharif); layer_of_def l (Share Rabi); layer_of_def l (Share Zaid));
  if i.split = 1 then Split_layer
  else if Iarray.length l.given <> n || Iarray.length l.whole <> n then Columns
  else if not (within l.given (-1) 100_000_000_000_000 n) then begin
    let f = Extent_range (1 + bad_item l.given (-1) 100_000_000_000_000 n) in ghost_ (layer_fault_def i l f); f
  end else if not (within l.whole (-1) 100_000_000_000_000 n) then begin
    let f = Whole_range (1 + bad_item l.whole (-1) 100_000_000_000_000 n) in ghost_ (layer_fault_def i l f); f
  end else if not (layer_table i l.area 100_000_000_000_000) then bad_layer_table i l Published
  else if not (layer_table i l.k 1_000_000) then bad_layer_table i l (Share Kharif)
  else if not (layer_table i l.kr 1_000_000) then bad_layer_table i l (Share Rabi)
  else if not (layer_table i l.krz 1_000_000) then bad_layer_table i l (Share Zaid)
  else if good_bodies i l n then Too_much_land
  else begin
    let b = bad_body i l n in let y = bad_year i l b i.years in
    ghost_ (cell_ok i l.area 100_000_000_000_000 b y; cell_ok i l.k 1_000_000 b y; cell_ok i l.kr 1_000_000 b y;
            cell_ok i l.krz 1_000_000 b y; at l.given (-1) 100_000_000_000_000 n (b - 1);
            good_year_def i l b y; three_shares_def l b y; layer_fault_def i l (Order (y, b)); layer_fault_def i l (Difference (y, b));
            layer_is i l b (Area (Kharif, y)); layer_extent_def i.years l b; big_def l.area y (b - 1);
            let v = layer_total i.years l b (Area (Kharif, y)) in let a = big l.area y (b - 1) in
            close_def (layer_extent i.years l b) v a; distance_def v a);
    if layer_fault i l (Order (y, b)) then Order (y, b) else Difference (y, b)
  end

(* A refused input breaks a condition of section 5, and this names one with its place. *)
let (find_fault @ total) (i : {i : input | not (accepted i)}) : {f : fault | at_fault i f} =
  if not (good_common i) then begin let f = find_common i in ghost_ (at_fault_def i f); f end
  else match i.source with
    | Pixels x -> let f = find_pixel i x in ghost_ (at_fault_def i f); f
    | Layer l -> let f = find_layer i l in ghost_ (at_fault_def i f); f
