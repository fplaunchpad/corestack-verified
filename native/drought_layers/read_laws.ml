(* [read] of question_spec.ml takes a line exactly when [is_question] of plain.ml holds, and then the question has what stands at the places that plain.ml
   says. The numbers from place [i] on are [rest_at l i]. *)
open Bigint
open Figure_spec
open Geometry_spec
open Map_spec
open Question_spec
open Plain

(* {1 Lists by their places} *)

let[@def] rec rest_at (l : t list) (i : t) : t list = if i <= 0Z then l else match l with [] -> [] | _ :: r -> rest_at r (i - 1Z)
let rec (amount_up @ total) (l : t list) : {u : unit | 0Z <= amount l && length l = amount l} = amount_def l; length_def l; match l with [] -> () | _ :: r -> amount_up r
let rec (step @ total) (l : t list) (i : {i : t | 0Z <= i}) :
    {u : unit | match rest_at l i with [] -> amount l <= i && rest_at l (i + 1Z) === [] && number_at l i = 0Z | v :: r -> i < amount l && number_at l i = v && rest_at l (i + 1Z) === r} =
  rest_at_def l i; rest_at_def l (i + 1Z); number_at_def l i; amount_def l; amount_up l;
  match l with [] -> () | _ :: r -> amount_up r; if i = 0Z then rest_at_def r 0Z else step r (i - 1Z)
let (start @ total) (l : t list) : {u : unit | rest_at l 0Z === l} = rest_at_def l 0Z
let rec (amount_rest @ total) (l : t list) (i : {i : t | 0Z <= i && i <= amount l}) : {u : unit | amount (rest_at l i) = amount l - i} =
  rest_at_def l i; amount_def l; match l with [] -> () | _ :: r -> amount_up r; if i = 0Z then () else amount_rest r (i - 1Z)
type place = {i : t | 0Z <= i}

(* {1 Outlines} *)

let rec (corners_read @ total) (l : t list) (p : {p : t | 0Z <= p && p <= amount l}) (n : t) :
    {u : unit | match corners_of n (rest_at l p) with
      | Corners (r, left) -> 0Z <= n && p + 2Z * n <= amount l && r === corners_from l p n && left === rest_at l (p + 2Z * n)
      | No_corners -> n < 0Z || amount l < p + 2Z * n} =
  corners_of_def n (rest_at l p); corners_from_def l p n; step l p; step l (p + 1Z); corner_at_def l p;
  if n <= 0Z then () else if p + 2Z <= amount l then corners_read l (p + 2Z) (n - 1Z) else begin amount_rest l p; amount_def (rest_at l p) end
[@@decreases if n < 0Z then 0Z else n]
let rec (rings_read @ total) (l : t list) (p : {p : t | 0Z <= p && p <= amount l}) (n : t) :
    {u : unit | match rings_of n (rest_at l p) with
      | Rings (r, left) -> rings_fit l p n && r === rings_from l p n && left === rest_at l (rings_end l p n) && p <= rings_end l p n && rings_end l p n <= amount l
      | No_rings -> not (rings_fit l p n)} =
  rings_of_def n (rest_at l p); rings_from_def l p n; rings_end_def l p n; rings_fit_def l p n; step l p; ring_end_def l p;
  if n <= 0Z || amount l <= p then () else begin let k = number_at l p in corners_read l (p + 1Z) k; if 0Z <= k && ring_end l p <= amount l then rings_read l (ring_end l p) (n - 1Z) else () end
[@@decreases if n < 0Z then 0Z else n]
let rec (parts_read @ total) (l : t list) (p : {p : t | 0Z <= p && p <= amount l}) (n : t) :
    {u : unit | match parts_of n (rest_at l p) with
      | Parts (r, left) -> parts_fit l p n && r === parts_from l p n && left === rest_at l (parts_end l p n) && p <= parts_end l p n && parts_end l p n <= amount l
      | No_parts -> not (parts_fit l p n)} =
  parts_of_def n (rest_at l p); parts_from_def l p n; parts_end_def l p n; parts_fit_def l p n; step l p;
  if n <= 0Z || amount l <= p then () else begin let k = number_at l p in rings_read l (p + 1Z) k; if rings_fit l (p + 1Z) k then parts_read l (rings_end l (p + 1Z) k) (n - 1Z) else () end
[@@decreases if n < 0Z then 0Z else n]
let rec (outlines_read @ total) (l : t list) (p : {p : t | 0Z <= p && p <= amount l}) (n : t) :
    {u : unit | match outlines_of n (rest_at l p) with
      | Outlines (r, left) -> outlines_fit l p n && r === outlines_from l p n && left === rest_at l (outlines_end l p n) && p <= outlines_end l p n && outlines_end l p n <= amount l
      | No_outlines -> not (outlines_fit l p n)} =
  outlines_of_def n (rest_at l p); outlines_from_def l p n; outlines_end_def l p n; outlines_fit_def l p n; step l p;
  if n <= 0Z || amount l <= p then () else begin let k = number_at l p in parts_read l (p + 1Z) k; if parts_fit l (p + 1Z) k then outlines_read l (parts_end l (p + 1Z) k) (n - 1Z) else () end
[@@decreases if n < 0Z then 0Z else n]
(* Nothing is left exactly at the end. *)
let (at_end @ total) (l : t list) (p : {p : t | 0Z <= p && p <= amount l}) : {u : unit | (match rest_at l p with [] -> true | _ -> false) === (p = amount l)} = amount_rest l p; amount_def (rest_at l p); match rest_at l p with [] -> () | _ :: r -> amount_up r

(* {1 Members, fractions, numbers and tiles} *)

let[@def transparent] width (two : bool) : t = if two then 6Z else 4Z
let rec (members_read @ total) (l : t list) (two : bool) (p : {p : t | 0Z <= p && p <= amount l}) (n : t) :
    {u : unit | match members_of two n (rest_at l p) with
      | Members m -> 0Z <= n && amount l = p + width two * n && marks_fit l (width two) p n && m === members_from l (width two) p n
      | No_members -> n < 0Z || amount l <> p + width two * n || not (marks_fit l (width two) p n)} =
  let r = rest_at l p in let w = width two in
  members_of_def two n r; members_from_def l w p n; marks_fit_def l w p n; at_end l p; step l p; step l (p + 1Z); step l (p + 2Z); step l (p + 3Z); step l (p + 4Z); step l (p + 5Z);
  mark_fits_def l (p + 2Z); mark_fits_def l (p + 4Z); mark_at_def l (p + 2Z); mark_at_def l (p + 4Z); value_of_def (number_at l (p + 2Z)) (number_at l (p + 3Z)); value_of_def (number_at l (p + 4Z)) (number_at l (p + 5Z));
  if n <= 0Z then () else if p + w <= amount l then members_read l two (p + w) (n - 1Z) else ()
[@@decreases if n < 0Z then 0Z else n]
let rec (fractions_read @ total) (l : t list) (p : {p : t | 0Z <= p && p <= amount l}) (n : t) :
    {u : unit | match fractions_of n (rest_at l p) with
      | Fractions f -> 0Z <= n && amount l = p + 3Z * n && fractions_fit l p n && f === fractions_from l p n
      | No_fractions -> n < 0Z || amount l <> p + 3Z * n || not (fractions_fit l p n)} =
  fractions_of_def n (rest_at l p); fractions_from_def l p n; fractions_fit_def l p n; at_end l p; step l p; step l (p + 1Z); step l (p + 2Z);
  if n <= 0Z then () else if p + 3Z <= amount l then fractions_read l (p + 3Z) (n - 1Z) else ()
[@@decreases if n < 0Z then 0Z else n]
let rec (numbers_read @ total) (l : t list) (p : {p : t | 0Z <= p && p <= amount l}) (n : t) :
    {u : unit | match numbers_of n (rest_at l p) with
      | Numbers (r, left) -> 0Z <= n && p + n <= amount l && r === numbers_from l p n && length r = n && left === rest_at l (p + n)
      | No_numbers -> n < 0Z || amount l < p + n} =
  numbers_of_def n (rest_at l p); numbers_from_def l p n; step l p; length_def [];
  if n <= 0Z then () else if p < amount l then begin numbers_read l (p + 1Z) (n - 1Z); length_def (numbers_from l p n) end else ()
[@@decreases if n < 0Z then 0Z else n]
let rec (tiles_read @ total) (l : t list) (p : {p : t | 0Z <= p && p <= amount l}) (n : t) :
    {u : unit | match tiles_of n (rest_at l p) with Read k -> tiles_fit l p n && k === tiles_from l p n | No_tiles -> not (tiles_fit l p n)} =
  tiles_of_def n (rest_at l p); tiles_from_def l p n; tiles_fit_def l p n; at_end l p; step l p; step l (p + 1Z); step l (p + 2Z); step l (p + 3Z); step l (p + 4Z); tile_end_def l p;
  if n <= 0Z then ()
  else if p + 5Z <= amount l && 0Z <= number_at l (p + 3Z) && 0Z <= number_at l (p + 4Z) then begin
    let k = number_at l (p + 3Z) * number_at l (p + 4Z) in
    let _ : {u : unit | 0Z <= k} = () in
    numbers_read l (p + 5Z) k; if tile_end l p <= amount l then tiles_read l (tile_end l p) (n - 1Z) else ()
  end else ()
[@@decreases if n < 0Z then 0Z else n]

(* {1 A line} *)

let[@def] figure_mark (f : figure) : t = match f with Mean -> 1Z | Ratio -> 2Z | Median -> 3Z
let[@def] turn_mark (f : turn) : t = match f with Nearest -> 0Z | Down -> 1Z | Up -> 2Z
let[@def] stands (l : t list) (q : question) : bool @ ghost = ghost_ (
  let v (i : t) = number_at l i in
  match q with
  | Areas o -> v 0Z = 1Z && o === outlines_from l 2Z (v 1Z) && 0Z <= v 1Z
  | Pixels (claim, g, o) ->
    v 0Z = 2Z && (match claim with Each -> v 1Z = 0Z | Last -> v 1Z = 1Z) && g === { side = v 2Z; x0 = v 3Z; y0 = v 4Z; down = v 5Z; across = v 6Z } && o === outlines_from l 8Z (v 7Z) && 0Z <= v 7Z
  | Figures (figure, turn, times, groups, m) ->
    v 0Z = 3Z && v 1Z = figure_mark figure && v 2Z = turn_mark turn && v 3Z = times && v 4Z = groups && m === members_from l (width_of l) 6Z (v 5Z) && 0Z <= v 5Z
  | Stored (half, kind, scale, limit, f) ->
    v 0Z = 4Z && (match half with Even -> v 1Z = 0Z | Upward -> v 1Z = 1Z) && (match kind with Int16 -> v 2Z = 0Z | Uint16 -> v 2Z = 1Z) && v 3Z = scale
    && (match limit with No_limit -> v 4Z = 0Z | Below (a, b) -> v 4Z = 1Z && v 5Z = a && v 6Z = b | Upto (a, b) -> v 4Z = 2Z && v 5Z = a && v 6Z = b) && f === fractions_from l 8Z (v 7Z) && 0Z <= v 7Z
    && 1Z <= v 6Z && fractions_fit l 8Z (v 7Z)
  | Mask (g, reach, o) -> v 0Z = 5Z && g === { side = v 1Z; x0 = v 2Z; y0 = v 3Z; down = 0Z; across = 0Z } && v 4Z = reach && o === parts_from l 6Z (v 5Z)
  | Tiles (p, mask, k) ->
    v 0Z = 6Z && p === { size = v 1Z; rows_ = v 2Z; cols_ = v 3Z; row0 = v 4Z; col0 = v 5Z; gap = v 6Z } && mask === numbers_from l 8Z (v 7Z) && length mask = v 7Z && k === tiles_from l (9Z + v 7Z) (v (8Z + v 7Z)))

let (read_stands @ total) (l : t list) : {u : unit | match read l with None -> not (is_question l) | Some q -> is_question l && stands l q} =
  let q = read l in
  read_def l; is_question_def l; start l; amount_def l; amount_up l; width_of_def l;
  step l 0Z; step l 1Z; step l 2Z; step l 3Z; step l 4Z; step l 5Z; step l 6Z; step l 7Z; step l 8Z;
  match l with
  | [] -> ()
  | kind :: _ ->
    let n = amount l in
    (if kind = 1Z && 2Z <= n then begin outlines_read l 2Z (number_at l 1Z); if outlines_fit l 2Z (number_at l 1Z) then begin outlines_fit_def l 2Z (number_at l 1Z); at_end l (outlines_end l 2Z (number_at l 1Z)) end else () end
     else if kind = 2Z && 8Z <= n then begin outlines_read l 8Z (number_at l 7Z); if outlines_fit l 8Z (number_at l 7Z) then begin outlines_fit_def l 8Z (number_at l 7Z); at_end l (outlines_end l 8Z (number_at l 7Z)) end else () end
     else if kind = 3Z && 6Z <= n then members_read l (number_at l 1Z = 2Z) 6Z (number_at l 5Z)
     else if kind = 4Z && 8Z <= n then fractions_read l 8Z (number_at l 7Z)
     else if kind = 5Z && 6Z <= n then begin parts_read l 6Z (number_at l 5Z); if parts_fit l 6Z (number_at l 5Z) then at_end l (parts_end l 6Z (number_at l 5Z)) else () end
     else if kind = 6Z && 8Z <= n then begin
       let m = number_at l 7Z in numbers_read l 8Z m; if 0Z <= m && 8Z + m <= n then begin step l (8Z + m); if 9Z + m <= n then tiles_read l (9Z + m) (number_at l (8Z + m)) else () end else () end
     else ());
    figure_mark_def Mean; figure_mark_def Ratio; figure_mark_def Median; turn_mark_def Nearest; turn_mark_def Down; turn_mark_def Up;
    (match q with None -> () | Some q -> stands_def l q)
