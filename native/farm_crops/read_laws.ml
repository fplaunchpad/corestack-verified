(* [read] of question_spec.ml takes a line exactly when [is_question] of plain.ml holds, and then the question has what stands at the places that plain.ml
   says. The numbers from place [i] on are [rest_at l i]. *)
open Bigint
open Land_spec
open Crop_spec
open Question_spec
open Plain

(* {1 Lists by their places} *)

let[@def] rec rest_at (l : t list) (i : t) : t list = if i <= 0Z then l else match l with [] -> [] | _ :: r -> rest_at r (i - 1Z)
let rec (amount_up @ total) (l : t list) : {u : unit | 0Z <= amount l} = amount_def l; match l with [] -> () | _ :: r -> amount_up r
let rec (step @ total) (l : t list) (i : {i : t | 0Z <= i}) :
    {u : unit | match rest_at l i with [] -> amount l <= i && rest_at l (i + 1Z) === [] && number_at l i = 0Z | v :: r -> i < amount l && number_at l i = v && rest_at l (i + 1Z) === r} =
  rest_at_def l i; rest_at_def l (i + 1Z); number_at_def l i; amount_def l; amount_up l;
  match l with [] -> () | _ :: r -> amount_up r; if i = 0Z then rest_at_def r 0Z else step r (i - 1Z)
let (start @ total) (l : t list) : {u : unit | rest_at l 0Z === l} = rest_at_def l 0Z
let rec (amount_rest @ total) (l : t list) (i : {i : t | 0Z <= i && i <= amount l}) : {u : unit | amount (rest_at l i) = amount l - i} =
  rest_at_def l i; amount_def l; match l with [] -> () | _ :: r -> amount_up r; if i = 0Z then () else amount_rest r (i - 1Z)
type place = {i : t | 0Z <= i}

(* {1 Watersheds} *)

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
let rec (sheds_read @ total) (l : t list) (p : {p : t | 0Z <= p && p <= amount l}) (n : t) :
    {u : unit | match sheds_of n (rest_at l p) with
      | Sheds (r, left) -> sheds_fit l p n && r === sheds_from l p n && left === rest_at l (sheds_end l p n) && p <= sheds_end l p n && sheds_end l p n <= amount l
      | No_sheds -> not (sheds_fit l p n)} =
  sheds_of_def n (rest_at l p); sheds_from_def l p n; sheds_end_def l p n; sheds_fit_def l p n; step l p;
  if n <= 0Z || amount l <= p then () else begin let k = number_at l p in parts_read l (p + 1Z) k; if parts_fit l (p + 1Z) k then sheds_read l (parts_end l (p + 1Z) k) (n - 1Z) else () end
[@@decreases if n < 0Z then 0Z else n]
(* Nothing is left exactly at the end. *)
let (at_end @ total) (l : t list) (p : {p : t | 0Z <= p && p <= amount l}) : {u : unit | (match rest_at l p with [] -> true | _ -> false) === (p = amount l)} = amount_rest l p; amount_def (rest_at l p); match rest_at l p with [] -> () | _ :: r -> amount_up r

(* {1 Records and predictions} *)

let[@def] shape_at (l : t list) (p : t) : shape = { farm = number_at l p; inside = number_at l (p + 1Z); seen = number_at l (p + 2Z); sure = number_at l (p + 3Z); area = number_at l (p + 4Z) }
let[@def] rec shapes_from (l : t list) (p : t) (n : t) : shape list = if n < 1Z then [] else shape_at l p :: shapes_from l (p + 5Z) (n - 1Z)
[@@decreases if n < 0Z then 0Z else n]
let rec (shapes_read @ total) (l : t list) (p : {p : t | 0Z <= p && p <= amount l}) (n : t) :
    {u : unit | match shapes_of n (rest_at l p) with Shapes r -> 0Z <= n && amount l = p + 5Z * n && r === shapes_from l p n | No_shapes -> n < 0Z || amount l <> p + 5Z * n} =
  shapes_of_def n (rest_at l p); shapes_from_def l p n; shape_at_def l p; at_end l p; step l p; step l (p + 1Z); step l (p + 2Z); step l (p + 3Z); step l (p + 4Z);
  if n <= 0Z then () else if p + 5Z <= amount l then shapes_read l (p + 5Z) (n - 1Z) else ()
[@@decreases if n < 0Z then 0Z else n]
let[@def] prediction_at (l : t list) (p : t) : prediction =
  { field = number_at l p; from = number_at l (p + 1Z); upto = number_at l (p + 2Z); c1 = number_at l (p + 3Z); c2 = number_at l (p + 4Z); c3 = number_at l (p + 5Z);
    s1 = number_at l (p + 6Z); s2 = number_at l (p + 7Z); s3 = number_at l (p + 8Z) }
let[@def] rec predictions_from (l : t list) (p : t) (n : t) : prediction list = if n < 1Z then [] else prediction_at l p :: predictions_from l (p + 9Z) (n - 1Z)
[@@decreases if n < 0Z then 0Z else n]
let rec (predictions_read @ total) (l : t list) (p : {p : t | 0Z <= p && p <= amount l}) (n : t) :
    {u : unit | match predictions_of n (rest_at l p) with Predictions r -> 0Z <= n && amount l = p + 9Z * n && r === predictions_from l p n | No_predictions -> n < 0Z || amount l <> p + 9Z * n} =
  predictions_of_def n (rest_at l p); predictions_from_def l p n; prediction_at_def l p; at_end l p;
  step l p; step l (p + 1Z); step l (p + 2Z); step l (p + 3Z); step l (p + 4Z); step l (p + 5Z); step l (p + 6Z); step l (p + 7Z); step l (p + 8Z);
  if n <= 0Z then () else if p + 9Z <= amount l then predictions_read l (p + 9Z) (n - 1Z) else ()
[@@decreases if n < 0Z then 0Z else n]

(* {1 A line} *)

let[@def] stands (l : t list) (q : question) : bool @ ghost = ghost_ (
  let v (i : t) = number_at l i in
  match q with
  | Points (width, o, p) ->
    v 0Z = 2Z && v 1Z = width && 0Z <= v 2Z && sheds_fit l 3Z (v 2Z) && o === sheds_from l 3Z (v 2Z) && 3Z <= points_place l && 0Z <= points_count l && amount l = points_place l + 1Z + 2Z * points_count l
    && p === corners_from l (points_place l + 1Z) (points_count l)
  | Farms (cut, drop, r) -> v 0Z = 3Z && cut === (v 1Z = 1Z) && drop === (v 2Z = 0Z) && 0Z <= v 3Z && amount l = 4Z + 5Z * v 3Z && r === shapes_from l 4Z (v 3Z)
  | Year (start, stop, shift) -> v 0Z = 4Z && v 1Z = start && v 2Z = stop && v 3Z = shift
  | Crops (shift, first, r) -> v 0Z = 5Z && v 1Z = shift && (match first with Long -> v 2Z = 0Z | Sure -> v 2Z = 1Z) && 0Z <= v 3Z && amount l = 4Z + 9Z * v 3Z && r === predictions_from l 4Z (v 3Z)
  | Series (first, last) -> v 0Z = 6Z && v 1Z = first && v 2Z = last)

let (read_stands @ total) (l : t list) : {u : unit | match read l with None -> not (is_question l) | Some q -> is_question l && stands l q} =
  let q = read l in
  read_def l; is_question_def l; start l; amount_def l; amount_up l; points_place_def l; points_count_def l;
  step l 0Z; step l 1Z; step l 2Z; step l 3Z; (if 3Z <= amount l then at_end l 3Z else ()); (if 4Z <= amount l then at_end l 4Z else ());
  match l with
  | [] -> ()
  | section :: _ ->
    let n = amount l in
    (if section = 2Z && 3Z <= n then begin
       let w = number_at l 2Z in sheds_read l 3Z w; sheds_fit_def l 3Z w;
       if sheds_fit l 3Z w then begin let p = points_place l in step l p; let k = number_at l p in if p < n then begin corners_read l (p + 1Z) k; if 0Z <= k && p + 1Z + 2Z * k <= n then at_end l (p + 1Z + 2Z * k) else () end else () end else () end
     else if section = 3Z && 4Z <= n then shapes_read l 4Z (number_at l 3Z)
     else if section = 5Z && 4Z <= n then predictions_read l 4Z (number_at l 3Z)
     else ());
    (match q with None -> () | Some q -> stands_def l q)
