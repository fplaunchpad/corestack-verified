(* [read] of question_spec.ml takes a line exactly when [is_question] of plain.ml holds, and each number of the question is the one at the
   place that is said here. The numbers from place [i] on are [rest_at l i]. *)
open Bigint
open Rule_spec
open Question_spec
open Plain

let[@def] rec rest_at (l : t list) (i : t) : t list = if i <= 0Z then l else match l with [] -> [] | _ :: r -> rest_at r (i - 1Z)
let rec (amount_up @ total) (l : t list) : {u : unit | 0Z <= amount l && length l = amount l} = amount_def l; length_def l; match l with [] -> () | _ :: r -> amount_up r
let rec (step @ total) (l : t list) (i : {i : t | 0Z <= i}) :
    {u : unit | match rest_at l i with [] -> amount l <= i && rest_at l (i + 1Z) === [] && number_at l i = 0Z | v :: r -> i < amount l && number_at l i = v && rest_at l (i + 1Z) === r} =
  rest_at_def l i; rest_at_def l (i + 1Z); number_at_def l i; amount_def l; amount_up l;
  match l with [] -> () | _ :: r -> amount_up r; if i = 0Z then rest_at_def r 0Z else step r (i - 1Z)
let (start @ total) (l : t list) : {u : unit | rest_at l 0Z === l} = rest_at_def l 0Z
let rec (amount_rest @ total) (l : t list) (i : {i : t | 0Z <= i && i <= amount l}) : {u : unit | amount (rest_at l i) = amount l - i} =
  rest_at_def l i; amount_def l; match l with [] -> () | _ :: r -> amount_up r; if i = 0Z then () else amount_rest r (i - 1Z)

let[@def] some_at (l : t list) (i : t) : bool = match rest_at l i with [] -> false | _ -> true
(* A number stands in front of place [i] and none from there on. *)
let rec (ends @ total) (l : t list) (i : {i : t | 1Z <= i && rest_at l i === [] && some_at l (i - 1Z)}) : {u : unit | amount l = i} =
  rest_at_def l i; rest_at_def l (i - 1Z); amount_def l; some_at_def l (i - 1Z);
  match l with [] -> () | _ :: r -> some_at_def r (i - 2Z); if i = 1Z then begin rest_at_def r 0Z; amount_def [] end else ends r (i - 1Z)

(* {1 Windows} *)

let[@def] rec how_many (w : window list) : t = match w with [] -> 0Z | _ :: rest -> 1Z + how_many rest
let rec (how_many_up @ total) (w : window list) : {u : unit | 0Z <= how_many w} = how_many_def w; match w with [] -> () | _ :: rest -> how_many_up rest
(* The numbers from place [i] on are those of the windows, five for each. *)
let[@def] rec spelled (l : t list) (i : t) (w : window list) : bool =
  match w with
  | [] -> true
  | w :: rest ->
    number_at l i = w.dry && number_at l (i + 1Z) = w.scanty && number_at l (i + 2Z) = w.spi && number_at l (i + 3Z) = w.vci && number_at l (i + 4Z) = w.mai && spelled l (i + 5Z) rest

let rec (windows_here @ total) (l : t list) (i : {i : t | 0Z <= i && i <= amount l}) (n : {n : t | 0Z <= n}) :
    {u : unit | match windows_of n (rest_at l i) with Windows w -> amount l = i + 5Z * n && how_many w = n && spelled l i w | Unfit -> amount l <> i + 5Z * n} =
  let r = rest_at l i in windows_of_def n r; amount_rest l i; amount_def r; step l i;
  if n = 0Z then begin how_many_def []; spelled_def l i []; match r with [] -> () | _ :: s -> amount_up s end
  else begin
    step l (i + 1Z); step l (i + 2Z); step l (i + 3Z); step l (i + 4Z);
    match r with
    | _ :: _ :: _ :: _ :: _ :: rest ->
      windows_here l (i + 5Z) (n - 1Z);
      (match windows_of (n - 1Z) rest, windows_of n r with Windows _, Windows w -> how_many_def w; spelled_def l i w | _ -> ())
    | _ -> ()
  end
[@@decreases n]

(* {1 A line} *)

let[@def] mark_of (e : empty) : t = match e with Missing -> 0Z | Filled -> 1Z
let[@def] limits_mark (e : limits) : t = match e with Script -> 0Z | Manual -> 1Z
let[@def] index_mark (e : index) : t = match e with Vci -> 1Z | Mai -> 2Z | Spi -> 3Z

let[@def] stands (l : t list) (q : question) : bool @ ghost = ghost_ (
  let v (i : t) = number_at l i in
  match q with
  | Weeks (onset, crop, empty, n, labels) -> v 0Z = 1Z && v 1Z = onset && v 2Z = crop && v 3Z = mark_of empty && v 4Z = n && amount l = n + 5Z && n = amount labels && rest_at l 5Z === labels
  | Index (index, limits, empty, n, values) ->
    v 0Z = 2Z && v 1Z = index_mark index && v 2Z = limits_mark limits && v 3Z = mark_of empty && v 4Z = n && amount l = n + 5Z && n = amount values && rest_at l 5Z === values
  | Marks (n, marks) -> v 0Z = 3Z && v 1Z = n && amount l = n + 2Z && n = amount marks && rest_at l 2Z === marks
  | Area No_percent -> v 0Z = 4Z && v 1Z = 0Z
  | Area (Percent (p, q)) -> v 0Z = 4Z && v 1Z = 1Z && v 2Z = p && v 3Z = q
  | Season (s, n) ->
    v 0Z = 5Z && v 1Z = s.onset && v 2Z = s.crop && v 3Z = s.sown && v 4Z = s.usual && v 5Z = s.least && v 6Z = s.top && v 7Z = n
    && how_many s.windows = n && spelled l 8Z s.windows
  | Named c -> v 0Z = 6Z && v 1Z = c.cls && v 2Z = c.is_dry && v 3Z = c.is_scanty && v 4Z = c.is_low && v 5Z = c.of_vci && v 6Z = c.of_mai && v 7Z = c.of_sown)

let (read_stands @ total) (l : t list) : {u : unit | match read l with None -> not (is_question l) | Some q -> is_question l && stands l q} =
  let q = read l in
  read_def l; is_question_def l; start l; amount_def l; amount_up l;
  step l 0Z; step l 1Z; step l 2Z; step l 3Z; step l 4Z; step l 5Z; step l 6Z; step l 7Z; step l 8Z;
  match l with
  | [] -> ()
  | kind :: r ->
    amount_def r; amount_up r;
    (if 2Z <= amount l then begin amount_rest l 2Z; amount_up (rest_at l 2Z) end else ());
    (if 5Z <= amount l then begin amount_rest l 5Z; amount_up (rest_at l 5Z) end else ());
    (if 8Z <= amount l then begin amount_rest l 8Z; amount_up (rest_at l 8Z); if 0Z <= number_at l 7Z then windows_here l 8Z (number_at l 7Z) else () end else ());
    choice_def (number_at l 3Z); choice_def (number_at l 2Z); empty_of_def (number_at l 3Z); limits_of_def (number_at l 2Z); index_of_def (number_at l 1Z);
    mark_of_def Missing; mark_of_def Filled; limits_mark_def Script; limits_mark_def Manual; index_mark_def Vci; index_mark_def Mai; index_mark_def Spi;
    (match q with None -> () | Some q -> stands_def l q)
