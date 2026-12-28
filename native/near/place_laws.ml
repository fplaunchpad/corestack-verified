(* [read] of question_spec.ml takes the numbers from where plain_places.ml says that they stand, and takes a line exactly when
   [is_question] holds. The numbers from place [i] on are [rest_at l i]. *)
open Bigint
open Shape_spec
open Rule_spec
open Question_spec
open Plain_shapes
open Plain_places

let[@def] rec rest_at (l : t list) (i : t) : t list = if i <= 0Z then l else match l with [] -> [] | _ :: r -> rest_at r (i - 1Z)
let rec (step @ total) (l : t list) (i : {i : t | 0Z <= i}) :
    {u : unit | match rest_at l i with [] -> item l i === None && rest_at l (i + 1Z) === [] | v :: r -> item l i === Some v && rest_at l (i + 1Z) === r} =
  rest_at_def l i; rest_at_def l (i + 1Z); item_def l i; match l with [] -> () | _ :: r -> if i = 0Z then rest_at_def r 0Z else step r (i - 1Z)
let rec (no_more @ total) (l : t list) (i : {i : t | 0Z <= i && item l i === None}) (j : {j : t | i <= j}) : {u : unit | item l j === None} =
  item_def l i; item_def l j; match l with [] -> () | _ :: r -> no_more r (i - 1Z) (j - 1Z)

(* {1 Numbers and pairs of numbers} *)

let rec (numbers_here @ total) (l : t list) (i : {i : t | 0Z <= i}) (n : {n : t | 0Z <= n}) (j : t) :
    {u : unit | match numbers n (rest_at l i) with Read (k, m) -> after_numbers l i n = i + n && rest_at l (i + n) === m && numbers_at l i n k j | Unfit -> after_numbers l i n = -1Z} =
  let r = rest_at l i in numbers_def n r; after_numbers_def l i n; step l i; there_def (item l (i + n - 1Z));
  if n = 0Z then begin numbers_at_def l i n [] j; item_def ([] : t list) j end
  else match r with
    | [] -> no_more l i (i + n - 1Z)
    | v :: rest ->
      numbers_here l (i + 1Z) (n - 1Z) (j - 1Z); after_numbers_def l (i + 1Z) (n - 1Z); there_def (item l (i + 1Z + (n - 1Z) - 1Z));
      (match numbers (n - 1Z) rest with
       | Read (k, _) -> numbers_at_def l i n (v :: k) j; numbers_at_def l (i + 1Z) (n - 1Z) k (j - 1Z); item_def (v :: k) j; item_def k (if j <= 0Z then j - 1Z else -1Z); number_at_def l (i + j) v; (match item k (j - 1Z) with Some w -> number_at_def l (i + 1Z + (j - 1Z)) w; number_at_def l (i + j) w | None -> ())
       | Unfit -> ())
[@@decreases n]
let rec (points_here @ total) (l : t list) (i : {i : t | 0Z <= i}) (n : {n : t | 0Z <= n}) (j : t) :
    {u : unit | match points n (rest_at l i) with
      | Read (k, m) -> after_numbers l i (2Z * n) = i + 2Z * n && rest_at l (i + 2Z * n) === m
        && (match item k j with Some c -> 0Z <= j && j < n && number_at l (i + 2Z * j) c.x && number_at l (i + 1Z + 2Z * j) c.y | None -> j < 0Z || n <= j)
      | Unfit -> after_numbers l i (2Z * n) = -1Z} =
  let r = rest_at l i in points_def n r; after_numbers_def l i (2Z * n); step l i; step l (i + 1Z); there_def (item l (i + 2Z * n - 1Z));
  if n = 0Z then item_def ([] : corner list) j
  else match r with
    | [] -> no_more l i (i + 2Z * n - 1Z)
    | x :: s ->
      (match s with
       | [] -> no_more l (i + 1Z) (i + 2Z * n - 1Z)
       | y :: rest ->
         points_here l (i + 2Z) (n - 1Z) (j - 1Z); after_numbers_def l (i + 2Z) (2Z * (n - 1Z)); there_def (item l (i + 2Z + 2Z * (n - 1Z) - 1Z));
         (match points (n - 1Z) rest with
          | Read (k, _) -> item_def ({ x; y } :: k) j; item_def k (if j <= 0Z then j - 1Z else -1Z); number_at_def l i x; number_at_def l (i + 1Z) y
          | Unfit -> ()))
[@@decreases n]
let rec (pixels_here @ total) (l : t list) (i : {i : t | 0Z <= i}) (n : {n : t | 0Z <= n}) (j : t) :
    {u : unit | match pixels n (rest_at l i) with
      | Read (k, m) -> after_numbers l i (2Z * n) = i + 2Z * n && rest_at l (i + 2Z * n) === m
        && (match item k j with Some c -> 0Z <= j && j < n && number_at l (i + 2Z * j) c.row && number_at l (i + 1Z + 2Z * j) c.col | None -> j < 0Z || n <= j)
      | Unfit -> after_numbers l i (2Z * n) = -1Z} =
  let r = rest_at l i in pixels_def n r; after_numbers_def l i (2Z * n); step l i; step l (i + 1Z); there_def (item l (i + 2Z * n - 1Z));
  if n = 0Z then item_def ([] : pixel list) j
  else match r with
    | [] -> no_more l i (i + 2Z * n - 1Z)
    | row :: s ->
      (match s with
       | [] -> no_more l (i + 1Z) (i + 2Z * n - 1Z)
       | col :: rest ->
         pixels_here l (i + 2Z) (n - 1Z) (j - 1Z); after_numbers_def l (i + 2Z) (2Z * (n - 1Z)); there_def (item l (i + 2Z + 2Z * (n - 1Z) - 1Z));
         (match pixels (n - 1Z) rest with
          | Read (k, _) -> item_def ({ row; col } :: k) j; item_def k (if j <= 0Z then j - 1Z else -1Z); number_at_def l i row; number_at_def l (i + 1Z) col
          | Unfit -> ()))
[@@decreases n]
let (run_here @ total) (l : t list) (i : {i : t | 0Z <= i}) (j : t) :
    {u : unit | match a_run (rest_at l i) with Read (v, m) -> 0Z <= after_run l i && rest_at l (after_run l i) === m && run_at l i v j | Unfit -> after_run l i = -1Z} =
  let r = rest_at l i in a_run_def r; step l i; after_run_def l i; count_at_def l i;
  match r with
  | [] -> after_numbers_def l (i + 1Z) (-2Z)
  | n :: rest ->
    if 0Z <= n then begin
      points_here l (i + 1Z) n j;
      match points n rest with
      | Read (v, _) -> run_at_def l i v j; in_count_def l i j (there (item v j)); there_def (item v j)
      | Unfit -> () end
    else after_numbers_def l (i + 1Z) (-2Z)

(* {1 Parts, outlines and bodies}  First for a number of things that is given, and then behind their count. *)

let rec (runs_here_lost @ total) (l : t list) (n : t) : {u : unit | after_runs l (-1Z) n = -1Z} =
  after_runs_def l (-1Z) n; item_def l (-1Z); count_at_def l (-1Z); after_run_def l (-1Z); after_numbers_def l 0Z (-2Z);
  if n <= 0Z then () else runs_here_lost l (n - 1Z)
[@@decreases if n < 0Z then 0Z else n]
let rec (runs_here @ total) (l : t list) (i : {i : t | 0Z <= i}) (n : {n : t | 0Z <= n}) (k : t) (j : t) :
    {u : unit | match some_runs n (rest_at l i) with
      | Read (s, m) -> 0Z <= after_runs l i n && rest_at l (after_runs l i n) === m
        && (match item s k with Some v -> 0Z <= k && k < n && run_at l (after_runs l i k) v j | None -> k < 0Z || n <= k)
      | Unfit -> after_runs l i n = -1Z} =
  some_runs_def n (rest_at l i); after_runs_def l i n; after_runs_def l i k;
  if n = 0Z then item_def ([] : run list) k
  else begin
    run_here l i j;
    match a_run (rest_at l i) with
    | Read (v, m) ->
      runs_here l (after_run l i) (n - 1Z) (k - 1Z) j;
      (match some_runs (n - 1Z) m with Read (s, _) -> item_def (v :: s) k; item_def s (if k <= 0Z then k - 1Z else -1Z) | Unfit -> ())
    | Unfit -> runs_here_lost l (n - 1Z)
  end
[@@decreases n]
let (part_here @ total) (l : t list) (i : {i : t | 0Z <= i}) (q : t) (j : t) :
    {u : unit | match a_runs (rest_at l i) with Read (v, m) -> 0Z <= after_part l i && rest_at l (after_part l i) === m && part_at l i v q j | Unfit -> after_part l i = -1Z} =
  let r = rest_at l i in a_runs_def r; step l i; after_part_def l i; count_at_def l i; after_runs_def l (i + 1Z) (-1Z);
  match r with
  | [] -> ()
  | c :: rest ->
    if 0Z <= c then begin runs_here l (i + 1Z) c q j; match some_runs c rest with Read (v, _) -> part_at_def l i v q j; in_count_def l i q (there (item v q)); there_def (item v q) | Unfit -> () end
    else ()
let rec (parts_here_lost @ total) (l : t list) (n : t) : {u : unit | after_parts l (-1Z) n = -1Z} =
  after_parts_def l (-1Z) n; item_def l (-1Z); count_at_def l (-1Z); after_part_def l (-1Z); after_runs_def l 0Z (-1Z);
  if n <= 0Z then () else parts_here_lost l (n - 1Z)
[@@decreases if n < 0Z then 0Z else n]
let rec (parts_here @ total) (l : t list) (i : {i : t | 0Z <= i}) (n : {n : t | 0Z <= n}) (k : t) (q : t) (j : t) :
    {u : unit | match some_outlines n (rest_at l i) with
      | Read (s, m) -> 0Z <= after_parts l i n && rest_at l (after_parts l i n) === m
        && (match item s k with Some v -> 0Z <= k && k < n && part_at l (after_parts l i k) v q j | None -> k < 0Z || n <= k)
      | Unfit -> after_parts l i n = -1Z} =
  some_outlines_def n (rest_at l i); after_parts_def l i n; after_parts_def l i k;
  if n = 0Z then item_def ([] : runs list) k
  else begin
    part_here l i q j;
    match a_runs (rest_at l i) with
    | Read (v, m) ->
      parts_here l (after_part l i) (n - 1Z) (k - 1Z) q j;
      (match some_outlines (n - 1Z) m with Read (s, _) -> item_def (v :: s) k; item_def s (if k <= 0Z then k - 1Z else -1Z) | Unfit -> ())
    | Unfit -> parts_here_lost l (n - 1Z)
  end
[@@decreases n]
let (outline_here @ total) (l : t list) (i : {i : t | 0Z <= i}) (p : t) (q : t) (j : t) :
    {u : unit | match an_outline (rest_at l i) with Read (v, m) -> 0Z <= after_outline l i && rest_at l (after_outline l i) === m && outline_at l i v p q j | Unfit -> after_outline l i = -1Z} =
  let r = rest_at l i in an_outline_def r; step l i; after_outline_def l i; count_at_def l i; after_parts_def l (i + 1Z) (-1Z);
  match r with
  | [] -> ()
  | c :: rest ->
    if 0Z <= c then begin parts_here l (i + 1Z) c p q j; match some_outlines c rest with Read (v, _) -> outline_at_def l i v p q j; in_count_def l i p (there (item v p)); there_def (item v p) | Unfit -> () end
    else ()
let rec (some_bodies_here_lost @ total) (l : t list) (n : t) : {u : unit | after_outlines l (-1Z) n = -1Z} =
  after_outlines_def l (-1Z) n; item_def l (-1Z); count_at_def l (-1Z); after_outline_def l (-1Z); after_parts_def l 0Z (-1Z);
  if n <= 0Z then () else some_bodies_here_lost l (n - 1Z)
[@@decreases if n < 0Z then 0Z else n]
let rec (some_bodies_here @ total) (l : t list) (i : {i : t | 0Z <= i}) (n : {n : t | 0Z <= n}) (k : t) (p : t) (q : t) (j : t) :
    {u : unit | match some_bodies n (rest_at l i) with
      | Read (s, m) -> 0Z <= after_outlines l i n && rest_at l (after_outlines l i n) === m
        && (match item s k with Some v -> 0Z <= k && k < n && outline_at l (after_outlines l i k) v p q j | None -> k < 0Z || n <= k)
      | Unfit -> after_outlines l i n = -1Z} =
  some_bodies_def n (rest_at l i); after_outlines_def l i n; after_outlines_def l i k;
  if n = 0Z then item_def ([] : outline list) k
  else begin
    outline_here l i p q j;
    match an_outline (rest_at l i) with
    | Read (v, m) ->
      some_bodies_here l (after_outline l i) (n - 1Z) (k - 1Z) p q j;
      (match some_bodies (n - 1Z) m with Read (s, _) -> item_def (v :: s) k; item_def s (if k <= 0Z then k - 1Z else -1Z) | Unfit -> ())
    | Unfit -> some_bodies_here_lost l (n - 1Z)
  end
[@@decreases n]
let (bodies_here @ total) (l : t list) (i : {i : t | 0Z <= i}) (n : t) (p : t) (q : t) (j : t) :
    {u : unit | match outlines (rest_at l i) with Read (v, m) -> 0Z <= after_bodies l i && rest_at l (after_bodies l i) === m && bodies_at l i v n p q j | Unfit -> after_bodies l i = -1Z} =
  let r = rest_at l i in outlines_def r; step l i; after_bodies_def l i; count_at_def l i; after_outlines_def l (i + 1Z) (-1Z);
  match r with
  | [] -> ()
  | c :: rest ->
    if 0Z <= c then begin some_bodies_here l (i + 1Z) c n p q j; match some_bodies c rest with Read (v, _) -> bodies_at_def l i v n p q j; in_count_def l i n (there (item v n)); there_def (item v n) | Unfit -> () end
    else ()

(* {1 Rivers and canals} *)

let (feature_here @ total) (l : t list) (i : {i : t | 0Z <= i}) (p : t) (q : t) (j : t) :
    {u : unit | match a_feature (rest_at l i) with Read (v, m) -> 0Z <= after_feature l i && rest_at l (after_feature l i) === m && feature_at l i v p q j | Unfit -> after_feature l i = -1Z} =
  let r = rest_at l i in a_feature_def r; step l i; step l (i + 1Z); step l (i + 2Z); step l (i + 3Z); after_feature_def l i;
  part_here l (i + 4Z) q j; outline_here l (i + 4Z) p q j;
  let _ : {u : unit | match rest_at l (i + 4Z) with [] -> a_runs [] === Unfit && an_outline [] === Unfit | _ -> true} = a_runs_def []; an_outline_def [] in
  match a_feature r with
  | Read (v, _) -> feature_at_def l i v p q j; number_at_def l i 0Z; number_at_def l i 1Z; number_at_def l (i + 1Z) v.f1; number_at_def l (i + 2Z) v.f2; number_at_def l (i + 3Z) v.f3
  | Unfit -> ()
let rec (some_features_here_lost @ total) (l : t list) (n : t) : {u : unit | after_features l (-1Z) n = -1Z} =
  after_features_def l (-1Z) n; item_def l (-1Z); count_at_def l (-1Z); after_feature_def l (-1Z);
  if n <= 0Z then () else some_features_here_lost l (n - 1Z)
[@@decreases if n < 0Z then 0Z else n]
let rec (some_features_here @ total) (l : t list) (i : {i : t | 0Z <= i}) (n : {n : t | 0Z <= n}) (k : t) (p : t) (q : t) (j : t) :
    {u : unit | match some_features n (rest_at l i) with
      | Read (s, m) -> 0Z <= after_features l i n && rest_at l (after_features l i n) === m
        && (match item s k with Some v -> 0Z <= k && k < n && feature_at l (after_features l i k) v p q j | None -> k < 0Z || n <= k)
      | Unfit -> after_features l i n = -1Z} =
  some_features_def n (rest_at l i); after_features_def l i n; after_features_def l i k;
  if n = 0Z then item_def ([] : feature list) k
  else begin
    feature_here l i p q j;
    match a_feature (rest_at l i) with
    | Read (v, m) ->
      some_features_here l (after_feature l i) (n - 1Z) (k - 1Z) p q j;
      (match some_features (n - 1Z) m with Read (s, _) -> item_def (v :: s) k; item_def s (if k <= 0Z then k - 1Z else -1Z) | Unfit -> ())
    | Unfit -> some_features_here_lost l (n - 1Z)
  end
[@@decreases n]
let (list_here @ total) (l : t list) (i : {i : t | 0Z <= i}) (n : t) (p : t) (q : t) (j : t) :
    {u : unit | match features (rest_at l i) with Read (v, m) -> 0Z <= after_list l i && rest_at l (after_list l i) === m && list_at l i v n p q j | Unfit -> after_list l i = -1Z} =
  let r = rest_at l i in features_def r; step l i; after_list_def l i; is_absent_at_def l i; count_at_def l i; after_features_def l (i + 1Z) (-1Z);
  match r with
  | [] -> ()
  | c :: rest ->
    if c = -1Z then begin list_at_def l i Absent n p q j; number_at_def l i (-1Z) end
    else if 0Z <= c then begin
      some_features_here l (i + 1Z) c n p q j;
      match some_features c rest with Read (v, _) -> list_at_def l i (Present v) n p q j; in_count_def l i n (there (item v n)); there_def (item v n) | Unfit -> () end
    else ()

(* {1 Maps, bodies of pixels and shares} *)

let (area_up @ total) (a : {a : t | 0Z <= a}) (b : {b : t | 0Z <= b}) : {u : unit | 0Z <= a * b} = ()
let (map_here @ total) (l : t list) (i : {i : t | 0Z <= i}) (j : t) :
    {u : unit | match a_map (rest_at l i) with Read (v, m) -> 0Z <= after_map l i && rest_at l (after_map l i) === m && map_at l i v j | Unfit -> after_map l i = -1Z} =
  let r = rest_at l i in a_map_def r; step l i; step l (i + 1Z); step l (i + 2Z); step l (i + 3Z); step l (i + 4Z); step l (i + 5Z); step l (i + 6Z); step l (i + 7Z);
  after_map_def l i; pixels_at_def l i; count_at_def l i; count_at_def l (i + 1Z); values_at_def l i; there_def (item l (i + 7Z)); after_numbers_def l (values_at l i) (-1Z); after_numbers_def l (-1Z) (pixels_at l i);
  match r with
  | rows :: cols :: x0 :: y0 :: dx :: dy :: rest ->
    if 0Z <= rows && 0Z <= cols then begin
      area_up rows cols; a_mark_def rest;
      match a_mark rest with
      | Read (marked, k) ->
        let s = values_at l i in numbers_here l s (rows * cols) j;
        (match numbers (rows * cols) k with
         | Read (values, _) ->
           let g = { x0; y0; dx; dy } in
           map_at_def l i { grid = g; rows; cols; marked; values } j; grid_at_def l (i + 2Z) g; number_at_def l i rows; number_at_def l (i + 1Z) cols; number_at_def l (i + 2Z) x0; number_at_def l (i + 3Z) y0;
           number_at_def l (i + 4Z) dx; number_at_def l (i + 5Z) dy; number_at_def l (i + 6Z) 0Z; number_at_def l (i + 6Z) 1Z; (match marked with Some v -> number_at_def l (i + 7Z) v | None -> ())
         | Unfit -> ())
      | Unfit -> ()
    end else ()
  | _ -> ()
let (body_here @ total) (l : t list) (i : {i : t | 0Z <= i}) (p : t) (q : t) (j : t) :
    {u : unit | match a_body (rest_at l i) with Read (v, m) -> 0Z <= after_body l i && rest_at l (after_body l i) === m && body_at l i v p q j | Unfit -> after_body l i = -1Z} =
  let r = rest_at l i in a_body_def r; step l i; step l (i + 1Z); after_body_def l i; count_at_def l (i + 1Z); after_numbers_def l (i + 2Z) (-2Z); outline_here l (i + 1Z) p q j; number_at_def l i 0Z; number_at_def l i 1Z;
  match r with
  | [] -> ()
  | how :: rest ->
    if how = 0Z then
      (match rest with
       | [] -> ()
       | c :: more ->
         if 0Z <= c then begin
           pixels_here l (i + 2Z) c j;
           match pixels c more with
           | Read (v, _) -> body_at_def l i (Pixels v) p q j; pixel_run_at_def l (i + 1Z) v j; in_count_def l (i + 1Z) j (there (item v j)); there_def (item v j)
           | Unfit -> () end
         else ())
    else (match an_outline rest with Read (o, _) -> body_at_def l i (Drawn o) p q j | Unfit -> ())
let rec (some_pixel_bodies_here_lost @ total) (l : t list) (n : t) : {u : unit | after_some_bodies l (-1Z) n = -1Z} =
  after_some_bodies_def l (-1Z) n; item_def l (-1Z); count_at_def l (-1Z); after_body_def l (-1Z);
  if n <= 0Z then () else some_pixel_bodies_here_lost l (n - 1Z)
[@@decreases if n < 0Z then 0Z else n]
let rec (some_pixel_bodies_here @ total) (l : t list) (i : {i : t | 0Z <= i}) (n : {n : t | 0Z <= n}) (k : t) (p : t) (q : t) (j : t) :
    {u : unit | match some_pixel_bodies n (rest_at l i) with
      | Read (s, m) -> 0Z <= after_some_bodies l i n && rest_at l (after_some_bodies l i n) === m
        && (match item s k with Some v -> 0Z <= k && k < n && body_at l (after_some_bodies l i k) v p q j | None -> k < 0Z || n <= k)
      | Unfit -> after_some_bodies l i n = -1Z} =
  some_pixel_bodies_def n (rest_at l i); after_some_bodies_def l i n; after_some_bodies_def l i k;
  if n = 0Z then item_def ([] : body list) k
  else begin
    body_here l i p q j;
    match a_body (rest_at l i) with
    | Read (v, m) ->
      some_pixel_bodies_here l (after_body l i) (n - 1Z) (k - 1Z) p q j;
      (match some_pixel_bodies (n - 1Z) m with Read (s, _) -> item_def (v :: s) k; item_def s (if k <= 0Z then k - 1Z else -1Z) | Unfit -> ())
    | Unfit -> some_pixel_bodies_here_lost l (n - 1Z)
  end
[@@decreases n]
let (pixel_bodies_here @ total) (l : t list) (i : {i : t | 0Z <= i}) (n : t) (p : t) (q : t) (j : t) :
    {u : unit | match pixel_bodies (rest_at l i) with Read (v, m) -> 0Z <= after_pixel_bodies l i && rest_at l (after_pixel_bodies l i) === m && pixel_bodies_at l i v n p q j | Unfit -> after_pixel_bodies l i = -1Z} =
  let r = rest_at l i in pixel_bodies_def r; step l i; after_pixel_bodies_def l i; count_at_def l i; after_some_bodies_def l (i + 1Z) (-1Z);
  match r with
  | [] -> ()
  | c :: rest ->
    if 0Z <= c then begin some_pixel_bodies_here l (i + 1Z) c n p q j; match some_pixel_bodies c rest with Read (v, _) -> pixel_bodies_at_def l i v n p q j; in_count_def l i n (there (item v n)); there_def (item v n) | Unfit -> () end
    else ()
let (counted_here @ total) (l : t list) (i : {i : t | 0Z <= i}) (j : t) :
    {u : unit | match counted (rest_at l i) with Read (v, m) -> 0Z <= after_counted l i && rest_at l (after_counted l i) === m && numbers_at l (i + 1Z) (count_at l i) v j | Unfit -> after_counted l i = -1Z} =
  let r = rest_at l i in counted_def r; step l i; after_counted_def l i; count_at_def l i; after_numbers_def l (i + 1Z) (-1Z);
  match r with [] -> () | n :: _ -> if 0Z <= n then numbers_here l (i + 1Z) n j else ()
let (counted_lost @ total) (l : t list) : {u : unit | after_counted l (-1Z) = -1Z} = item_def l (-1Z); count_at_def l (-1Z); after_counted_def l (-1Z); after_numbers_def l 0Z (-1Z)
let (share_here @ total) (l : t list) (i : {i : t | 0Z <= i}) (j : t) :
    {u : unit | match a_share (rest_at l i) with Read (v, m) -> 0Z <= after_share l i && rest_at l (after_share l i) === m && share_at l i v j | Unfit -> after_share l i = -1Z} =
  let r = rest_at l i in a_share_def r; after_share_def l i; counted_lost l; counted_here l i j;
  match counted r with
  | Unfit -> ()
  | Read (_, m) ->
    let second = after_counted l i in counted_here l second j;
    (match counted m with
     | Unfit -> ()
     | Read _ -> counted_here l (after_counted l second) j; (match a_share r with Read (v, _) -> share_at_def l i v j | Unfit -> ()))
let rec (some_shares_here_lost @ total) (l : t list) (n : t) : {u : unit | after_shares l (-1Z) n = -1Z} =
  after_shares_def l (-1Z) n; item_def l (-1Z); count_at_def l (-1Z); after_share_def l (-1Z); counted_lost l;
  if n <= 0Z then () else some_shares_here_lost l (n - 1Z)
[@@decreases if n < 0Z then 0Z else n]
let rec (some_shares_here @ total) (l : t list) (i : {i : t | 0Z <= i}) (n : {n : t | 0Z <= n}) (k : t) (j : t) :
    {u : unit | match some_shares n (rest_at l i) with
      | Read (s, m) -> 0Z <= after_shares l i n && rest_at l (after_shares l i n) === m
        && (match item s k with Some v -> 0Z <= k && k < n && share_at l (after_shares l i k) v j | None -> k < 0Z || n <= k)
      | Unfit -> after_shares l i n = -1Z} =
  some_shares_def n (rest_at l i); after_shares_def l i n; after_shares_def l i k;
  if n = 0Z then item_def ([] : shares list) k
  else begin
    share_here l i j;
    match a_share (rest_at l i) with
    | Read (v, m) ->
      some_shares_here l (after_share l i) (n - 1Z) (k - 1Z) j;
      (match some_shares (n - 1Z) m with Read (s, _) -> item_def (v :: s) k; item_def s (if k <= 0Z then k - 1Z else -1Z) | Unfit -> ())
    | Unfit -> some_shares_here_lost l (n - 1Z)
  end
[@@decreases n]
let (shares_here @ total) (l : t list) (i : {i : t | 0Z <= i}) (n : t) (j : t) :
    {u : unit | match all_shares_of (rest_at l i) with Read (v, m) -> 0Z <= after_all_shares l i && rest_at l (after_all_shares l i) === m && shares_at l i v n j | Unfit -> after_all_shares l i = -1Z} =
  let r = rest_at l i in all_shares_of_def r; step l i; after_all_shares_def l i; count_at_def l i; after_shares_def l (i + 1Z) (-1Z);
  match r with
  | [] -> ()
  | c :: rest ->
    if 0Z <= c then begin some_shares_here l (i + 1Z) c n j; match some_shares c rest with Read (v, _) -> shares_at_def l i v n j; in_count_def l i n (there (item v n)); there_def (item v n) | Unfit -> () end
    else ()
let (codes_here @ total) (l : t list) (i : {i : t | 0Z <= i}) (j : t) :
    {u : unit | match a_code_map (rest_at l i) with Read (v, m) -> 0Z <= after_codes l i && rest_at l (after_codes l i) === m && codes_at l i v j | Unfit -> after_codes l i = -1Z} =
  let r = rest_at l i in a_code_map_def r; step l i; step l (i + 1Z); after_codes_def l i; pixels_at_def l i; count_at_def l i; count_at_def l (i + 1Z); after_numbers_def l (i + 2Z) (-1Z);
  match r with
  | rows :: cols :: rest ->
    if 0Z <= rows && 0Z <= cols then begin
      area_up rows cols; numbers_here l (i + 2Z) (rows * cols) j;
      match numbers (rows * cols) rest with Read (codes, _) -> codes_at_def l i { c_rows = rows; c_cols = cols; codes } j; number_at_def l i rows; number_at_def l (i + 1Z) cols | Unfit -> ()
    end else ()
  | _ -> ()
let rec (some_code_maps_here_lost @ total) (l : t list) (n : t) : {u : unit | after_code_maps l (-1Z) n = -1Z} =
  after_code_maps_def l (-1Z) n; item_def l (-1Z); count_at_def l (-1Z); after_codes_def l (-1Z); pixels_at_def l (-1Z); after_numbers_def l 1Z (-1Z);
  if n <= 0Z then () else some_code_maps_here_lost l (n - 1Z)
[@@decreases if n < 0Z then 0Z else n]
let rec (some_code_maps_here @ total) (l : t list) (i : {i : t | 0Z <= i}) (n : {n : t | 0Z <= n}) (k : t) (j : t) :
    {u : unit | match some_code_maps n (rest_at l i) with
      | Read (s, m) -> 0Z <= after_code_maps l i n && rest_at l (after_code_maps l i n) === m
        && (match item s k with Some v -> 0Z <= k && k < n && codes_at l (after_code_maps l i k) v j | None -> k < 0Z || n <= k)
      | Unfit -> after_code_maps l i n = -1Z} =
  some_code_maps_def n (rest_at l i); after_code_maps_def l i n; after_code_maps_def l i k;
  if n = 0Z then item_def ([] : codes list) k
  else begin
    codes_here l i j;
    match a_code_map (rest_at l i) with
    | Read (v, m) ->
      some_code_maps_here l (after_codes l i) (n - 1Z) (k - 1Z) j;
      (match some_code_maps (n - 1Z) m with Read (s, _) -> item_def (v :: s) k; item_def s (if k <= 0Z then k - 1Z else -1Z) | Unfit -> ())
    | Unfit -> some_code_maps_here_lost l (n - 1Z)
  end
[@@decreases n]
let (code_maps_here @ total) (l : t list) (i : {i : t | 0Z <= i}) (n : t) (j : t) :
    {u : unit | match code_maps (rest_at l i) with Read (v, m) -> 0Z <= after_all_codes l i && rest_at l (after_all_codes l i) === m && code_maps_at l i v n j | Unfit -> after_all_codes l i = -1Z} =
  let r = rest_at l i in code_maps_def r; step l i; after_all_codes_def l i; count_at_def l i; after_code_maps_def l (i + 1Z) (-1Z);
  match r with
  | [] -> ()
  | c :: rest ->
    if 0Z <= c then begin some_code_maps_here l (i + 1Z) c n j; match some_code_maps c rest with Read (v, _) -> code_maps_at_def l i v n j; in_count_def l i n (there (item v n)); there_def (item v n) | Unfit -> () end
    else ()

(* {1 A whole line} *)

(* What begins at no place ends at none. *)
let (bodies_lost @ total) (l : t list) : {u : unit | after_bodies l (-1Z) = -1Z} = after_bodies_def l (-1Z); item_def l (-1Z); count_at_def l (-1Z); after_outlines_def l 0Z (-1Z)
let (list_lost @ total) (l : t list) : {u : unit | after_list l (-1Z) = -1Z} = after_list_def l (-1Z); is_absent_at_def l (-1Z); item_def l (-1Z); count_at_def l (-1Z); after_features_def l 0Z (-1Z)
let (map_lost @ total) (l : t list) : {u : unit | after_map l (-1Z) = -1Z} = after_map_def l (-1Z); pixels_at_def l (-1Z); item_def l (-1Z); count_at_def l (-1Z); after_numbers_def l (values_at l (-1Z)) (-1Z)
let (pixel_bodies_lost @ total) (l : t list) : {u : unit | after_pixel_bodies l (-1Z) = -1Z} = after_pixel_bodies_def l (-1Z); item_def l (-1Z); count_at_def l (-1Z); after_some_bodies_def l 0Z (-1Z)
(* The line ends at a place when nothing is left there. *)
let (ends_told @ total) (l : t list) (i : t) : {u : unit | Stdlib.( = ) (ends l i) (0Z <= i && (match rest_at l i with [] -> true | _ -> false))} =
  ends_def l i; there_def (item l i); if 0Z <= i then step l i else ()

(* A line is read when it is a question by its places, and then each number of the question is the one that stands at its place. *)
let (read_stands @ total) (l : t list) (w : which) : {u : unit | match read l with Some q -> is_question l && stands l q w | None -> not (is_question l)} =
  read_def l; is_question_def l; rest_at_def l 0Z; step l 0Z; step l 1Z; step l 2Z; step l 3Z; step l 4Z;
  let n = w.w_n in let p = w.w_p in let q = w.w_q in let j = w.w_j in
  (match read l with Some a -> stands_def l a w | None -> ());
  two_ways_def l 1Z; two_ways_def l 2Z; two_ways_def l 3Z; two_ways_def l 4Z; two_ways_def l 5Z;
  bodies_lost l;
  match l with
  | [] -> ()
  | what :: _ ->
    number_at_def l 0Z what;
    if what = 1Z then begin
      let e = after_outline l 2Z in outline_here l 2Z p q j; let f = after_bodies l e in ends_told l f; an_outline_def [];
      (match rest_at l 1Z with u :: _ -> number_at_def l 1Z u | [] -> ()); if 0Z <= e then bodies_here l e n p q j else () end
    else if what = 2Z then begin
      step l 5Z; list_lost l; features_def []; list_here l 6Z n p q j;
      let e = after_list l 6Z in (if 0Z <= e then list_here l e n p q j else ());
      let f = after_list l e in (if 0Z <= f then bodies_here l f n p q j else ());
      ends_told l (after_bodies l f);
      match rest_at l 1Z with
      | u :: limit :: a :: b :: c :: _ -> number_at_def l 1Z u; number_at_def l 2Z limit; number_at_def l 3Z a; number_at_def l 4Z b; number_at_def l 5Z c; choice_def a; choice_def b; choice_def c
      | _ -> () end
    else if what = 3Z then begin
      step l 5Z; step l 6Z; map_lost l; pixel_bodies_lost l; a_map_def []; map_here l 7Z j;
      let e = after_map l 7Z in (if 0Z <= e then map_here l e j else ());
      let f = after_map l e in (if 0Z <= f then pixel_bodies_here l f n p q j else ());
      ends_told l (after_pixel_bodies l f);
      match rest_at l 1Z with
      | u :: a :: x0 :: y0 :: dx :: dy :: _ -> number_at_def l 1Z u; number_at_def l 2Z a; grid_at_def l 3Z { x0; y0; dx; dy }; number_at_def l 3Z x0; number_at_def l 4Z y0; number_at_def l 5Z dx; number_at_def l 6Z dy; choice_def a
      | _ -> () end
    else if what = 4Z then begin
      all_shares_of_def []; shares_here l 3Z n j; ends_told l (after_all_shares l 3Z);
      match rest_at l 1Z with a :: b :: _ -> number_at_def l 1Z a; number_at_def l 2Z b; choice_def a; choice_def b | _ -> () end
    else if what = 5Z then begin
      outlines_def []; bodies_here l 3Z n p q j; ends_told l (after_bodies l 3Z);
      match rest_at l 1Z with u :: a :: _ -> number_at_def l 1Z u; number_at_def l 2Z a; choice_def a | _ -> () end
    else if what = 6Z then begin
      step l 5Z; step l 6Z; step l 7Z; step l 8Z; step l 9Z; code_maps_def []; code_maps_here l 10Z n j; ends_told l (after_all_codes l 10Z);
      match rest_at l 1Z with
      | u :: x :: y :: limit :: need :: x0 :: y0 :: dx :: dy :: _ ->
        number_at_def l 1Z u; number_at_def l 2Z x; number_at_def l 3Z y; number_at_def l 4Z limit; number_at_def l 5Z need; grid_at_def l 6Z { x0; y0; dx; dy }; number_at_def l 6Z x0; number_at_def l 7Z y0; number_at_def l 8Z dx; number_at_def l 9Z dy
      | _ -> () end
    else if what = 7Z then begin
      outlines_def []; bodies_here l 5Z n p q j; ends_told l (after_bodies l 5Z);
      match rest_at l 1Z with u :: x :: y :: limit :: _ -> number_at_def l 1Z u; number_at_def l 2Z x; number_at_def l 3Z y; number_at_def l 4Z limit | _ -> () end
    else ()

(* A map that is read has no number when it has no column: for the laws of section 5. *)
let[@def] filled (m : map) = 0Z < m.cols || (match m.values with [] -> true | _ -> false)
let[@def] all_filled (q : question) = match q with Largest q -> filled q.orders && filled q.catchments | _ -> true
let (map_filled @ total) (l : t list) : {u : unit | match a_map l with Read (m, _) -> filled m | Unfit -> true} =
  a_map_def l; (match a_map l with Read (m, _) -> filled_def m | Unfit -> ());
  match l with
  | rows :: cols :: _ :: _ :: _ :: _ :: rest -> (match a_mark rest with Read (_, k) -> numbers_def (rows * cols) k | Unfit -> ())
  | _ -> ()
let (read_filled @ total) (l : t list) : {u : unit | match read l with Some q -> all_filled q | None -> true} =
  read_def l; (match read l with Some q -> all_filled_def q | None -> ());
  match l with
  | what :: _ :: _ :: _ :: _ :: _ :: _ :: rest -> if what = 3Z then begin map_filled rest; match a_map rest with Read (_, k) -> map_filled k | Unfit -> () end else ()
  | _ -> ()
