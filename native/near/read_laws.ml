(* The numbers of a line a second time: how a question is written. [words_of] says which number stands where. *)
open Bigint
open Shape_spec
open Rule_spec
open Question_spec

let[@def] rec size (l : 'a list) : t = match l with [] -> 0Z | _ :: rest -> 1Z + size rest
let rec (size_up @ total) (l : 'a list) : {u : unit | 0Z <= size l} = size_def l; match l with [] -> () | _ :: rest -> size_up rest

(* {1 Shapes}  How many there are, and then each of them. [onto] is what follows. *)

let[@def] rec say_points (r : run) (onto : t list) : t list = match r with [] -> onto | p :: rest -> p.x :: p.y :: say_points rest onto
let[@def] rec say_runs (l : runs) (onto : t list) : t list = match l with [] -> onto | r :: rest -> size r :: say_points r (say_runs rest onto)
let[@def] rec say_outline (o : outline) (onto : t list) : t list = match o with [] -> onto | l :: rest -> size l :: say_runs l (say_outline rest onto)
let[@def] rec say_bodies (l : outline list) (onto : t list) : t list = match l with [] -> onto | o :: rest -> size o :: say_outline o (say_bodies rest onto)

let[@def] say_feature (f : feature) (onto : t list) : t list =
  match f.shape with
  | Line l -> 0Z :: f.f1 :: f.f2 :: f.f3 :: size l :: say_runs l onto
  | Outline o -> 1Z :: f.f1 :: f.f2 :: f.f3 :: size o :: say_outline o onto
let[@def] rec say_features (l : feature list) (onto : t list) : t list = match l with [] -> onto | f :: rest -> say_feature f (say_features rest onto)
let[@def] say_list (f : features) (onto : t list) : t list = match f with Absent -> -1Z :: onto | Present l -> size l :: say_features l onto

(* {1 Maps, pixels and shares} *)

let[@def] rec say_numbers (l : t list) (onto : t list) : t list = match l with [] -> onto | v :: rest -> v :: say_numbers rest onto
let[@def] say_mark (m : t option) (onto : t list) : t list = match m with None -> 0Z :: onto | Some v -> 1Z :: v :: onto
let[@def] say_map (m : map) (onto : t list) : t list = m.rows :: m.cols :: m.grid.x0 :: m.grid.y0 :: m.grid.dx :: m.grid.dy :: say_mark m.marked (say_numbers m.values onto)
let[@def] rec say_pixels (l : pixel list) (onto : t list) : t list = match l with [] -> onto | p :: rest -> p.row :: p.col :: say_pixels rest onto
let[@def] say_body (b : body) (onto : t list) : t list = match b with Pixels l -> 0Z :: size l :: say_pixels l onto | Drawn o -> 1Z :: size o :: say_outline o onto
let[@def] rec say_pixel_bodies (l : body list) (onto : t list) : t list = match l with [] -> onto | b :: rest -> say_body b (say_pixel_bodies rest onto)
let[@def] say_shares (s : shares) (onto : t list) : t list = size s.k :: say_numbers s.k (size s.kr :: say_numbers s.kr (size s.krz :: say_numbers s.krz onto))
let[@def] rec say_all_shares (l : shares list) (onto : t list) : t list = match l with [] -> onto | s :: rest -> say_shares s (say_all_shares rest onto)
let[@def] say_codes (m : codes) (onto : t list) : t list = m.c_rows :: m.c_cols :: say_numbers m.codes onto
let[@def] rec say_code_maps (l : codes list) (onto : t list) : t list = match l with [] -> onto | m :: rest -> say_codes m (say_code_maps rest onto)

(* {1 A question} *)

let[@def] words_of (q : question) : t list =
  match q with
  | Drainage q -> 1Z :: q.d_unit :: size q.lines :: say_outline q.lines (size q.d_bodies :: say_bodies q.d_bodies [])
  | Type q ->
    2Z :: q.t_unit :: q.t_limit :: (match q.partial with Plain -> 0Z | Unknown_when_absent -> 1Z) :: (match q.pick with Nearest -> 0Z | First -> 1Z) :: (match q.unnamed with Accept -> 0Z | Skip -> 1Z)
    :: say_list q.rivers (say_list q.canals (size q.t_bodies :: say_bodies q.t_bodies []))
  | Largest q ->
    3Z :: q.l_unit :: (match q.fineness with Fine -> 0Z | Coarse -> 1Z) :: q.small.x0 :: q.small.y0 :: q.small.dx :: q.small.dy
    :: say_map q.orders (say_map q.catchments (size q.l_bodies :: say_pixel_bodies q.l_bodies []))
  | Years q -> 4Z :: (match q.score_by with Lead -> 0Z | Sum -> 1Z) :: (match q.layer with Top -> 0Z | Votes -> 1Z) :: size q.y_bodies :: say_all_shares q.y_bodies []
  | Corner q -> 5Z :: q.c_unit :: (match q.parts with All -> 0Z | First_part -> 1Z) :: size q.c_bodies :: say_bodies q.c_bodies []
  | Water q -> 6Z :: q.w_unit :: q.w_point.x :: q.w_point.y :: q.w_limit :: q.need :: q.w_grid.x0 :: q.w_grid.y0 :: q.w_grid.dx :: q.w_grid.dy :: size q.maps :: say_code_maps q.maps []
  | Watersheds q -> 7Z :: q.s_unit :: q.s_point.x :: q.s_point.y :: q.s_limit :: size q.watersheds :: say_bodies q.watersheds []

(* A map has as many numbers as pixels. Everything else that a question can hold can be written. *)
let[@def] map_whole (rows : t) (cols : t) (l : t list) = 0Z <= rows && 0Z <= cols && size l = rows * cols
let[@def] rec codes_whole (l : codes list) = match l with [] -> true | m :: rest -> map_whole m.c_rows m.c_cols m.codes && codes_whole rest
let[@def] is_whole (q : question) =
  match q with
  | Largest q -> map_whole q.orders.rows q.orders.cols q.orders.values && map_whole q.catchments.rows q.catchments.cols q.catchments.values
  | Water q -> codes_whole q.maps
  | _ -> true

(* {1 What is read is what was written} *)

let rec (points_was @ total) (n : t) (l : t list) : {u : unit | match points n l with Read (r, m) -> say_points r m === l && size r = (if n <= 0Z then 0Z else n) | Unfit -> true} =
  points_def n l; if n <= 0Z then begin say_points_def [] l; size_def ([] : run) end
  else match l with
    | x :: y :: rest -> points_was (n - 1Z) rest; (match points (n - 1Z) rest with Read (r, m) -> say_points_def ({ x; y } :: r) m; size_def ({ x; y } :: r) | Unfit -> ())
    | _ -> ()
[@@decreases if n < 0Z then 0Z else n]
let (run_was @ total) (l : t list) : {u : unit | match a_run l with Read (r, m) -> size r :: say_points r m === l | Unfit -> true} =
  a_run_def l; match l with n :: rest -> points_was n rest | [] -> ()
let rec (runs_was @ total) (n : t) (l : t list) : {u : unit | match some_runs n l with Read (r, m) -> say_runs r m === l && size r = (if n <= 0Z then 0Z else n) | Unfit -> true} =
  some_runs_def n l; if n <= 0Z then begin say_runs_def [] l; size_def ([] : runs) end
  else begin run_was l; match a_run l with
    | Read (r, k) -> runs_was (n - 1Z) k; (match some_runs (n - 1Z) k with Read (s, m) -> say_runs_def (r :: s) m; size_def (r :: s) | Unfit -> ())
    | Unfit -> () end
[@@decreases if n < 0Z then 0Z else n]
let (a_runs_was @ total) (l : t list) : {u : unit | match a_runs l with Read (r, m) -> size r :: say_runs r m === l | Unfit -> true} =
  a_runs_def l; match l with n :: rest -> runs_was n rest | [] -> ()
let rec (outlines_was @ total) (n : t) (l : t list) : {u : unit | match some_outlines n l with Read (r, m) -> say_outline r m === l && size r = (if n <= 0Z then 0Z else n) | Unfit -> true} =
  some_outlines_def n l; if n <= 0Z then begin say_outline_def [] l; size_def ([] : outline) end
  else begin a_runs_was l; match a_runs l with
    | Read (r, k) -> outlines_was (n - 1Z) k; (match some_outlines (n - 1Z) k with Read (s, m) -> say_outline_def (r :: s) m; size_def (r :: s) | Unfit -> ())
    | Unfit -> () end
[@@decreases if n < 0Z then 0Z else n]
let (an_outline_was @ total) (l : t list) : {u : unit | match an_outline l with Read (r, m) -> size r :: say_outline r m === l | Unfit -> true} =
  an_outline_def l; match l with n :: rest -> outlines_was n rest | [] -> ()
let rec (some_bodies_was @ total) (n : t) (l : t list) : {u : unit | match some_bodies n l with Read (r, m) -> say_bodies r m === l && size r = (if n <= 0Z then 0Z else n) | Unfit -> true} =
  some_bodies_def n l; if n <= 0Z then begin say_bodies_def [] l; size_def ([] : outline list) end
  else begin an_outline_was l; match an_outline l with
    | Read (r, k) -> some_bodies_was (n - 1Z) k; (match some_bodies (n - 1Z) k with Read (s, m) -> say_bodies_def (r :: s) m; size_def (r :: s) | Unfit -> ())
    | Unfit -> () end
[@@decreases if n < 0Z then 0Z else n]
let (bodies_was @ total) (l : t list) : {u : unit | match outlines l with Read (r, m) -> size r :: say_bodies r m === l | Unfit -> true} =
  outlines_def l; match l with n :: rest -> some_bodies_was n rest | [] -> ()
let (feature_was @ total) (l : t list) : {u : unit | match a_feature l with Read (f, m) -> say_feature f m === l | Unfit -> true} =
  a_feature_def l;
  match l with
  | _ :: _ :: _ :: _ :: rest -> a_runs_was rest; an_outline_was rest; (match a_feature l with Read (f, m) -> say_feature_def f m | Unfit -> ())
  | _ -> ()
let rec (some_features_was @ total) (n : t) (l : t list) : {u : unit | match some_features n l with Read (r, m) -> say_features r m === l && size r = (if n <= 0Z then 0Z else n) | Unfit -> true} =
  some_features_def n l; if n <= 0Z then begin say_features_def [] l; size_def ([] : feature list) end
  else begin feature_was l; match a_feature l with
    | Read (r, k) -> some_features_was (n - 1Z) k; (match some_features (n - 1Z) k with Read (s, m) -> say_features_def (r :: s) m; size_def (r :: s) | Unfit -> ())
    | Unfit -> () end
[@@decreases if n < 0Z then 0Z else n]
let (list_was @ total) (l : t list) : {u : unit | match features l with Read (f, m) -> say_list f m === l | Unfit -> true} =
  features_def l; match l with n :: rest -> some_features_was n rest; (match features l with Read (f, m) -> say_list_def f m | Unfit -> ()) | [] -> ()

let rec (numbers_was @ total) (n : t) (l : t list) : {u : unit | match numbers n l with Read (r, m) -> say_numbers r m === l && size r = (if n <= 0Z then 0Z else n) | Unfit -> true} =
  numbers_def n l; if n <= 0Z then begin say_numbers_def [] l; size_def ([] : t list) end
  else match l with
    | v :: rest -> numbers_was (n - 1Z) rest; (match numbers (n - 1Z) rest with Read (r, m) -> say_numbers_def (v :: r) m; size_def (v :: r) | Unfit -> ())
    | [] -> ()
[@@decreases if n < 0Z then 0Z else n]
let (counted_was @ total) (l : t list) : {u : unit | match counted l with Read (r, m) -> size r :: say_numbers r m === l | Unfit -> true} =
  counted_def l; match l with n :: rest -> numbers_was n rest | [] -> ()
let (mark_was @ total) (l : t list) : {u : unit | match a_mark l with Read (r, m) -> say_mark r m === l | Unfit -> true} =
  a_mark_def l; match a_mark l with Read (r, m) -> say_mark_def r m | Unfit -> ()
let (area_up @ total) (a : {a : t | 0Z <= a}) (b : {b : t | 0Z <= b}) : {u : unit | 0Z <= a * b} = ()
let (map_was @ total) (l : t list) : {u : unit | match a_map l with Read (r, m) -> say_map r m === l && map_whole r.rows r.cols r.values | Unfit -> true} =
  a_map_def l;
  match l with
  | rows :: cols :: _ :: _ :: _ :: _ :: rest ->
    if 0Z <= rows && 0Z <= cols then begin
      area_up rows cols; mark_was rest;
      match a_mark rest with
      | Read (_, k) -> numbers_was (rows * cols) k; (match a_map l with Read (r, m) -> say_map_def r m; map_whole_def r.rows r.cols r.values | Unfit -> ())
      | Unfit -> ()
    end else ()
  | _ -> ()
let rec (pixels_was @ total) (n : t) (l : t list) : {u : unit | match pixels n l with Read (r, m) -> say_pixels r m === l && size r = (if n <= 0Z then 0Z else n) | Unfit -> true} =
  pixels_def n l; if n <= 0Z then begin say_pixels_def [] l; size_def ([] : pixel list) end
  else match l with
    | row :: col :: rest -> pixels_was (n - 1Z) rest; (match pixels (n - 1Z) rest with Read (r, m) -> say_pixels_def ({ row; col } :: r) m; size_def ({ row; col } :: r) | Unfit -> ())
    | _ -> ()
[@@decreases if n < 0Z then 0Z else n]
let (body_was @ total) (l : t list) : {u : unit | match a_body l with Read (b, m) -> say_body b m === l | Unfit -> true} =
  a_body_def l;
  match l with
  | _ :: rest -> an_outline_was rest; (match rest with n :: more -> pixels_was n more | [] -> ()); (match a_body l with Read (b, m) -> say_body_def b m | Unfit -> ())
  | [] -> ()
let rec (some_pixel_bodies_was @ total) (n : t) (l : t list) : {u : unit | match some_pixel_bodies n l with Read (r, m) -> say_pixel_bodies r m === l && size r = (if n <= 0Z then 0Z else n) | Unfit -> true} =
  some_pixel_bodies_def n l; if n <= 0Z then begin say_pixel_bodies_def [] l; size_def ([] : body list) end
  else begin body_was l; match a_body l with
    | Read (r, k) -> some_pixel_bodies_was (n - 1Z) k; (match some_pixel_bodies (n - 1Z) k with Read (s, m) -> say_pixel_bodies_def (r :: s) m; size_def (r :: s) | Unfit -> ())
    | Unfit -> () end
[@@decreases if n < 0Z then 0Z else n]
let (pixel_bodies_was @ total) (l : t list) : {u : unit | match pixel_bodies l with Read (r, m) -> size r :: say_pixel_bodies r m === l | Unfit -> true} =
  pixel_bodies_def l; match l with n :: rest -> some_pixel_bodies_was n rest | [] -> ()
let (share_was @ total) (l : t list) : {u : unit | match a_share l with Read (s, m) -> say_shares s m === l | Unfit -> true} =
  a_share_def l; counted_was l;
  match counted l with
  | Read (_, l') -> counted_was l'; (match counted l' with Read (_, l'') -> counted_was l''; (match a_share l with Read (s, m) -> say_shares_def s m | Unfit -> ()) | Unfit -> ())
  | Unfit -> ()
let rec (some_shares_was @ total) (n : t) (l : t list) : {u : unit | match some_shares n l with Read (r, m) -> say_all_shares r m === l && size r = (if n <= 0Z then 0Z else n) | Unfit -> true} =
  some_shares_def n l; if n <= 0Z then begin say_all_shares_def [] l; size_def ([] : shares list) end
  else begin share_was l; match a_share l with
    | Read (r, k) -> some_shares_was (n - 1Z) k; (match some_shares (n - 1Z) k with Read (s, m) -> say_all_shares_def (r :: s) m; size_def (r :: s) | Unfit -> ())
    | Unfit -> () end
[@@decreases if n < 0Z then 0Z else n]
let (shares_was @ total) (l : t list) : {u : unit | match all_shares_of l with Read (r, m) -> size r :: say_all_shares r m === l | Unfit -> true} =
  all_shares_of_def l; match l with n :: rest -> some_shares_was n rest | [] -> ()
let (code_map_was @ total) (l : t list) : {u : unit | match a_code_map l with Read (r, m) -> say_codes r m === l && map_whole r.c_rows r.c_cols r.codes | Unfit -> true} =
  a_code_map_def l;
  match l with
  | rows :: cols :: rest ->
    if 0Z <= rows && 0Z <= cols then begin
      area_up rows cols; numbers_was (rows * cols) rest; (match a_code_map l with Read (r, m) -> say_codes_def r m; map_whole_def r.c_rows r.c_cols r.codes | Unfit -> ()) end else ()
  | _ -> ()
let rec (some_code_maps_was @ total) (n : t) (l : t list) : {u : unit | match some_code_maps n l with Read (r, m) -> say_code_maps r m === l && size r = (if n <= 0Z then 0Z else n) && codes_whole r | Unfit -> true} =
  some_code_maps_def n l; if n <= 0Z then begin say_code_maps_def [] l; size_def ([] : codes list); codes_whole_def [] end
  else begin code_map_was l; match a_code_map l with
    | Read (r, k) -> some_code_maps_was (n - 1Z) k; (match some_code_maps (n - 1Z) k with Read (s, m) -> say_code_maps_def (r :: s) m; size_def (r :: s); codes_whole_def (r :: s) | Unfit -> ())
    | Unfit -> () end
[@@decreases if n < 0Z then 0Z else n]
let (code_maps_was @ total) (l : t list) : {u : unit | match code_maps l with Read (r, m) -> size r :: say_code_maps r m === l && codes_whole r | Unfit -> true} =
  code_maps_def l; match l with n :: rest -> some_code_maps_was n rest | [] -> ()

(* The numbers of a line that is a question are those of [words_of]. *)
let (read_was @ total) (l : t list) : {u : unit | match read l with Some q -> words_of q === l && is_whole q | None -> true} =
  read_def l;
  match l with
  | [] -> ()
  | what :: rest ->
    (match read l with Some q -> words_of_def q; is_whole_def q | None -> ());
    if what = 1Z then (match rest with _ :: r -> an_outline_was r; (match an_outline r with Read (_, m) -> bodies_was m | Unfit -> ()) | [] -> ())
    else if what = 2Z then
      (match rest with
       | _ :: _ :: partial :: pick :: unnamed :: r -> choice_def partial; choice_def pick; choice_def unnamed; list_was r;
         (match features r with Read (_, m) -> list_was m; (match features m with Read (_, k) -> bodies_was k | Unfit -> ()) | Unfit -> ())
       | _ -> ())
    else if what = 3Z then
      (match rest with
       | _ :: f :: _ :: _ :: _ :: _ :: r -> choice_def f; map_was r; (match a_map r with Read (_, m) -> map_was m; (match a_map m with Read (_, k) -> pixel_bodies_was k | Unfit -> ()) | Unfit -> ())
       | _ -> ())
    else if what = 4Z then (match rest with a :: b :: r -> choice_def a; choice_def b; shares_was r | _ -> ())
    else if what = 5Z then (match rest with _ :: b :: r -> choice_def b; bodies_was r | _ -> ())
    else if what = 6Z then (match rest with _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: r -> code_maps_was r | _ -> ())
    else (match rest with _ :: _ :: _ :: _ :: r -> bodies_was r | _ -> ())

(* {1 What is written is read}  So a line that is no question has numbers that no question has. *)

let rec (points_back @ total) (r : run) (m : t list) : {u : unit | points (size r) (say_points r m) === Read (r, m)} =
  size_def r; size_up r; say_points_def r m; points_def (size r) (say_points r m); match r with [] -> () | _ :: rest -> size_up rest; points_back rest m
let (run_back @ total) (r : run) (m : t list) : {u : unit | a_run (size r :: say_points r m) === Read (r, m)} = size_up r; points_back r m; a_run_def (size r :: say_points r m)
let rec (runs_back @ total) (l : runs) (m : t list) : {u : unit | some_runs (size l) (say_runs l m) === Read (l, m)} =
  size_def l; size_up l; say_runs_def l m; some_runs_def (size l) (say_runs l m); match l with [] -> () | r :: rest -> size_up rest; runs_back rest m; run_back r (say_runs rest m)
let (a_runs_back @ total) (l : runs) (m : t list) : {u : unit | a_runs (size l :: say_runs l m) === Read (l, m)} = size_up l; runs_back l m; a_runs_def (size l :: say_runs l m)
let rec (outlines_back @ total) (l : outline) (m : t list) : {u : unit | some_outlines (size l) (say_outline l m) === Read (l, m)} =
  size_def l; size_up l; say_outline_def l m; some_outlines_def (size l) (say_outline l m); match l with [] -> () | r :: rest -> size_up rest; outlines_back rest m; a_runs_back r (say_outline rest m)
let (an_outline_back @ total) (l : outline) (m : t list) : {u : unit | an_outline (size l :: say_outline l m) === Read (l, m)} = size_up l; outlines_back l m; an_outline_def (size l :: say_outline l m)
let rec (some_bodies_back @ total) (l : outline list) (m : t list) : {u : unit | some_bodies (size l) (say_bodies l m) === Read (l, m)} =
  size_def l; size_up l; say_bodies_def l m; some_bodies_def (size l) (say_bodies l m); match l with [] -> () | r :: rest -> size_up rest; some_bodies_back rest m; an_outline_back r (say_bodies rest m)
let (bodies_back @ total) (l : outline list) (m : t list) : {u : unit | outlines (size l :: say_bodies l m) === Read (l, m)} = size_up l; some_bodies_back l m; outlines_def (size l :: say_bodies l m)
let (feature_back @ total) (f : feature) (m : t list) : {u : unit | a_feature (say_feature f m) === Read (f, m)} =
  say_feature_def f m; a_feature_def (say_feature f m); match f.shape with Line l -> a_runs_back l m | Outline o -> an_outline_back o m
let rec (some_features_back @ total) (l : feature list) (m : t list) : {u : unit | some_features (size l) (say_features l m) === Read (l, m)} =
  size_def l; size_up l; say_features_def l m; some_features_def (size l) (say_features l m); match l with [] -> () | r :: rest -> size_up rest; some_features_back rest m; feature_back r (say_features rest m)
let (list_back @ total) (f : features) (m : t list) : {u : unit | features (say_list f m) === Read (f, m)} =
  say_list_def f m; features_def (say_list f m); match f with Absent -> () | Present l -> size_up l; some_features_back l m
let rec (numbers_back @ total) (l : t list) (m : t list) : {u : unit | numbers (size l) (say_numbers l m) === Read (l, m)} =
  size_def l; size_up l; say_numbers_def l m; numbers_def (size l) (say_numbers l m); match l with [] -> () | _ :: rest -> size_up rest; numbers_back rest m
let (counted_back @ total) (l : t list) (m : t list) : {u : unit | counted (size l :: say_numbers l m) === Read (l, m)} = size_up l; numbers_back l m; counted_def (size l :: say_numbers l m)
let (mark_back @ total) (v : t option) (m : t list) : {u : unit | a_mark (say_mark v m) === Read (v, m)} = say_mark_def v m; a_mark_def (say_mark v m)
let (map_back @ total) (r : {r : map | map_whole r.rows r.cols r.values}) (m : t list) : {u : unit | a_map (say_map r m) === Read (r, m)} =
  map_whole_def r.rows r.cols r.values; say_map_def r m; a_map_def (say_map r m); mark_back r.marked (say_numbers r.values m); numbers_back r.values m
let rec (pixels_back @ total) (l : pixel list) (m : t list) : {u : unit | pixels (size l) (say_pixels l m) === Read (l, m)} =
  size_def l; size_up l; say_pixels_def l m; pixels_def (size l) (say_pixels l m); match l with [] -> () | _ :: rest -> size_up rest; pixels_back rest m
let (body_back @ total) (b : body) (m : t list) : {u : unit | a_body (say_body b m) === Read (b, m)} =
  say_body_def b m; a_body_def (say_body b m); match b with Pixels l -> size_up l; pixels_back l m | Drawn o -> an_outline_back o m
let rec (some_pixel_bodies_back @ total) (l : body list) (m : t list) : {u : unit | some_pixel_bodies (size l) (say_pixel_bodies l m) === Read (l, m)} =
  size_def l; size_up l; say_pixel_bodies_def l m; some_pixel_bodies_def (size l) (say_pixel_bodies l m); match l with [] -> () | r :: rest -> size_up rest; some_pixel_bodies_back rest m; body_back r (say_pixel_bodies rest m)
let (pixel_bodies_back @ total) (l : body list) (m : t list) : {u : unit | pixel_bodies (size l :: say_pixel_bodies l m) === Read (l, m)} = size_up l; some_pixel_bodies_back l m; pixel_bodies_def (size l :: say_pixel_bodies l m)
let (share_back @ total) (s : shares) (m : t list) : {u : unit | a_share (say_shares s m) === Read (s, m)} =
  say_shares_def s m; a_share_def (say_shares s m); let c = size s.krz :: say_numbers s.krz m in let b = size s.kr :: say_numbers s.kr c in counted_back s.krz m; counted_back s.kr c; counted_back s.k b
let rec (some_shares_back @ total) (l : shares list) (m : t list) : {u : unit | some_shares (size l) (say_all_shares l m) === Read (l, m)} =
  size_def l; size_up l; say_all_shares_def l m; some_shares_def (size l) (say_all_shares l m); match l with [] -> () | r :: rest -> size_up rest; some_shares_back rest m; share_back r (say_all_shares rest m)
let (shares_back @ total) (l : shares list) (m : t list) : {u : unit | all_shares_of (size l :: say_all_shares l m) === Read (l, m)} = size_up l; some_shares_back l m; all_shares_of_def (size l :: say_all_shares l m)
let (code_map_back @ total) (r : {r : codes | map_whole r.c_rows r.c_cols r.codes}) (m : t list) : {u : unit | a_code_map (say_codes r m) === Read (r, m)} =
  map_whole_def r.c_rows r.c_cols r.codes; say_codes_def r m; a_code_map_def (say_codes r m); numbers_back r.codes m
let rec (some_code_maps_back @ total) (l : {l : codes list | codes_whole l}) (m : t list) : {u : unit | some_code_maps (size l) (say_code_maps l m) === Read (l, m)} =
  codes_whole_def l; size_def l; size_up l; say_code_maps_def l m; some_code_maps_def (size l) (say_code_maps l m); match l with [] -> () | r :: rest -> size_up rest; some_code_maps_back rest m; code_map_back r (say_code_maps rest m)
let (code_maps_back @ total) (l : {l : codes list | codes_whole l}) (m : t list) : {u : unit | code_maps (size l :: say_code_maps l m) === Read (l, m)} = size_up l; some_code_maps_back l m; code_maps_def (size l :: say_code_maps l m)

let (read_back @ total) (q : {q : question | is_whole q}) : {u : unit | read (words_of q) === Some q} =
  is_whole_def q; words_of_def q; read_def (words_of q); choice_def 0Z; choice_def 1Z;
  match q with
  | Drainage q -> let r = size q.d_bodies :: say_bodies q.d_bodies [] in bodies_back q.d_bodies []; an_outline_back q.lines r
  | Type q -> let r = size q.t_bodies :: say_bodies q.t_bodies [] in bodies_back q.t_bodies []; list_back q.canals r; list_back q.rivers (say_list q.canals r)
  | Largest q -> let r = size q.l_bodies :: say_pixel_bodies q.l_bodies [] in pixel_bodies_back q.l_bodies []; map_back q.catchments r; map_back q.orders (say_map q.catchments r)
  | Years q -> shares_back q.y_bodies []
  | Corner q -> bodies_back q.c_bodies []
  | Water q -> code_maps_back q.maps []
  | Watersheds q -> bodies_back q.watersheds []
