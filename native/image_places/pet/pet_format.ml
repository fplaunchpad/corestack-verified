(* A line says a question exactly when it is written for it, and each image has one number for each cell of the block. *)
open Bigint
open Word_spec
open Asked_spec
open Pet_asked

let (flag_is @ total) (b : bool) : {u : unit | flag_in (flag_word b) === Some b} = flag_word_def b; flag_in_def (flag_word b)
let (flag_back @ total) (w : word) : {u : unit | match flag_in w with Some b -> w === flag_word b | None -> true} = flag_in_def w; match flag_in w with Some b -> flag_word_def b | None -> ()
let rec (shots_up @ total) (l : shot list) : {u : unit | 0Z <= many_shots l} = many_shots_def l; match l with [] -> () | _ :: r -> shots_up r
let rec (values_up @ total) (l : t option list) : {u : unit | 0Z <= many_values l} = many_values_def l; match l with [] -> () | _ :: r -> values_up r
let rec (values_there @ total) (n : t option list) (l : word list) : {u : unit | take_values (many_values n) (put_values n l) === Some { values_ = n; behind_values = l }} =
  many_values_def n; put_values_def n l; take_values_def (many_values n) (put_values n l); match n with [] -> () | _ :: r -> values_up r; values_there r l
let rec (values_back @ total) (n : t) (l : word list) : {u : unit | match take_values n l with Some g -> l === put_values g.values_ g.behind_values && n = many_values g.values_ | None -> true} =
  take_values_def n l;
  match take_values n l with
  | None -> ()
  | Some g -> many_values_def g.values_; put_values_def g.values_ g.behind_values; if n = 0Z then () else (match l with Word _ :: r -> values_back (n - 1Z) r | _ -> ())
let rec (shots_there @ total) (many : t) (n : {n : shot list | are_full many n}) (l : word list) : {u : unit | take_shots many (many_shots n) (put_shots n l) === Some { shots_ = n; behind_shots = l }} =
  are_full_def many n; many_shots_def n; put_shots_def n l; take_shots_def many (many_shots n) (put_shots n l);
  match n with [] -> () | s :: r -> shots_up r; values_there s.stored (put_shots r l); shots_there many r l
let rec (shots_back @ total) (many : t) (n : t) (l : word list) :
    {u : unit | match take_shots many n l with Some g -> l === put_shots g.shots_ g.behind_shots && n = many_shots g.shots_ && are_full many g.shots_ | None -> true} =
  take_shots_def many n l;
  match take_shots many n l with
  | None -> ()
  | Some g ->
    many_shots_def g.shots_; put_shots_def g.shots_ g.behind_shots; are_full_def many g.shots_;
    if n <= 0Z then () else (match l with Word (Some _) :: Word (Some _) :: r -> values_back many r; (match take_values many r with Some v -> shots_back many (n - 1Z) v.behind_values | None -> ()) | _ -> ())
[@@decreases if n <= 0Z then 0Z else n]
let (spot_there @ total) (s : spot) (l : word list) : {u : unit | spot_in (put_spot s l) === Some { spot_ = s; behind_spot = l }} = put_spot_def s l; spot_in_def (put_spot s l)
let (spot_back @ total) (l : word list) : {u : unit | match spot_in l with Some g -> l === put_spot g.spot_ g.behind_spot | None -> true} =
  spot_in_def l; match spot_in l with Some g -> put_spot_def g.spot_ g.behind_spot | None -> ()
let (rest_there @ total) (b : pet) (c : {c : pet | blocks_full c && c === { b with block = c.block; lo = c.lo; hi = c.hi; leave = c.leave; by_days = c.by_days; of_mean = c.of_mean; least = c.least; scale = c.scale; shots = c.shots }}) :
    {u : unit | rest_in b (put_rest c) === Some c} =
  put_rest_def c; rest_in_def b (put_rest c); blocks_full_def c; flag_is c.leave; flag_is c.by_days; flag_is c.of_mean; shots_there (cells_of c.block) c.shots []
let (rest_back @ total) (b : pet) (l : word list) :
    {u : unit | match rest_in b l with
      | Some c -> l === put_rest c && blocks_full c && c.way = b.way && c.w2 = b.w2 && c.w3 = b.w3 && c.w4 = b.w4 && c.w5 = b.w5 && c.how = b.how && c.spot === b.spot
      | None -> true} =
  rest_in_def b l;
  match rest_in b l with
  | None -> ()
  | Some c ->
    put_rest_def c; blocks_full_def c;
    (match l with
      | Word (Some _) :: Word (Some _) :: Word (Some _) :: Word (Some _) :: Word (Some _) :: Word (Some _) :: e :: d :: m :: Word (Some _) :: Word (Some _) :: Word (Some _) :: Word (Some n) :: r ->
        flag_back e; flag_back d; flag_back m; shots_back (cells_of c.block) n r
      | _ -> ())
let[@def] bare (way : t) (w2 : t) (w3 : t) (w4 : t) (w5 : t) (how : t) (spot : spot) : pet =
  { way; w2; w3; w4; w5; how; spot; block = { first_column = 0Z; first_row = 0Z; width = 0Z; height = 0Z }; lo = 0Z; hi = 0Z; leave = false; by_days = false; of_mean = false; least = 0Z; scale = { a = 0Z; b = 0Z }; shots = [] }
let (pet_is_read @ total) (c : {c : pet | blocks_full c}) : {u : unit | pet_in (pet_words c) === Some c} =
  pet_words_def c; pet_in_def (pet_words c); spot_there c.spot (put_rest c); bare_def c.way c.w2 c.w3 c.w4 c.w5 c.how c.spot; rest_there (bare c.way c.w2 c.w3 c.w4 c.w5 c.how c.spot) c
let (line_is_written @ total) (l : word list) : {u : unit | match pet_in l with Some c -> l === pet_words c && blocks_full c | None -> true} =
  pet_in_def l;
  match pet_in l with
  | None -> ()
  | Some c ->
    pet_words_def c;
    (match l with
      | Word (Some way) :: Word (Some w2) :: Word (Some w3) :: Word (Some w4) :: Word (Some w5) :: Word (Some how) :: r ->
        spot_back r; (match spot_in r with Some s -> bare_def way w2 w3 w4 w5 how s.spot_; rest_back (bare way w2 w3 w4 w5 how s.spot_) s.behind_spot | None -> ())
      | _ -> ())
