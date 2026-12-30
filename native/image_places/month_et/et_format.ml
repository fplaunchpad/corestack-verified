(* A line says a question exactly when it is written for it: [et_in (et_words c)] is [c], and a line in which [c] is read is [et_words c]. *)
open Bigint
open Word_spec
open Asked_spec
open Pet_asked
open Day_asked
open Reading_laws
open Et_asked

(* {1 The trees}  Their words are those of month for a question that has nothing else. *)

let[@def] only_trees (stored : Sheet_spec.given list) : Chain_spec.chain =
  { Chain_spec.way = 0Z; w2 = 0Z; w3 = 0Z; w4 = 0Z; w5 = 0Z; how = 0Z; to_right = 0Z; upward = 0Z; leave = false; scale = { a = 0Z; b = 0Z }; side = 0Z; scenes = []; weathers = []; stored }
let (tail_there @ total) (c : {c : et | Sheet_spec.all_given c.stored}) : {u : unit | Chain_spec.trees_in (put_tail c) === Some c.stored} =
  let b = only_trees c.stored in only_trees_def c.stored; put_tail_def c; Chain_spec.put_trees_def b; Chain_spec.has_room_def b; Chain_spec.weathers_even_def 0Z []; Format_laws.trees_all b
let (tail_back @ total) (c : et) (l : word list) : {u : unit | match Chain_spec.trees_in l with Some g -> l === put_tail { c with stored = g } && Sheet_spec.all_given g | None -> true} =
  let b = only_trees [] in only_trees_def []; Format_laws.trees_all_back b l;
  match Chain_spec.trees_in l with None -> () | Some g -> Chain_spec.put_trees_def { b with Chain_spec.stored = g }; put_tail_def { c with stored = g }

(* {1 The lists} *)

let (after_there @ total) (b : et) (c : {c : et | has_place c && b.block === c.block}) : {u : unit | after_scenes_in b (put_after_scenes c) === Some { b with weather = c.weather; stored = c.stored }} =
  has_place_def c; put_after_scenes_def c; after_scenes_in_def b (put_after_scenes c); Day_format.weather_there (cells_of c.block) c.weather (put_tail c); tail_there c
let (after_back @ total) (b : et) (l : word list) : {u : unit | match after_scenes_in b l with Some c -> l === put_after_scenes c && has_place c && c === { b with weather = c.weather; stored = c.stored } | None -> true} =
  after_scenes_in_def b l;
  match after_scenes_in b l with
  | None -> ()
  | Some c ->
    put_after_scenes_def c; has_place_def c;
    (match l with
      | Word (Some n) :: r -> Day_format.weather_back (cells_of b.block) n r; (match take_weather (cells_of b.block) n r with Some g -> tail_back c g.behind_weather | None -> ())
      | _ -> ())
let (scenes_and_there @ total) (b : et) (c : {c : et | has_place c && b.block === c.block}) : {u : unit | lists_in b (put_lists c) === Some { b with scenes = c.scenes; weather = c.weather; stored = c.stored }} =
  put_lists_def c; lists_in_def b (put_lists c); Format_laws.scenes_there c.scenes (put_after_scenes c); after_there { b with scenes = c.scenes } c
let (scenes_and_back @ total) (b : et) (l : word list) :
    {u : unit | match lists_in b l with Some c -> l === put_lists c && has_place c && c === { b with scenes = c.scenes; weather = c.weather; stored = c.stored } | None -> true} =
  lists_in_def b l;
  match lists_in b l with
  | None -> ()
  | Some c ->
    put_lists_def c;
    (match l with
      | Word (Some n) :: r ->
        Format_laws.scenes_back n r; (match Chain_spec.take_scenes n r with Some g -> after_back { b with scenes = g.Chain_spec.scenes_ } g.Chain_spec.behind_scenes | None -> ())
      | _ -> ())

(* {1 The whole line} *)

let (et_is_read @ total) (c : {c : et | has_place c}) : {u : unit | et_in (et_words c) === Some c} =
  et_words_def c; put_block_def c.block (flag_word c.degree :: flag_word c.leave :: Word (Some c.scale.a) :: Word (Some c.scale.b) :: put_lists c); et_in_def (et_words c); flag_is c.degree; flag_is c.leave;
  scenes_and_there { c with scenes = []; weather = []; stored = [] } c
let (line_is_written @ total) (l : word list) : {u : unit | match et_in l with Some c -> l === et_words c && has_place c | None -> true} =
  et_in_def l;
  match et_in l with
  | None -> ()
  | Some c ->
    et_words_def c; put_block_def c.block (flag_word c.degree :: flag_word c.leave :: Word (Some c.scale.a) :: Word (Some c.scale.b) :: put_lists c);
    (match l with
      | Word (Some way) :: Word (Some w2) :: Word (Some w3) :: Word (Some w4) :: Word (Some w5) :: Word (Some how) :: Word (Some x) :: Word (Some y)
        :: Word (Some first_column) :: Word (Some first_row) :: Word (Some width) :: Word (Some height) :: d :: e :: Word (Some a) :: Word (Some b) :: r ->
        flag_back d; flag_back e;
        (match flag_in d, flag_in e with
          | Some degree, Some leave -> scenes_and_back { way; w2; w3; w4; w5; how; x; y; block = { first_column; first_row; width; height }; degree; leave; scale = { a; b }; scenes = []; weather = []; stored = [] } r
          | _ -> ())
      | _ -> ())
