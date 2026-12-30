(* The question `a month of evapotranspiration` of rule_11.md, section 6, and how a line says it. Definition, and shared by both statements: [et_words] is the format, and the laws
   say that [et_in] finds the question of a line exactly when the line is written like this for it. The scenes are those of native/image_chains_2/month, the block is that of
   ../pet, a weather image that of ../day, and the scale, the flags and the trees are those of native/stored_forest. *)
open Bigint
open Word_spec
open Asked_spec
open Pet_asked
open Day_asked

(* [way] to [how] are the six numbers that native/images has for a list of windows. [x] is the longitude and [y] the latitude of the pixel, in billionths of a degree.
   [degree] is [cells] = degree, and [leave] is [short] = leave. *)
type et =
  { way : t; w2 : t; w3 : t; w4 : t; w5 : t; how : t; x : t; y : t; block : block; degree : bool; leave : bool; scale : scale; scenes : Chain_spec.scene list; weather : sheets list; stored : Sheet_spec.given list }

(* {1 Writing}  A list has its number in front. *)

let[@def] put_tail (c : et) : word list = Word (Some (many c.stored)) :: Sheet_spec.put_trees c.stored []
let[@def] put_after_scenes (c : et) : word list = Word (Some (many c.weather)) :: put_weather c.weather (put_tail c)
let[@def] put_lists (c : et) : word list = Word (Some (many c.scenes)) :: Chain_spec.put_scenes c.scenes (put_after_scenes c)
let[@def] put_block (b : block) (l : word list) : word list = Word (Some b.first_column) :: Word (Some b.first_row) :: Word (Some b.width) :: Word (Some b.height) :: l
(* The words of a question. *)
let[@def] et_words (c : et) : word list =
  Word (Some c.way) :: Word (Some c.w2) :: Word (Some c.w3) :: Word (Some c.w4) :: Word (Some c.w5) :: Word (Some c.how) :: Word (Some c.x) :: Word (Some c.y)
  :: put_block c.block (flag_word c.degree :: flag_word c.leave :: Word (Some c.scale.a) :: Word (Some c.scale.b) :: put_lists c)
(* A line has room for 17 lists in each weather image, each with one number for each cell of the block, and for characters in each text. *)
let[@def] has_place (c : et) : bool = weather_full (cells_of c.block) c.weather && Sheet_spec.all_given c.stored

(* {1 Reading} *)

(* The question [c] with the weather and the trees of [l]. The trees are the last list, so nothing may be behind them. *)
let[@def] after_scenes_in (c : et) (l : word list) : et option =
  match l with
  | Word (Some n) :: r ->
    (match take_weather (cells_of c.block) n r with
      | Some g -> (match Chain_spec.trees_in g.behind_weather with Some stored -> Some { c with weather = g.weather_; stored } | None -> None)
      | None -> None)
  | _ -> None
let[@def] lists_in (c : et) (l : word list) : et option =
  match l with
  | Word (Some n) :: r -> (match Chain_spec.take_scenes n r with Some g -> after_scenes_in { c with scenes = g.Chain_spec.scenes_ } g.Chain_spec.behind_scenes | None -> None)
  | _ -> None
(* The question of a line, or none. *)
let[@def] et_in (l : word list) : et option =
  match l with
  | Word (Some way) :: Word (Some w2) :: Word (Some w3) :: Word (Some w4) :: Word (Some w5) :: Word (Some how) :: Word (Some x) :: Word (Some y)
    :: Word (Some first_column) :: Word (Some first_row) :: Word (Some width) :: Word (Some height) :: d :: e :: Word (Some a) :: Word (Some b) :: r ->
    (match flag_in d, flag_in e with
      | Some degree, Some leave -> lists_in { way; w2; w3; w4; w5; how; x; y; block = { first_column; first_row; width; height }; degree; leave; scale = { a; b }; scenes = []; weather = []; stored = [] } r
      | _ -> None)
  | _ -> None
