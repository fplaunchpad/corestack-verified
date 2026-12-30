(* Laws for a reader about what the other laws leave to words of the definition: what a line that is no question has, which trees and which lists are looked at, what the words of a line are,
   when a question can be written, and how a figure is rounded. That a refused question has its name alone is said by [Question_laws.refused_as]. *)
open Bigint
open Et_asked
open Reader_laws

(* A line that is no question has 2 alone. *)
let (no_question @ total) (l : {l : Word_spec.word list | et_in l === None}) : {u : unit | Question_spec.reply l === [ Some 2Z ]} = Question_spec.reply_def l; Cell_spec.refuse_def 2Z

(* {1 The trees and the lists}  The trees of the question are those that each scene is led through: all of them, in their order. *)

let[@def] same_node (v : Asked_spec.node) (w : Asked_spec.node) : bool =
  match v, w with
  | Asked_spec.Leaf v, Asked_spec.Leaf w -> v = w
  | Asked_spec.Split s, Asked_spec.Split r -> s.Asked_spec.feature = r.Asked_spec.feature && s.Asked_spec.limit = r.Asked_spec.limit && s.Asked_spec.at_most = r.Asked_spec.at_most && s.Asked_spec.beyond = r.Asked_spec.beyond
  | _ -> false
let[@def] rec same_nodes (l : Asked_spec.node list) (m : Asked_spec.node list) : bool = match l, m with [], [] -> true | v :: l, w :: m -> same_node v w && same_nodes l m | _ -> false
(* A list of nodes is taken as it is, and a stored text by the nodes that it says. A text that says none stands for no node at all, which is refused as Tree. *)
let[@def] same_tree (g : Sheet_spec.given) (v : Asked_spec.tree) : bool =
  match g with Sheet_spec.Listed w -> same_nodes w.Asked_spec.nodes v.Asked_spec.nodes | Sheet_spec.Stored w -> (match Stored_spec.nodes_said w with Some nodes -> same_nodes nodes v.Asked_spec.nodes | None -> same_nodes [] v.Asked_spec.nodes)
let[@def] rec same_trees (l : Sheet_spec.given list) (m : Asked_spec.tree list) : bool = match l, m with [], [] -> true | g :: l, v :: m -> same_tree g v && same_trees l m | _ -> false
let rec (nodes_same @ total) (l : Asked_spec.node list) : {u : unit | same_nodes l l} = same_nodes_def l l; match l with [] -> () | v :: r -> same_node_def v v; nodes_same r
let rec (trees_same @ total) (l : Sheet_spec.given list) : {u : unit | same_trees l (Sheet_spec.trees_of l)} =
  Sheet_spec.trees_of_def l; same_trees_def l (Sheet_spec.trees_of l); match l with [] -> () | g :: r -> Sheet_spec.tree_of_def g; same_tree_def g (Sheet_spec.tree_of g); nodes_same (Sheet_spec.tree_of g).Asked_spec.nodes; trees_same r
let (trees_are @ total) (c : et) (s : Chain_spec.scene) :
    {u : unit | let trees = Sheet_spec.trees_of c.stored in same_trees c.stored trees && value c s === Scene_spec.value_of (Et_spec.chain_of c) trees s} = trees_same c.stored; value_def c s
let[@def] rec with_front (l : t option list list) (r : t option list list) : t option list list = match l with [] -> r | v :: l -> v :: with_front l r
(* Quantity [k] is the list that has [k] lists in front of it. *)
let rec (list_is @ total) (l : t option list list) (v : t option list) (r : t option list list) : {u : unit | list_of (size l) (with_front l (v :: r)) === v && 0Z <= size l} =
  size_def l; with_front_def l (v :: r); list_of_def (size l) (with_front l (v :: r)); match l with [] -> () | _ :: l -> list_is l v r

(* {1 The words of a line} *)

(* A question can be written when each image has 17 lists with [n] numbers, one for each cell of the block, and each stored text has characters from 0 to 255. *)
let[@def] rec all_long (n : t) (l : t option list list) : bool = match l with [] -> true | v :: r -> size v = n && all_long n r
let[@def] rec images_long (n : t) (l : Day_asked.sheets list) : bool = match l with [] -> true | i :: r -> size i.Day_asked.stored = 17Z && all_long n i.Day_asked.stored && images_long n r
let[@def] rec signs_fine (l : int list) : bool = match l with [] -> true | v :: r -> 0Z <= of_int v && of_int v <= 255Z && signs_fine r
let[@def] rec texts_fine (l : Sheet_spec.given list) : bool = match l with [] -> true | g :: r -> (match g with Sheet_spec.Listed _ -> true | Sheet_spec.Stored w -> signs_fine w) && texts_fine r
let rec (long_is @ total) (l : t option list) : {u : unit | size l = Pet_asked.many_values l} = size_def l; Pet_asked.many_values_def l; match l with [] -> () | _ :: r -> long_is r
let rec (all_long_is @ total) (n : t) (l : t option list list) : {u : unit | all_long n l === Day_asked.lists_full n l} = all_long_def n l; Day_asked.lists_full_def n l; match l with [] -> () | v :: r -> long_is v; all_long_is n r
let rec (images_long_is @ total) (n : t) (l : Day_asked.sheets list) : {u : unit | images_long n l === Day_asked.weather_full n l} =
  images_long_def n l; Day_asked.weather_full_def n l; match l with [] -> () | i :: r -> size_is i.Day_asked.stored; all_long_is n i.Day_asked.stored; images_long_is n r
let rec (signs_are @ total) (l : int list) : {u : unit | signs_fine l === Sheet_spec.all_characters l} = signs_fine_def l; Sheet_spec.all_characters_def l; match l with [] -> () | v :: r -> Sheet_spec.is_character_def (of_int v); signs_are r
let rec (texts_are @ total) (l : Sheet_spec.given list) : {u : unit | texts_fine l === Sheet_spec.all_given l} =
  texts_fine_def l; Sheet_spec.all_given_def l; match l with [] -> () | g :: r -> Sheet_spec.is_given_def g; (match g with Sheet_spec.Listed _ -> () | Sheet_spec.Stored w -> signs_are w); texts_are r
let (full_is @ total) (c : et) :
    {u : unit | let b = c.block in let n = if b.Pet_asked.width <= 0Z || b.Pet_asked.height <= 0Z then 0Z else b.Pet_asked.width * b.Pet_asked.height in has_place c === (images_long n c.weather && texts_fine c.stored)} =
  has_place_def c; let b = c.block in Pet_asked.cells_of_def b; images_long_is (Pet_asked.cells_of b) c.weather; texts_are c.stored
(* The order of the words up to the lists, and what the two flags are: 1 for `degree` and for `leave`. *)
let (words_are @ total) (c : et) :
    {u : unit | let w (v : t) = Word_spec.Word (Some v) in let flag (b : bool) = w (if b then 1Z else 0Z) in let b = c.block in
      et_words c === w c.way :: w c.w2 :: w c.w3 :: w c.w4 :: w c.w5 :: w c.how :: w c.x :: w c.y :: w b.Pet_asked.first_column :: w b.Pet_asked.first_row :: w b.Pet_asked.width :: w b.Pet_asked.height
        :: flag c.degree :: flag c.leave :: w c.scale.Asked_spec.a :: w c.scale.Asked_spec.b :: w (size c.scenes) :: Chain_spec.put_scenes c.scenes (w (size c.weather) :: Day_asked.put_weather c.weather (w (size c.stored) :: Sheet_spec.put_trees c.stored []))} =
  et_words_def c; put_block_def c.block (Asked_spec.flag_word c.degree :: Asked_spec.flag_word c.leave :: Word_spec.Word (Some c.scale.Asked_spec.a) :: Word_spec.Word (Some c.scale.Asked_spec.b) :: put_lists c);
  put_lists_def c; put_after_scenes_def c; put_tail_def c; Asked_spec.flag_word_def c.degree; Asked_spec.flag_word_def c.leave; size_is c.scenes; size_is c.weather; size_is c.stored
(* The words of a scene: its time, and its eight numbers in their order. Those of an image: its time, and its lists. *)
let (scene_words @ total) (s : Chain_spec.scene) (r : Chain_spec.scene list) (l : Word_spec.word list) :
    {u : unit | Chain_spec.put_scenes (s :: r) l === Word_spec.Word (Some s.Chain_spec.at) :: Word_spec.Word s.Chain_spec.n1 :: Word_spec.Word s.Chain_spec.n2 :: Word_spec.Word s.Chain_spec.n3 :: Word_spec.Word s.Chain_spec.n4 :: Word_spec.Word s.Chain_spec.n5
      :: Word_spec.Word s.Chain_spec.n6 :: Word_spec.Word s.Chain_spec.n7 :: Word_spec.Word s.Chain_spec.n8 :: Chain_spec.put_scenes r l} = Chain_spec.put_scenes_def (s :: r) l; Chain_spec.put_scene_def s (Chain_spec.put_scenes r l)
let (image_words @ total) (i : Day_asked.sheets) (r : Day_asked.sheets list) (l : Word_spec.word list) :
    {u : unit | Day_asked.put_weather (i :: r) l === Word_spec.Word (Some i.Day_asked.at) :: Day_asked.put_sheets i.Day_asked.stored (Day_asked.put_weather r l)} = Day_asked.put_weather_def (i :: r) l

(* {1 Rounding}  [n] is the whole number nearest to p / q, and a half goes up. *)

let (rounded @ total) (p : t) (q : {q : t | 0Z < q}) : {u : unit | let n = Cell_spec.nearest p q in 2Z * p - q < 2Z * (n * q) && 2Z * (n * q) <= 2Z * p + q} = Place_laws.nearest_is p q; Plain.is_nearest_def p q (Cell_spec.nearest p q)
