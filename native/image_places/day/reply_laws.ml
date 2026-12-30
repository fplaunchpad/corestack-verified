(* Laws for a reader about the reply that is given out, and about the words of the definition that the other laws use: which reply a refused question has, which forests, lists and images are
   looked at, when a line is a question, what the words of a line are, and how a figure is rounded. *)
open Bigint

(* {1 The reply} *)

(* A question that is refused has the name of its refusal alone, and no figure. *)
let (refused_alone @ total) (c : {c : Day_asked.day | Day_spec.refusal c <> 0Z}) : {u : unit | Question_spec.answer c === [ Some (Day_spec.refusal c) ]} =
  Question_spec.answer_def c; Cell_spec.refuse_def (Day_spec.refusal c)
(* A line that is no question has 2 alone. *)
let (no_question @ total) (l : {l : Word_spec.word list | Day_asked.day_in l === None}) : {u : unit | Question_spec.reply l === [ Some 2Z ]} = Question_spec.reply_def l; Cell_spec.refuse_def 2Z

(* {1 The forests}  The forests of the question are those that the pixel is led through: all of them, in their order, each with its own zone and all of its trees. *)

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
let[@def] rec same_forests (l : Sheet_spec.given_forest list) (m : Asked_spec.forest list) : bool =
  match l, m with [], [] -> true | g :: l, f :: m -> f.Asked_spec.zone = g.Sheet_spec.of_zone && same_trees g.Sheet_spec.given f.Asked_spec.trees && same_forests l m | _ -> false
let rec (nodes_same @ total) (l : Asked_spec.node list) : {u : unit | same_nodes l l} = same_nodes_def l l; match l with [] -> () | v :: r -> same_node_def v v; nodes_same r
let rec (trees_same @ total) (l : Sheet_spec.given list) : {u : unit | same_trees l (Sheet_spec.trees_of l)} =
  Sheet_spec.trees_of_def l; same_trees_def l (Sheet_spec.trees_of l); match l with [] -> () | g :: r -> Sheet_spec.tree_of_def g; same_tree_def g (Sheet_spec.tree_of g); nodes_same (Sheet_spec.tree_of g).Asked_spec.nodes; trees_same r
let rec (forests_same @ total) (l : Sheet_spec.given_forest list) : {u : unit | same_forests l (Sheet_spec.forests_of l)} =
  Sheet_spec.forests_of_def l; same_forests_def l (Sheet_spec.forests_of l); match l with [] -> () | g :: r -> trees_same g.Sheet_spec.given; forests_same r
let (forests_are @ total) (c : Day_asked.day) : {u : unit | same_forests c.Day_asked.stock (Day_asked.forests_said c)} = Day_asked.forests_said_def c; forests_same c.Day_asked.stock

(* {1 The lists and the hours of an image} *)

let[@def] rec with_front (l : t option list list) (r : t option list list) : t option list list = match l with [] -> r | v :: l -> v :: with_front l r
let[@def] rec how_many (l : t option list list) : t = match l with [] -> 0Z | _ :: r -> 1Z + how_many r
(* Quantity [k] is the list that has [k] lists in front of it. *)
let rec (list_is @ total) (l : t option list list) (v : t option list) (r : t option list list) : {u : unit | Day_spec.list_at (how_many l) (with_front l (v :: r)) === v && 0Z <= how_many l} =
  how_many_def l; with_front_def l (v :: r); Day_spec.list_at_def (how_many l) (with_front l (v :: r)); match l with [] -> () | _ :: l -> list_is l v r
(* Without an image there is none of the day, and one alone is of the day when it is of the 24 hours. *)
let (image_is @ total) (time : t) (i : Day_asked.sheets) :
    {u : unit | not (Day_spec.has_image time []) && Day_spec.has_image time [ i ] === (time - 43_200_000Z <= i.Day_asked.at && i.Day_asked.at < time + 43_200_000Z)} =
  Day_spec.has_image_def time []; Day_spec.has_image_def time [ i ]; Day_spec.is_near_def time i.Day_asked.at

(* {1 The words of a line} *)

(* A question can be written when each image has 17 lists with [n] numbers, one for each cell of the block, and each stored text has characters from 0 to 255. *)
let[@def] rec long (l : t option list) : t = match l with [] -> 0Z | _ :: r -> 1Z + long r
let[@def] rec all_long (n : t) (l : t option list list) : bool = match l with [] -> true | v :: r -> long v = n && all_long n r
let[@def] rec images_long (n : t) (l : Day_asked.sheets list) : bool = match l with [] -> true | i :: r -> how_many i.Day_asked.stored = 17Z && all_long n i.Day_asked.stored && images_long n r
let[@def] rec signs_fine (l : int list) : bool = match l with [] -> true | v :: r -> 0Z <= of_int v && of_int v <= 255Z && signs_fine r
let[@def] rec texts_fine (l : Sheet_spec.given list) : bool = match l with [] -> true | g :: r -> (match g with Sheet_spec.Listed _ -> true | Sheet_spec.Stored w -> signs_fine w) && texts_fine r
let[@def] rec stock_fine (l : Sheet_spec.given_forest list) : bool = match l with [] -> true | g :: r -> texts_fine g.Sheet_spec.given && stock_fine r
let rec (long_is @ total) (l : t option list) : {u : unit | long l = Pet_asked.many_values l} = long_def l; Pet_asked.many_values_def l; match l with [] -> () | _ :: r -> long_is r
let rec (all_long_is @ total) (n : t) (l : t option list list) : {u : unit | all_long n l === Day_asked.lists_full n l} = all_long_def n l; Day_asked.lists_full_def n l; match l with [] -> () | v :: r -> long_is v; all_long_is n r
let rec (how_many_is @ total) (l : t option list list) : {u : unit | how_many l = Asked_spec.many l} = how_many_def l; Reading_laws.many_none l; match l with [] -> () | v :: r -> Reading_laws.many_step v r; how_many_is r
let rec (images_long_is @ total) (n : t) (l : Day_asked.sheets list) : {u : unit | images_long n l === Day_asked.weather_full n l} =
  images_long_def n l; Day_asked.weather_full_def n l; match l with [] -> () | i :: r -> how_many_is i.Day_asked.stored; all_long_is n i.Day_asked.stored; images_long_is n r
let rec (signs_are @ total) (l : int list) : {u : unit | signs_fine l === Sheet_spec.all_characters l} = signs_fine_def l; Sheet_spec.all_characters_def l; match l with [] -> () | v :: r -> Sheet_spec.is_character_def (of_int v); signs_are r
let rec (texts_are @ total) (l : Sheet_spec.given list) : {u : unit | texts_fine l === Sheet_spec.all_given l} =
  texts_fine_def l; Sheet_spec.all_given_def l; match l with [] -> () | g :: r -> Sheet_spec.is_given_def g; (match g with Sheet_spec.Listed _ -> () | Sheet_spec.Stored w -> signs_are w); texts_are r
let rec (stock_is @ total) (l : Sheet_spec.given_forest list) : {u : unit | stock_fine l === Sheet_spec.stock_given l} = stock_fine_def l; Sheet_spec.stock_given_def l; match l with [] -> () | g :: r -> texts_are g.Sheet_spec.given; stock_is r
let (full_is @ total) (c : Day_asked.day) :
    {u : unit | let b = c.Day_asked.block in let n = if b.Pet_asked.width <= 0Z || b.Pet_asked.height <= 0Z then 0Z else b.Pet_asked.width * b.Pet_asked.height in
      Day_asked.is_full c === (images_long n c.Day_asked.weather && stock_fine c.Day_asked.stock)} =
  Day_asked.is_full_def c; let b = c.Day_asked.block in Pet_asked.cells_of_def b; images_long_is (Pet_asked.cells_of b) c.Day_asked.weather; stock_is c.Day_asked.stock
(* The order of the words up to the lists, and what the three flags are: 1 for `degree`, for `code` and for `leave`. *)
let (words_are @ total) (c : Day_asked.day) :
    {u : unit | let w (v : t) = Word_spec.Word (Some v) in let flag (b : bool) = w (if b then 1Z else 0Z) in let p = c.Day_asked.bands in let b = c.Day_asked.block in
      Day_asked.day_words c === w c.Day_asked.time :: Word_spec.Word p.Day_asked.b1 :: Word_spec.Word p.Day_asked.b2 :: Word_spec.Word p.Day_asked.b3 :: Word_spec.Word p.Day_asked.b4 :: Word_spec.Word p.Day_asked.b5
        :: Word_spec.Word p.Day_asked.b6 :: Word_spec.Word p.Day_asked.b7 :: Word_spec.Word p.Day_asked.heat :: Pet_asked.put_spot c.Day_asked.spot (
          w b.Pet_asked.first_column :: w b.Pet_asked.first_row :: w b.Pet_asked.width :: w b.Pet_asked.height :: flag c.Day_asked.degree :: flag c.Day_asked.code :: flag c.Day_asked.leave
          :: w c.Day_asked.scale.Asked_spec.a :: w c.Day_asked.scale.Asked_spec.b :: w (Asked_spec.many c.Day_asked.weather) :: Day_asked.put_weather c.Day_asked.weather (Day_asked.put_shape c.Day_asked.area (
            w (Asked_spec.many c.Day_asked.zones) :: Day_asked.put_zones c.Day_asked.zones (w (Asked_spec.many c.Day_asked.stock) :: Sheet_spec.put_forests c.Day_asked.stock []))))} =
  Day_asked.day_words_def c; Day_asked.put_most_def c; Day_asked.put_bands_def c.Day_asked.bands (Pet_asked.put_spot c.Day_asked.spot (Day_asked.put_most c));
  Asked_spec.flag_word_def c.Day_asked.degree; Asked_spec.flag_word_def c.Day_asked.code; Asked_spec.flag_word_def c.Day_asked.leave

(* {1 Rounding}  [n] is the whole number nearest to p / q, and a half goes up. *)

let (rounded @ total) (p : t) (q : {q : t | 0Z < q}) : {u : unit | let n = Cell_spec.nearest p q in 2Z * p - q < 2Z * (n * q) && 2Z * (n * q) <= 2Z * p + q} = Place_laws.nearest_is p q; Plain.is_nearest_def p q (Cell_spec.nearest p q)
