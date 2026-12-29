(* What a line says, and the question that it asks. Definition, and shared by both statements: [written] is the format, and the laws say that [reading] finds the
   sheet of a line exactly when the line is [written] for it. A sheet is a question in which each tree is given as its list of nodes or as its stored text. *)
open Bigint
open Word_spec
open Asked_spec

type given = Listed of tree | Stored of Stored_spec.signs
type given_forest = { of_zone : t; given : given list }
type sheet = { short : bool; sizes : scale; at : t; field : place; near : t list; days : image list; stock : given_forest list; seen : pixel list }

(* {1 The question}  A stored text stands for the list of nodes that it says. One of another form stands for a list without nodes, which is no tree. *)

let[@def] tree_of (g : given) : tree = match g with Listed v -> v | Stored w -> (match Stored_spec.nodes_said w with Some nodes -> { nodes } | None -> { nodes = [] })
let[@def] rec trees_of (l : given list) : tree list = match l with [] -> [] | g :: r -> let v = tree_of g in v :: trees_of r
let[@def] rec forests_of (l : given_forest list) : forest list = match l with [] -> [] | g :: r -> { zone = g.of_zone; trees = trees_of g.given } :: forests_of r
let[@def] question_of (s : sheet) : question =
  { leave = s.short; scale = s.sizes; time = s.at; place = s.field; zones = s.near; images = s.days; forests = forests_of s.stock; pixels = s.seen }

(* {1 Writing}  A list of nodes has its number in front. A text has -1 in front, then the number of its characters, and each as a number. *)

let[@def] rec put_text (n : Stored_spec.signs) (l : word list) : word list = match n with [] -> l | c :: r -> Word (Some (of_int c)) :: put_text r l
let[@def] put_given (g : given) (l : word list) : word list =
  match g with Listed v -> Word (Some (many v.nodes)) :: put_nodes v.nodes l | Stored w -> Word (Some (-1Z)) :: Word (Some (many w)) :: put_text w l
let[@def] rec put_trees (n : given list) (l : word list) : word list = match n with [] -> l | v :: r -> put_given v (put_trees r l)
let[@def] rec put_forests (n : given_forest list) (l : word list) : word list =
  match n with [] -> l | v :: r -> Word (Some v.of_zone) :: Word (Some (many v.given)) :: put_trees v.given (put_forests r l)
(* The four lists of a sheet, each with its number in front. *)
let[@def] put_lists (s : sheet) : word list =
  Word (Some (many s.near)) :: put_numbers s.near (Word (Some (many s.days)) :: put_images s.days (Word (Some (many s.stock)) :: put_forests s.stock (Word (Some (many s.seen)) :: put_pixels s.seen [])))
(* The words of a sheet. *)
let[@def] written (s : sheet) : word list =
  flag_word s.short :: Word (Some s.sizes.a) :: Word (Some s.sizes.b) :: Word (Some s.at) :: Word (Some s.field.left) :: Word (Some s.field.right) :: Word (Some s.field.below) :: Word (Some s.field.above) :: put_lists s

(* A character is one of the numbers 0 to 255. *)
let[@def] is_character (v : t) : bool = 0Z <= v && v <= 255Z
let[@def] rec all_characters (w : Stored_spec.signs) : bool = match w with [] -> true | c :: r -> is_character (of_int c) && all_characters r
let[@def] is_given (g : given) : bool = match g with Listed _ -> true | Stored w -> all_characters w
let[@def] rec all_given (l : given list) : bool = match l with [] -> true | g :: r -> is_given g && all_given r
let[@def] rec stock_given (l : given_forest list) : bool = match l with [] -> true | g :: r -> all_given g.given && stock_given r
(* A line has room for this sheet: 17 quantities in each weather image, and characters in each text. *)
let[@def] is_whole (s : sheet) : bool = images_even s.days && stock_given s.stock

(* {1 Reading}  A part, and the words behind it. *)

type got_text = { text_ : Stored_spec.signs; behind_text : word list }
type got_given = { given_ : given; behind_given : word list }
type got_trees = { trees_ : given list; behind_trees : word list }
type got_forests = { forests_ : given_forest list; behind_forests : word list }

let[@def] rec take_text (front : Stored_spec.signs) (n : t) (l : word list) : got_text option =
  if n = 0Z then Some { text_ = onto front []; behind_text = l }
  else match l with Word (Some v) :: r -> if is_character v then (match to_int_opt v with Some c -> take_text (c :: front) (n - 1Z) r | None -> None) else None | _ -> None
let[@def] take_given (l : word list) : got_given option =
  match l with
  | Word (Some k) :: r ->
    if k = -1Z then
      (match r with Word (Some n) :: r -> (match take_text [] n r with Some g -> Some { given_ = Stored g.text_; behind_given = g.behind_text } | None -> None) | _ -> None)
    else (match take_nodes [] k r with Some g -> Some { given_ = Listed { nodes = g.nodes_ }; behind_given = g.behind_nodes } | None -> None)
  | _ -> None
let[@def] rec take_trees (front : given list) (n : t) (l : word list) : got_trees option =
  if n <= 0Z then (if n = 0Z then Some { trees_ = onto front []; behind_trees = l } else None)
  else match take_given l with Some g -> take_trees (g.given_ :: front) (n - 1Z) g.behind_given | None -> None
[@@decreases if n <= 0Z then 0Z else n]
let[@def] rec take_forests (front : given_forest list) (n : t) (l : word list) : got_forests option =
  if n <= 0Z then (if n = 0Z then Some { forests_ = onto front []; behind_forests = l } else None)
  else match l with
    | Word (Some of_zone) :: Word (Some k) :: r -> (match take_trees [] k r with Some g -> take_forests ({ of_zone; given = g.trees_ } :: front) (n - 1Z) g.behind_trees | None -> None)
    | _ -> None
[@@decreases if n <= 0Z then 0Z else n]
let[@def] counted_forests (l : word list) : got_forests option = match l with Word (Some n) :: r -> take_forests [] n r | _ -> None

(* The sheet with the arguments of [s] and the lists of [l]. *)
let[@def] lists_in (s : sheet) (l : word list) : sheet option =
  match counted_numbers l with
  | Some z ->
    (match counted_images z.behind_numbers with
      | Some i ->
        (match counted_forests i.behind_images with
          | Some f -> (match counted_pixels f.behind_forests with Some seen -> Some { s with near = z.numbers_; days = i.images_; stock = f.forests_; seen } | None -> None)
          | None -> None)
      | None -> None)
  | None -> None
(* The sheet of a line, or none. *)
let[@def] reading (l : word list) : sheet option =
  match l with
  | s :: Word (Some a) :: Word (Some b) :: Word (Some at) :: Word (Some left) :: Word (Some right) :: Word (Some below) :: Word (Some above) :: r ->
    (match flag_in s with Some short -> lists_in { short; sizes = { a; b }; at; field = { left; right; below; above }; near = []; days = []; stock = []; seen = [] } r | None -> None)
  | _ -> None
