(* The question of section 3 of rule_8.md and how a line says it, for one image of Landsat and any number of its pixels. Definition, and shared by both
   statements: [written] is the format, and the laws say that [reading] finds the question of a line exactly when the line is [written] for it.

   A line can hold millions of words. What runs over it is a loop: the parts that are read are laid on a pile [front], and [onto] turns it round at the end. *)
open Bigint
open Word_spec

type scale = { a : t; b : t }
(* The columns and rows of the four centres: x1, x2, y1 and y2 of the rule. *)
type place = { left : t; right : t; below : t; above : t }
(* One quantity in the four cells. *)
type four = { lower_left : t option; lower_right : t option; upper_left : t option; upper_right : t option }
type image = { taken : t; quantities : four list }
type split = { feature : t; limit : t; at_most : t; beyond : t }
type node = Leaf of t | Split of split
type tree = { nodes : node list }
type forest = { zone : t; trees : tree list }
(* Where a pixel is, and its eight stored numbers: B1 to B7 and T. *)
type pixel = { x : t; y : t; b1 : t option; b2 : t option; b3 : t option; b4 : t option; b5 : t option; b6 : t option; b7 : t option; heat : t option }
(* [leave] is [short] = leave, and [time] is that of the pixels. *)
type question = { leave : bool; scale : scale; time : t; place : place; zones : t list; images : image list; forests : forest list; pixels : pixel list }

(* {1 Lists} *)

let[@def] rec many_from (k : t) (l : ('a : immutable_data) list) : t = match l with [] -> k | _ :: r -> many_from (k + 1Z) r
let[@def] many (l : ('a : immutable_data) list) : t = many_from 0Z l
(* The pile [front], from its last to its first, and then [l]. *)
let[@def] rec onto (front : ('a : immutable_data) list) (l : ('a : immutable_data) list) : 'a list = match front with [] -> l | v :: r -> onto r (v :: l)

(* {1 Writing}  The words of a part, and behind them [l]. *)

let[@def] flag_word (b : bool) : word = Word (Some (if b then 1Z else 0Z))
let[@def] rec put_numbers (n : t list) (l : word list) : word list = match n with [] -> l | v :: r -> Word (Some v) :: put_numbers r l
let[@def] rec put_fours (n : four list) (l : word list) : word list =
  match n with [] -> l | v :: r -> Word v.lower_left :: Word v.lower_right :: Word v.upper_left :: Word v.upper_right :: put_fours r l
let[@def] rec put_images (n : image list) (l : word list) : word list = match n with [] -> l | i :: r -> Word (Some i.taken) :: put_fours i.quantities (put_images r l)
let[@def] put_node (n : node) (l : word list) : word list =
  match n with Leaf v -> Word (Some 0Z) :: Word (Some v) :: l | Split s -> Word (Some 1Z) :: Word (Some s.feature) :: Word (Some s.limit) :: Word (Some s.at_most) :: Word (Some s.beyond) :: l
let[@def] rec put_nodes (n : node list) (l : word list) : word list = match n with [] -> l | v :: r -> put_node v (put_nodes r l)
let[@def] rec put_trees (n : tree list) (l : word list) : word list = match n with [] -> l | v :: r -> Word (Some (many v.nodes)) :: put_nodes v.nodes (put_trees r l)
let[@def] rec put_forests (n : forest list) (l : word list) : word list = match n with [] -> l | v :: r -> Word (Some v.zone) :: Word (Some (many v.trees)) :: put_trees v.trees (put_forests r l)
let[@def] rec put_pixels (n : pixel list) (l : word list) : word list =
  match n with
  | [] -> l
  | p :: r -> Word (Some p.x) :: Word (Some p.y) :: Word p.b1 :: Word p.b2 :: Word p.b3 :: Word p.b4 :: Word p.b5 :: Word p.b6 :: Word p.b7 :: Word p.heat :: put_pixels r l
(* The four lists of a question, each with its number in front. *)
let[@def] put_lists (q : question) : word list =
  Word (Some (many q.zones)) :: put_numbers q.zones (Word (Some (many q.images)) :: put_images q.images (Word (Some (many q.forests)) :: put_forests q.forests (Word (Some (many q.pixels)) :: put_pixels q.pixels [])))
(* The words of a question. *)
let[@def] written (q : question) : word list =
  flag_word q.leave :: Word (Some q.scale.a) :: Word (Some q.scale.b) :: Word (Some q.time) :: Word (Some q.place.left) :: Word (Some q.place.right) :: Word (Some q.place.below) :: Word (Some q.place.above) :: put_lists q

(* A line has room for 17 quantities in each weather image. *)
let[@def] rec images_even (l : image list) : bool = match l with [] -> true | i :: r -> many i.quantities = 17Z && images_even r
let[@def] is_even (q : question) : bool = images_even q.images

(* {1 Reading}  A part, and the words behind it. *)

type got_numbers = { numbers_ : t list; behind_numbers : word list }
type got_fours = { fours_ : four list; behind_fours : word list }
type got_images = { images_ : image list; behind_images : word list }
type got_nodes = { nodes_ : node list; behind_nodes : word list }
type got_trees = { trees_ : tree list; behind_trees : word list }
type got_forests = { forests_ : forest list; behind_forests : word list }
type got_pixels = { pixels_ : pixel list; behind_pixels : word list }

let[@def] flag_in (w : word) : bool option = match w with Word (Some v) -> if v = 0Z then Some false else if v = 1Z then Some true else None | _ -> None
let[@def] rec take_numbers (front : t list) (n : t) (l : word list) : got_numbers option =
  if n = 0Z then Some { numbers_ = onto front []; behind_numbers = l } else match l with Word (Some v) :: r -> take_numbers (v :: front) (n - 1Z) r | _ -> None
let[@def] rec take_fours (front : four list) (n : t) (l : word list) : got_fours option =
  if n = 0Z then Some { fours_ = onto front []; behind_fours = l }
  else match l with
    | Word lower_left :: Word lower_right :: Word upper_left :: Word upper_right :: r -> take_fours ({ lower_left; lower_right; upper_left; upper_right } :: front) (n - 1Z) r
    | _ -> None
let[@def] rec take_images (front : image list) (n : t) (l : word list) : got_images option =
  if n <= 0Z then (if n = 0Z then Some { images_ = onto front []; behind_images = l } else None)
  else match l with
    | Word (Some taken) :: r -> (match take_fours [] 17Z r with Some g -> take_images ({ taken; quantities = g.fours_ } :: front) (n - 1Z) g.behind_fours | None -> None)
    | _ -> None
[@@decreases if n <= 0Z then 0Z else n]
let[@def] rec take_nodes (front : node list) (n : t) (l : word list) : got_nodes option =
  if n = 0Z then Some { nodes_ = onto front []; behind_nodes = l }
  else match l with
    | Word (Some k) :: Word (Some v) :: r ->
      if k = 0Z then take_nodes (Leaf v :: front) (n - 1Z) r
      else if k = 1Z then (match r with Word (Some limit) :: Word (Some at_most) :: Word (Some beyond) :: r -> take_nodes (Split { feature = v; limit; at_most; beyond } :: front) (n - 1Z) r | _ -> None)
      else None
    | _ -> None
let[@def] rec take_trees (front : tree list) (n : t) (l : word list) : got_trees option =
  if n <= 0Z then (if n = 0Z then Some { trees_ = onto front []; behind_trees = l } else None)
  else match l with
    | Word (Some k) :: r -> (match take_nodes [] k r with Some g -> take_trees ({ nodes = g.nodes_ } :: front) (n - 1Z) g.behind_nodes | None -> None)
    | _ -> None
[@@decreases if n <= 0Z then 0Z else n]
let[@def] rec take_forests (front : forest list) (n : t) (l : word list) : got_forests option =
  if n <= 0Z then (if n = 0Z then Some { forests_ = onto front []; behind_forests = l } else None)
  else match l with
    | Word (Some zone) :: Word (Some k) :: r -> (match take_trees [] k r with Some g -> take_forests ({ zone; trees = g.trees_ } :: front) (n - 1Z) g.behind_trees | None -> None)
    | _ -> None
[@@decreases if n <= 0Z then 0Z else n]
let[@def] rec take_pixels (front : pixel list) (n : t) (l : word list) : got_pixels option =
  if n = 0Z then Some { pixels_ = onto front []; behind_pixels = l }
  else match l with
    | Word (Some x) :: Word (Some y) :: Word b1 :: Word b2 :: Word b3 :: Word b4 :: Word b5 :: Word b6 :: Word b7 :: Word heat :: r -> take_pixels ({ x; y; b1; b2; b3; b4; b5; b6; b7; heat } :: front) (n - 1Z) r
    | _ -> None

let[@def] counted_numbers (l : word list) : got_numbers option = match l with Word (Some n) :: r -> take_numbers [] n r | _ -> None
let[@def] counted_images (l : word list) : got_images option = match l with Word (Some n) :: r -> take_images [] n r | _ -> None
let[@def] counted_forests (l : word list) : got_forests option = match l with Word (Some n) :: r -> take_forests [] n r | _ -> None
(* The pixels are the last list, so nothing may be behind them. *)
let[@def] counted_pixels (l : word list) : pixel list option =
  match l with Word (Some n) :: r -> (match take_pixels [] n r with Some g -> (match g.behind_pixels with [] -> Some g.pixels_ | _ :: _ -> None) | None -> None) | _ -> None

(* The question with the arguments of [q] and the lists of [l]. *)
let[@def] lists_in (q : question) (l : word list) : question option =
  match counted_numbers l with
  | Some z ->
    (match counted_images z.behind_numbers with
      | Some i ->
        (match counted_forests i.behind_images with
          | Some f -> (match counted_pixels f.behind_forests with Some pixels -> Some { q with zones = z.numbers_; images = i.images_; forests = f.forests_; pixels } | None -> None)
          | None -> None)
      | None -> None)
  | None -> None
(* The question of a line, or none. *)
let[@def] reading (l : word list) : question option =
  match l with
  | s :: Word (Some a) :: Word (Some b) :: Word (Some time) :: Word (Some left) :: Word (Some right) :: Word (Some below) :: Word (Some above) :: r ->
    (match flag_in s with Some leave -> lists_in { leave; scale = { a; b }; time; place = { left; right; below; above }; zones = []; images = []; forests = []; pixels = [] } r | None -> None)
  | _ -> None
