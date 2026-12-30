(* The question of section 2 of rule_10.md and how a line says it. Definition, and shared by both statements: [chain_words] is the format, and the laws say that
   [chain_in] finds the question of a line exactly when the line is written like this for it, and at which place of the line each number stands. Four numbers, the
   scale and the trees are those of native/stored_forest. *)
open Bigint
open Word_spec
open Asked_spec

(* The time of an image of Landsat and its stored numbers, B1 to B7 and T. *)
type scene = { at : t; n1 : t option; n2 : t option; n3 : t option; n4 : t option; n5 : t option; n6 : t option; n7 : t option; n8 : t option }
(* A layer has one number of each corner for each of the 17 quantities. So a corner with side x side numbers makes as many layers, and the first number of all corners
   is in the first of them. *)
type weather = { given_at : t; layers : four list list }
(* [way] to [how] are the six numbers that native/images has for a list of windows. The place is in billionths. [leave] is [short] = leave. *)
type chain =
  { way : t; w2 : t; w3 : t; w4 : t; w5 : t; how : t; to_right : t; upward : t; leave : bool; scale : scale; side : t; scenes : scene list; weathers : weather list; stored : Sheet_spec.given list }

(* {1 Writing}  The words of a part, and behind them [l]. *)

let[@def] put_scene (s : scene) (l : word list) : word list =
  Word (Some s.at) :: Word s.n1 :: Word s.n2 :: Word s.n3 :: Word s.n4 :: Word s.n5 :: Word s.n6 :: Word s.n7 :: Word s.n8 :: l
let[@def] rec put_scenes (n : scene list) (l : word list) : word list = match n with [] -> l | s :: r -> put_scene s (put_scenes r l)
let[@def] rec put_layers (n : four list list) (l : word list) : word list = match n with [] -> l | v :: r -> put_fours v (put_layers r l)
let[@def] rec put_weathers (n : weather list) (l : word list) : word list = match n with [] -> l | w :: r -> Word (Some w.given_at) :: put_layers w.layers (put_weathers r l)
let[@def] put_trees (c : chain) : word list = Word (Some (many c.stored)) :: Sheet_spec.put_trees c.stored []
let[@def] put_lists (c : chain) : word list = Word (Some (many c.scenes)) :: put_scenes c.scenes (Word (Some (many c.weathers)) :: put_weathers c.weathers (put_trees c))
(* The words of a question. *)
let[@def] chain_words (c : chain) : word list =
  Word (Some c.way) :: Word (Some c.w2) :: Word (Some c.w3) :: Word (Some c.w4) :: Word (Some c.w5) :: Word (Some c.how) :: Word (Some c.to_right) :: Word (Some c.upward) :: flag_word c.leave
  :: Word (Some c.scale.a) :: Word (Some c.scale.b) :: Word (Some c.side) :: put_lists c

(* A line has room for this question: side x side layers of 17 quantities in each weather image, and characters in each text. *)
let[@def] rec layers_even (l : four list list) : bool = match l with [] -> true | v :: r -> many v = 17Z && layers_even r
let[@def] rec weathers_even (n : t) (l : weather list) : bool = match l with [] -> true | w :: r -> many w.layers = n && layers_even w.layers && weathers_even n r
let[@def] has_room (c : chain) : bool = weathers_even (c.side * c.side) c.weathers && Sheet_spec.all_given c.stored

(* {1 Reading}  A part, and the words behind it. *)

type got_scenes = { scenes_ : scene list; behind_scenes : word list }
type got_layers = { layers_ : four list list; behind_layers : word list }
type got_weathers = { weathers_ : weather list; behind_weathers : word list }
let[@def] rec take_scenes (n : t) (l : word list) : got_scenes option =
  if n = 0Z then Some { scenes_ = []; behind_scenes = l }
  else match l with
    | Word (Some at) :: Word n1 :: Word n2 :: Word n3 :: Word n4 :: Word n5 :: Word n6 :: Word n7 :: Word n8 :: r ->
      (match take_scenes (n - 1Z) r with Some g -> Some { scenes_ = { at; n1; n2; n3; n4; n5; n6; n7; n8 } :: g.scenes_; behind_scenes = g.behind_scenes } | None -> None)
    | _ -> None
let[@def] rec take_layers (n : t) (l : word list) : got_layers option =
  if n <= 0Z then (if n = 0Z then Some { layers_ = []; behind_layers = l } else None)
  else match take_fours [] 17Z l with
    | Some f -> (match take_layers (n - 1Z) f.behind_fours with Some g -> Some { layers_ = f.fours_ :: g.layers_; behind_layers = g.behind_layers } | None -> None)
    | None -> None
[@@decreases if n <= 0Z then 0Z else n]
(* [n] weather images of [m] layers. *)
let[@def] rec take_weathers (m : t) (n : t) (l : word list) : got_weathers option =
  if n <= 0Z then (if n = 0Z then Some { weathers_ = []; behind_weathers = l } else None)
  else match l with
    | Word (Some given_at) :: r ->
      (match take_layers m r with
        | Some f -> (match take_weathers m (n - 1Z) f.behind_layers with Some g -> Some { weathers_ = { given_at; layers = f.layers_ } :: g.weathers_; behind_weathers = g.behind_weathers } | None -> None)
        | None -> None)
    | _ -> None
[@@decreases if n <= 0Z then 0Z else n]
let[@def] trees_in (l : word list) : Sheet_spec.given list option =
  match l with Word (Some n) :: r -> (match Sheet_spec.take_trees [] n r with Some g -> (match g.Sheet_spec.behind_trees with [] -> Some g.Sheet_spec.trees_ | _ :: _ -> None) | None -> None) | _ -> None
(* The question with the arguments of [c] and the lists of [l]. *)
let[@def] lists_in (c : chain) (l : word list) : chain option =
  match l with
  | Word (Some n) :: r ->
    (match take_scenes n r with
      | Some s ->
        (match s.behind_scenes with
          | Word (Some n) :: r ->
            (match take_weathers (c.side * c.side) n r with
              | Some w -> (match trees_in w.behind_weathers with Some stored -> Some { c with scenes = s.scenes_; weathers = w.weathers_; stored } | None -> None)
              | None -> None)
          | _ -> None)
      | None -> None)
  | _ -> None
(* The question of a line, or none. *)
let[@def] chain_in (l : word list) : chain option =
  match l with
  | Word (Some way) :: Word (Some w2) :: Word (Some w3) :: Word (Some w4) :: Word (Some w5) :: Word (Some how) :: Word (Some to_right) :: Word (Some upward) :: e
    :: Word (Some a) :: Word (Some b) :: Word (Some side) :: r ->
    (match flag_in e with Some leave -> lists_in { way; w2; w3; w4; w5; how; to_right; upward; leave; scale = { a; b }; side; scenes = []; weathers = []; stored = [] } r | None -> None)
  | _ -> None
