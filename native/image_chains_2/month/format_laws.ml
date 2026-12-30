(* A line says a question exactly when it is written for it. *)
open Bigint
open Word_spec
open Asked_spec
open Chain_spec
open Reading_laws

let rec (scenes_there @ total) (n : scene list) (l : word list) : {u : unit | take_scenes (many n) (put_scenes n l) === Some { scenes_ = n; behind_scenes = l }} =
  many_none n; put_scenes_def n l; take_scenes_def (many n) (put_scenes n l); match n with [] -> () | s :: r -> many_step s r; put_scene_def s (put_scenes r l); scenes_there r l
let rec (layers_there @ total) (n : {n : four list list | layers_even n}) (l : word list) : {u : unit | take_layers (many n) (put_layers n l) === Some { layers_ = n; behind_layers = l }} =
  many_none n; layers_even_def n; put_layers_def n l; take_layers_def (many n) (put_layers n l); match n with [] -> () | v :: r -> many_step v r; fours_there [] v (put_layers r l); onto_def [] v; layers_there r l
let rec (weathers_there @ total) (m : t) (n : {n : weather list | weathers_even m n}) (l : word list) : {u : unit | take_weathers m (many n) (put_weathers n l) === Some { weathers_ = n; behind_weathers = l }} =
  many_none n; weathers_even_def m n; put_weathers_def n l; take_weathers_def m (many n) (put_weathers n l); match n with [] -> () | w :: r -> many_step w r; layers_there w.layers (put_weathers r l); weathers_there m r l
let (trees_all @ total) (c : {c : chain | has_room c}) : {u : unit | trees_in (put_trees c) === Some c.stored} =
  has_room_def c; put_trees_def c; trees_in_def (put_trees c); trees_there [] c.stored []; onto_def [] c.stored
let (chain_is_read @ total) (c : {c : chain | has_room c}) : {u : unit | chain_in (chain_words c) === Some c} =
  let l = chain_words c in has_room_def c; chain_words_def c; chain_in_def l; flag_is c.leave; put_lists_def c; lists_in_def { c with scenes = []; weathers = []; stored = [] } (put_lists c);
  let r = put_weathers c.weathers (put_trees c) in scenes_there c.scenes (Word (Some (many c.weathers)) :: r); weathers_there (c.side * c.side) c.weathers (put_trees c); trees_all c

let rec (scenes_back @ total) (n : t) (l : word list) : {u : unit | match take_scenes n l with Some g -> l === put_scenes g.scenes_ g.behind_scenes && n = many g.scenes_ | None -> true} =
  take_scenes_def n l;
  match take_scenes n l with
  | None -> ()
  | Some g ->
    many_none g.scenes_; put_scenes_def g.scenes_ g.behind_scenes;
    if n = 0Z then ()
    else (match l with
      | Word (Some _) :: Word _ :: Word _ :: Word _ :: Word _ :: Word _ :: Word _ :: Word _ :: Word _ :: r -> scenes_back (n - 1Z) r; (match g.scenes_ with [] -> () | s :: q -> many_step s q; put_scene_def s (put_scenes q g.behind_scenes))
      | _ -> ())
let rec (layers_back @ total) (n : t) (l : word list) : {u : unit | match take_layers n l with Some g -> l === put_layers g.layers_ g.behind_layers && n = many g.layers_ && layers_even g.layers_ | None -> true} =
  take_layers_def n l;
  match take_layers n l with
  | None -> ()
  | Some g ->
    many_none g.layers_; layers_even_def g.layers_; put_layers_def g.layers_ g.behind_layers;
    if n <= 0Z then ()
    else (let v = fours_back [] 17Z l in onto_def [] v; match take_fours [] 17Z l with Some f -> layers_back (n - 1Z) f.behind_fours; (match g.layers_ with [] -> () | v :: q -> many_step v q) | None -> ())
[@@decreases if n <= 0Z then 0Z else n]
let rec (weathers_back @ total) (m : t) (n : t) (l : word list) :
    {u : unit | match take_weathers m n l with Some g -> l === put_weathers g.weathers_ g.behind_weathers && n = many g.weathers_ && weathers_even m g.weathers_ | None -> true} =
  take_weathers_def m n l;
  match take_weathers m n l with
  | None -> ()
  | Some g ->
    many_none g.weathers_; weathers_even_def m g.weathers_; put_weathers_def g.weathers_ g.behind_weathers;
    if n <= 0Z then ()
    else (match l with
      | Word (Some _) :: r -> layers_back m r; (match take_layers m r with Some f -> weathers_back m (n - 1Z) f.behind_layers; (match g.weathers_ with [] -> () | v :: q -> many_step v q) | None -> ())
      | _ -> ())
[@@decreases if n <= 0Z then 0Z else n]
let (trees_all_back @ total) (c : chain) (l : word list) : {u : unit | match trees_in l with Some g -> l === put_trees { c with stored = g } && Sheet_spec.all_given g | None -> true} =
  trees_in_def l; match trees_in l with None -> () | Some g -> put_trees_def { c with stored = g }; (match l with Word (Some n) :: r -> let m = trees_back [] n r in onto_def [] m | _ -> ())
let (all_lists_back @ total) (b : chain) (l : word list) : {u : unit | match lists_in b l with Some c -> l === put_lists c && has_room c && c === { b with scenes = c.scenes; weathers = c.weathers; stored = c.stored } | None -> true} =
  lists_in_def b l;
  match lists_in b l with
  | None -> ()
  | Some c ->
    put_lists_def c; has_room_def c;
    (match l with
      | Word (Some n) :: r ->
        scenes_back n r;
        (match take_scenes n r with
          | Some s ->
            (match s.behind_scenes with
              | Word (Some n) :: r -> let m = b.side * b.side in weathers_back m n r; (match take_weathers m n r with Some w -> trees_all_back c w.behind_weathers | None -> ())
              | _ -> ())
          | None -> ())
      | _ -> ())
let (line_is_written @ total) (l : word list) : {u : unit | match chain_in l with Some c -> l === chain_words c && has_room c | None -> true} =
  chain_in_def l;
  match chain_in l with
  | None -> ()
  | Some c -> chain_words_def c; (match l with
    | Word (Some way) :: Word (Some w2) :: Word (Some w3) :: Word (Some w4) :: Word (Some w5) :: Word (Some how) :: Word (Some to_right) :: Word (Some upward) :: e
      :: Word (Some a) :: Word (Some b) :: Word (Some side) :: r ->
      flag_back e; (match flag_in e with Some leave -> all_lists_back { way; w2; w3; w4; w5; how; to_right; upward; leave; scale = { a; b }; side; scenes = []; weathers = []; stored = [] } r | None -> ())
    | _ -> ())
