(* At which place of the line each number of a question stands. Place 0 is the first word. *)
open Bigint
open Word_spec
open Plain
open Common_plain
open Asked_spec
open Chain_spec
open Reading_laws
open Plain_scene

(* {1 Lists by their places} *)

let[@def] rec scene_at (i : t) (l : scene list) : scene option = match l with [] -> None | s :: r -> if i = 0Z then Some s else scene_at (i - 1Z) r
let[@def] rec weather_at (i : t) (l : weather list) : weather option = match l with [] -> None | w :: r -> if i = 0Z then Some w else weather_at (i - 1Z) r

(* {1 The words behind a place} *)

let rec (words_on @ total) (l : word list) (i : {i : t | 0Z <= i}) (j : {j : t | 0Z <= j}) : {u : unit | words_from l (i + j) === words_from (words_from l i) j} =
  words_from_def l i; words_from_def l (i + j); if i = 0Z then () else match l with [] -> words_from_def [] j | _ :: r -> words_on r (i - 1Z) j
let rec (word_behind @ total) (l : word list) (i : {i : t | 0Z <= i}) (j : {j : t | 0Z <= j}) : {u : unit | word_at (words_from l i) j === word_at l (i + j)} =
  words_from_def l i; word_at_def l (i + j); if i = 0Z then () else match l with [] -> word_at_def [] j | _ :: r -> word_behind r (i - 1Z) j
let (step @ total) (w : word) (l : word list) (i : {i : t | 0Z <= i}) : {u : unit | words_from (w :: l) (i + 1Z) === words_from l i} = words_from_def (w :: l) (i + 1Z)
let (none @ total) (l : word list) : {u : unit | words_from l 0Z === l} = words_from_def l 0Z
let (nine_on @ total) (s : scene) (l : word list) : {u : unit | words_from (put_scene s l) 9Z === l} =
  put_scene_def s l;
  let l9 = Word s.n8 :: l in let l8 = Word s.n7 :: l9 in let l7 = Word s.n6 :: l8 in let l6 = Word s.n5 :: l7 in let l5 = Word s.n4 :: l6 in let l4 = Word s.n3 :: l5 in let l3 = Word s.n2 :: l4 in let l2 = Word s.n1 :: l3 in
  step (Word (Some s.at)) l2 8Z; step (Word s.n1) l3 7Z; step (Word s.n2) l4 6Z; step (Word s.n3) l5 5Z; step (Word s.n4) l6 4Z; step (Word s.n5) l7 3Z; step (Word s.n6) l8 2Z; step (Word s.n7) l9 1Z; step (Word s.n8) l 0Z; none l
let rec (scenes_on @ total) (n : scene list) (l : word list) (i : {i : t | 0Z <= i && i <= many n}) :
    {rest : word list | words_from (put_scenes n l) (9Z * i) === rest && (match scene_at i n with Some s -> (let r = put_scenes n l in i < many n && word_at r (9Z * i) === Word (Some s.at) && word_at r (9Z * i + 1Z) === Word s.n1 && word_at r (9Z * i + 2Z) === Word s.n2
      && word_at r (9Z * i + 3Z) === Word s.n3 && word_at r (9Z * i + 4Z) === Word s.n4 && word_at r (9Z * i + 5Z) === Word s.n5 && word_at r (9Z * i + 6Z) === Word s.n6 && word_at r (9Z * i + 7Z) === Word s.n7 && word_at r (9Z * i + 8Z) === Word s.n8)
      | None -> i = many n && rest === l)} =
  let w = put_scenes n l in put_scenes_def n l; scene_at_def i n; many_none n; none w;
  match n with
  | [] -> l
  | s :: r ->
    let m = put_scenes r l in many_step s r; nine_on s m;
    if i = 0Z then begin
      put_scene_def s m; let l9 = Word s.n8 :: m in let l8 = Word s.n7 :: l9 in let l7 = Word s.n6 :: l8 in let l6 = Word s.n5 :: l7 in let l5 = Word s.n4 :: l6 in let l4 = Word s.n3 :: l5 in let l3 = Word s.n2 :: l4 in let l2 = Word s.n1 :: l3 in
      let (at @ total) (l : word list) (i : t) : {u : unit | word_at l i === (match l with [] -> Odd | w :: rest -> if i <= 0Z then w else word_at rest (i - 1Z))} = word_at_def l i in
      at w 0Z; at w 1Z; at w 2Z; at w 3Z; at w 4Z; at w 5Z; at w 6Z; at w 7Z; at w 8Z; at l2 0Z; at l2 1Z; at l2 2Z; at l2 3Z; at l2 4Z; at l2 5Z; at l2 6Z; at l2 7Z; at l3 0Z; at l3 1Z; at l3 2Z; at l3 3Z; at l3 4Z; at l3 5Z; at l3 6Z;
      at l4 0Z; at l4 1Z; at l4 2Z; at l4 3Z; at l4 4Z; at l4 5Z; at l5 0Z; at l5 1Z; at l5 2Z; at l5 3Z; at l5 4Z; at l6 0Z; at l6 1Z; at l6 2Z; at l6 3Z; at l7 0Z; at l7 1Z; at l7 2Z; at l8 0Z; at l8 1Z; at l9 0Z; w end
    else begin
      let j = 9Z * (i - 1Z) in words_on w 9Z j; let e = scenes_on r l (i - 1Z) in
      let (up @ total) (d : {d : t | 0Z <= d}) : {u : unit | word_at w (9Z * i + d) === word_at m (j + d)} = word_behind w 9Z (j + d) in
      up 0Z; up 1Z; up 2Z; up 3Z; up 4Z; up 5Z; up 6Z; up 7Z; up 8Z; e end

(* The four cells of a quantity stand in the order lower left, lower right, upper left, upper right. *)
let[@def] cell_place (is_right : bool) (is_upper : bool) : t = (if is_upper then 2Z else 0Z) + (if is_right then 1Z else 0Z)
let rec (fours_on @ total) (n : four list) (l : word list) (k : {k : t | 0Z <= k}) (is_right : bool) (is_upper : bool) :
    {u : unit | let w = put_fours n l in words_from w (4Z * many n) === l && (many n <= k || word_at w (4Z * k + cell_place is_right is_upper) === Word (Plain_forest.cell_of_four is_right is_upper (Plain_forest.quantity k n)))} =
  let w = put_fours n l in put_fours_def n l; many_none n; none w; cell_place_def is_right is_upper; Plain_forest.quantity_def k n; Plain_forest.cell_of_four_def is_right is_upper (Plain_forest.quantity k n);
  match n with
  | [] -> ()
  | v :: r ->
    let m = put_fours r l in let l4 = Word v.upper_right :: m in let l3 = Word v.upper_left :: l4 in let l2 = Word v.lower_right :: l3 in
    many_step v r; step (Word v.lower_left) l2 3Z; step (Word v.lower_right) l3 2Z; step (Word v.upper_left) l4 1Z; step (Word v.upper_right) m 0Z; none m;
    words_on w 4Z (4Z * many r); let c = cell_place is_right is_upper in
    if k = 0Z then begin fours_on r l 0Z is_right is_upper; word_at_def w c; word_at_def l2 (c - 1Z); word_at_def l3 (c - 2Z); word_at_def l4 (c - 3Z) end
    else begin fours_on r l (k - 1Z) is_right is_upper; word_behind w 4Z (4Z * (k - 1Z) + c) end
let rec (layers_on @ total) (n : {n : four list list | layers_even n}) (l : word list) (j : {j : t | 0Z <= j}) (k : {k : t | 0Z <= k && k < 17Z}) (is_right : bool) (is_upper : bool) :
    {u : unit | let w = put_layers n l in words_from w (68Z * many n) === l && (many n <= j || word_at w (68Z * j + 4Z * k + cell_place is_right is_upper) === Word (Plain_forest.cell_of_four is_right is_upper (Plain_forest.quantity k (layer_said j n))))} =
  let w = put_layers n l in put_layers_def n l; layers_even_def n; layer_said_def j n; many_none n; none w; cell_place_def is_right is_upper;
  match n with
  | [] -> ()
  | v :: r ->
    many_step v r; fours_on v (put_layers r l) k is_right is_upper; words_on w 68Z (68Z * many r);
    if j = 0Z then layers_on r l 0Z k is_right is_upper else begin layers_on r l (j - 1Z) k is_right is_upper; word_behind w 68Z (68Z * (j - 1Z) + 4Z * k + cell_place is_right is_upper) end
(* An image with [m] layers takes [long] = 1 + 68 m words. *)
let rec (weathers_on @ total) (m : {m : t | 0Z <= m}) (long : {long : t | long = 1Z + 68Z * m}) (n : {n : weather list | weathers_even m n}) (l : word list) (i : {i : t | 0Z <= i}) (j : {j : t | 0Z <= j && j < m}) (k : {k : t | 0Z <= k && k < 17Z}) (is_right : bool) (is_upper : bool) :
    {u : unit | let w = put_weathers n l in (match weather_at i n with
        | Some v -> i < many n && word_at w (long * i) === Word (Some v.given_at) && word_at w (long * i + (1Z + 68Z * j + 4Z * k + cell_place is_right is_upper)) === Word (number_said j k is_right is_upper v)
        | None -> many n <= i)} =
  let w = put_weathers n l in put_weathers_def n l; weathers_even_def m n; weather_at_def i n; many_none n; none w; cell_place_def is_right is_upper; let d = 1Z + 68Z * j + 4Z * k + cell_place is_right is_upper in
  match n with
  | [] -> ()
  | v :: r ->
    let rest = put_weathers r l in let b = put_layers v.layers rest in many_step v r; layers_on v.layers rest j k is_right is_upper; step (Word (Some v.given_at)) b (68Z * m);
    if i = 0Z then begin word_at_def w 0Z; word_at_def w d; number_said_def j k is_right is_upper v end
    else begin weathers_on m long r l (i - 1Z) j k is_right is_upper; let _ : {u : unit | long * i = long + long * (i - 1Z) && 0Z <= long * (i - 1Z)} = () in word_behind w long (long * (i - 1Z)); word_behind w long (long * (i - 1Z) + d) end
let rec (behind_weathers @ total) (m : {m : t | 0Z <= m}) (long : {long : t | long = 1Z + 68Z * m}) (n : {n : weather list | weathers_even m n}) (l : word list) : {u : unit | words_from (put_weathers n l) (long * many n) === l && 0Z <= long * many n} =
  let w = put_weathers n l in put_weathers_def n l; weathers_even_def m n; many_none n; none w;
  match n with
  | [] -> ()
  | v :: r ->
    let rest = put_weathers r l in many_step v r; layers_on v.layers rest 0Z 0Z false false; step (Word (Some v.given_at)) (put_layers v.layers rest) (68Z * m); behind_weathers m long r l;
    let _ : {u : unit | long * many n = long + long * many r} = () in words_on w long (long * many r)

(* {1 The line} *)

(* The first scene begins at place 13, and has 9 words. *)
let[@def] weathers_from (c : chain) : t = 14Z + 9Z * many c.scenes
let[@def] image_long (c : chain) : t = 1Z + 68Z * (c.side * c.side)
let[@def] trees_from (c : chain) : t = weathers_from c + image_long c * many c.weathers
let (scenes_part @ total) (c : chain) : {u : unit | words_from (chain_words c) 12Z === put_lists c && words_from (chain_words c) 13Z === put_scenes c.scenes (Word (Some (many c.weathers)) :: put_weathers c.weathers (put_trees c))} =
  let l = chain_words c in chain_words_def c; put_lists_def c; let p = put_lists c in
  let l12 = Word (Some c.side) :: p in let l11 = Word (Some c.scale.b) :: l12 in let l10 = Word (Some c.scale.a) :: l11 in let l9 = flag_word c.leave :: l10 in let l8 = Word (Some c.upward) :: l9 in let l7 = Word (Some c.to_right) :: l8 in
  let l6 = Word (Some c.how) :: l7 in let l5 = Word (Some c.w5) :: l6 in let l4 = Word (Some c.w4) :: l5 in let l3 = Word (Some c.w3) :: l4 in let l2 = Word (Some c.w2) :: l3 in
  let (down @ total) (k : {k : t | 11Z <= k}) : {u : unit | words_from l (k + 1Z) === words_from p (k - 11Z)} =
    step (Word (Some c.way)) l2 k; step (Word (Some c.w2)) l3 (k - 1Z); step (Word (Some c.w3)) l4 (k - 2Z); step (Word (Some c.w4)) l5 (k - 3Z); step (Word (Some c.w5)) l6 (k - 4Z); step (Word (Some c.how)) l7 (k - 5Z);
    step (Word (Some c.to_right)) l8 (k - 6Z); step (Word (Some c.upward)) l9 (k - 7Z); step (flag_word c.leave) l10 (k - 8Z); step (Word (Some c.scale.a)) l11 (k - 9Z); step (Word (Some c.scale.b)) l12 (k - 10Z); step (Word (Some c.side)) p (k - 11Z) in
  down 11Z; down 12Z; none p; (match p with [] -> () | w :: r -> step w r 0Z; none r)
let rec (scene_inside @ total) (i : {i : t | 0Z <= i}) (l : scene list) : {u : unit | match scene_at i l with Some _ -> i < many l | None -> many l <= i} =
  scene_at_def i l; many_none l; match l with [] -> () | s :: r -> many_step s r; if i = 0Z then () else scene_inside (i - 1Z) r
let (scene_told @ total) (c : chain) (i : {i : t | 0Z <= i}) (s : {s : scene | scene_at i c.scenes === Some s}) :
    {u : unit | let l = chain_words c in let o = 13Z + 9Z * i in word_at l 12Z === Word (Some (many c.scenes)) && word_at l o === Word (Some s.at) && word_at l (o + 1Z) === Word s.n1 && word_at l (o + 2Z) === Word s.n2 && word_at l (o + 3Z) === Word s.n3
      && word_at l (o + 4Z) === Word s.n4 && word_at l (o + 5Z) === Word s.n5 && word_at l (o + 6Z) === Word s.n6 && word_at l (o + 7Z) === Word s.n7 && word_at l (o + 8Z) === Word s.n8} =
  let l = chain_words c in scenes_part c; put_lists_def c; let rec_ = put_scenes c.scenes (Word (Some (many c.weathers)) :: put_weathers c.weathers (put_trees c)) in word_behind l 12Z 0Z; word_at_def (put_lists c) 0Z;
  many_none c.scenes; scene_inside i c.scenes; let _ = scenes_on c.scenes (Word (Some (many c.weathers)) :: put_weathers c.weathers (put_trees c)) i in
  let (up @ total) (d : {d : t | 0Z <= d}) : {u : unit | word_at l (13Z + 9Z * i + d) === word_at rec_ (9Z * i + d)} = word_behind l 13Z (9Z * i + d) in
  up 0Z; up 1Z; up 2Z; up 3Z; up 4Z; up 5Z; up 6Z; up 7Z; up 8Z
(* What stands behind the scenes: the number of the weather images, each image, and then the number of the trees with the trees behind it. *)
let (weathers_part @ total) (c : {c : chain | has_room c}) :
    {u : unit | let l = chain_words c in let o = weathers_from c in words_from l o === put_weathers c.weathers (put_trees c) && word_at l (o - 1Z) === Word (Some (many c.weathers)) && 0Z <= o && words_from l (trees_from c) === put_trees c && o <= trees_from c} =
  let l = chain_words c in weathers_from_def c; scenes_part c; many_none c.scenes; let r = put_weathers c.weathers (put_trees c) in let m = Word (Some (many c.weathers)) :: r in let n = many c.scenes in let e = scenes_on c.scenes m n in
  (match scene_at n c.scenes with None -> () | Some _ -> ()); let _ : {u : unit | e === m} = () in words_on l 13Z (9Z * n); words_on l (13Z + 9Z * n) 1Z; step (Word (Some (many c.weathers))) r 0Z; none r; word_behind l (13Z + 9Z * n) 0Z; word_at_def m 0Z;
  has_room_def c; image_long_def c; trees_from_def c; let s = c.side * c.side in let _ : {u : unit | 0Z <= s} = () in behind_weathers s (image_long c) c.weathers (put_trees c); words_on l (weathers_from c) (image_long c * many c.weathers)
(* Number [j] of a corner of quantity [k] in image [i]. *)
let (weather_told @ total) (c : {c : chain | has_room c}) (i : {i : t | 0Z <= i}) (w : {w : weather | weather_at i c.weathers === Some w}) (j : {j : t | 0Z <= j && j < c.side * c.side}) (k : {k : t | 0Z <= k && k < 17Z}) (is_right : bool) (is_upper : bool) :
    {u : unit | let l = chain_words c in let o = weathers_from c + image_long c * i in word_at l o === Word (Some w.given_at) && word_at l (o + (1Z + 68Z * j + 4Z * k + cell_place is_right is_upper)) === Word (number_said j k is_right is_upper w)} =
  let l = chain_words c in weathers_part c; has_room_def c; image_long_def c; cell_place_def is_right is_upper; let long = image_long c in weathers_on (c.side * c.side) long c.weathers (put_trees c) i j k is_right is_upper;
  let _ : {u : unit | 0Z <= long * i} = () in word_behind l (weathers_from c) (long * i); word_behind l (weathers_from c) (long * i + (1Z + 68Z * j + 4Z * k + cell_place is_right is_upper))
