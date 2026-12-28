(* What has to be proved, written out here, so that a weaker theorem in the files of laws is seen. All names are full and nothing is opened: a module
   inside a file of the proof could otherwise stand in front of the program. *)
(* For every input the pieces that the program gives, one after the other until there is none, make up the lines of the definition; each of these is right
   by the second statement for the line of the input in its place; *)
let rec (given @ total) (s : string) (p : {p : Program.place | Program.is_place (Vox_string_view.contents s) p}) :
    {r : Text_spec.text list | Text_spec.together r === Program.to_come (Vox_string_view.contents s) p} =
  ghost_ (Read_laws.amount_up p.Program.todo; Plain.amount_def p.Program.todo; Text_spec.together_def []);
  match Program.next s p with
  | Program.Done -> []
  | Program.Piece (t, later) -> ghost_ (Read_laws.amount_up later.Program.todo); let more = given s later in ghost_ (Text_spec.together_def (t :: more)); t :: more
[@@decreases (Stdlib.( - ) (Vox_string_view.length s) p.Program.from), (Plain.amount p.Program.todo)]
let (contract @ total) (s : string) :
    {r : Text_spec.text list | let b = Vox_string_view.contents s in let l = Text_spec.lines_from b 0 in
      Text_spec.together r === Text_spec.together (Text_spec.output b) && Text_laws.cut_into b l && Whole_laws.all_right l (Text_spec.output b)} =
  let p = Program.first s in let r = given s p in
  ghost_ (let e = Whole_laws.everything s in let b = Vox_string_view.contents s in Program.to_come_def b p; Whole_laws.all_says_def b e; Text_spec.output_def b); r
(* and no other lines are. *)
let (no_other @ total) (l : Text_spec.text list) (x : {x : Text_spec.text list | Whole_laws.all_right l x}) (y : {y : Text_spec.text list | Whole_laws.all_right l y}) :
    {u : unit | x === y} = Same_laws.only_one l x y

(* What both statements share, fixed by what it does. Texts are put together, and numbers divided. *)
let (together_is @ total) (c : int) (a : Text_spec.text) (b : Text_spec.text) (l : Text_spec.text list) :
    {u : unit | Text_spec.append [] b === b && Text_spec.append (c :: a) b === c :: Text_spec.append a b && Text_spec.together [] === []
      && Text_spec.together (a :: l) === Text_spec.append a (Text_spec.together l)} =
  Text_spec.append_def [] b; Text_spec.append_def (c :: a) b; Text_spec.together_def []; Text_spec.together_def (a :: l)
let (divided @ total) (x : Bigint.t) (s : {s : Bigint.t | Bigint.( < ) 0Z s}) (q : Bigint.t) :
    {u : unit | (Bigint.( / ) x s = q) === (Bigint.( <= ) (Bigint.( * ) q s) x && Bigint.( < ) x (Bigint.( + ) (Bigint.( * ) q s) s))
      && Bigint.( mod ) x s = Bigint.( - ) x (Bigint.( * ) (Bigint.( / ) x s) s)} = Tile_laws.between x s q
(* A pixel is touched exactly when its centre is in the outline or a point of a side is strictly within its square. *)
let (touched @ total) (l : Sense_laws.fine) (o : Geometry_spec.outline) (p : Bigint.t)
    (w : {w : Sense_laws.point | Sense_laws.on_side o w.side w.k w.n w.x w.y && Sense_laws.strictly_within l p w.n w.x w.y}) : {u : unit | Plain_maps.is_touched l o p} = Sense_laws.touched_so l o p w
let (touched_there @ total) (l : Sense_laws.fine) (o : Geometry_spec.outline) (p : {p : Bigint.t | Plain_maps.is_touched l o p}) :
    {r : Sense_laws.point option | match r with None -> Plain_maps.centre_is_in l o p | Some w -> Sense_laws.on_side o w.side w.k w.n w.x w.y && Sense_laws.strictly_within l p w.n w.x w.y} =
  if Plain_maps.centre_is_in l o p then None else Some (Sense_laws.touched_by l o p)
let (touched_centre @ total) (l : Bigint.t list) (o : Geometry_spec.outline) (p : {p : Bigint.t | Plain_maps.centre_is_in l o p}) : {u : unit | Plain_maps.is_touched l o p} = Plain_maps.is_touched_def l o p
(* A pixel is in the mask exactly when a point of the outline and one of its square are at most the reach apart. *)
let (masked @ total) (l : Sense_laws.wide) (o : Geometry_spec.outline) (r : Bigint.t) (c : Bigint.t) (w : {w : Sense_laws.close | Sense_laws.is_close l o r c w}) :
    {u : unit | Plain_maps.near_enough l o r c} = Sense_laws.near_so l o r c w
let (masked_there @ total) (l : Sense_laws.wide) (o : Geometry_spec.outline) (r : Bigint.t) (c : {c : Bigint.t | Plain_maps.near_enough l o r c}) :
    {w : Sense_laws.close | Sense_laws.is_close l o r c w} = Sense_laws.near_by l o r c
(* Between a point in an outline and one that is not in it is always a point of a side. [way m a b k] / m is the number k / m of the way from a to b. *)
let[@def transparent] way (m : Bigint.t) (a : Bigint.t) (b : Bigint.t) (k : Bigint.t) : Bigint.t = Bigint.( + ) (Bigint.( * ) m a) (Bigint.( * ) k (Bigint.( - ) b a))
let (parted_there @ total) (o : Geometry_spec.outline) (n : Bigint.t) (p : Geometry_spec.corner)
    (q : {q : Geometry_spec.corner | not (Plain_maps.is_in (Plain_maps.outline_times n o) p.Area_spec.x p.Area_spec.y === Plain_maps.is_in (Plain_maps.outline_times n o) q.Area_spec.x q.Area_spec.y)}) :
    {w : Sense_laws.passage | Plain_maps.is_side o w.through && Bigint.( < ) 0Z w.m && Bigint.( <= ) 0Z w.at && Bigint.( <= ) w.at w.m && Bigint.( <= ) 0Z w.of_way && Bigint.( <= ) w.of_way w.m
      && way w.m p.Area_spec.x q.Area_spec.x w.of_way = Bigint.( * ) n (way w.m w.through.a.x w.through.b.x w.at)
      && way w.m p.Area_spec.y q.Area_spec.y w.of_way = Bigint.( * ) n (way w.m w.through.a.y w.through.b.y w.at)} = Sense_laws.parted o n p q
(* What is read back: missing only for a missing value, and for a number that was kept at most 1 / (2 scale) from p / q. *)
let[@def transparent] off (k : Bigint.t) (q : Bigint.t) (p : Bigint.t) (scale : Bigint.t) : Bigint.t = Bigint.( - ) (Bigint.( * ) 2Z (Bigint.( * ) k q)) (Bigint.( * ) 2Z (Bigint.( * ) p scale))
let (read_again @ total) (half : Figure_spec.half) (kind : Figure_spec.kind) (scale : {s : Bigint.t | Bigint.( < ) 0Z s}) (limit : Figure_spec.limit) (p : Bigint.t) (q : {q : Bigint.t | Bigint.( < ) 0Z q}) :
    {u : unit | let s = Figure_spec.store half kind scale limit (Figure_spec.Over (p, q)) in Figure_spec.read_back kind scale s.number === Figure_spec.Over (s.number, scale)
      && (match s.word with Figure_spec.Kept -> Bigint.( <= ) (Bigint.( - ) 0Z q) (off s.number q p scale) && Bigint.( <= ) (off s.number q p scale) q | _ -> true)} = Figure_laws.back_near half kind scale limit p q
let (missing_again @ total) (half : Figure_spec.half) (kind : Figure_spec.kind) (scale : Bigint.t) (limit : Figure_spec.limit) :
    {u : unit | let s = Figure_spec.store half kind scale limit Figure_spec.No_number in Figure_spec.read_back kind scale s.number === Figure_spec.No_number && not s.moved} = Figure_laws.back_missing half kind scale limit
