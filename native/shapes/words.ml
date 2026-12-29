(* What the words of the contract in build.sh mean: for each word of the second statement, down to the last one, the equation that says what it is, in full
   names. A word that is made to say less, or nothing, fails here, in whatever file it stands. The words of the definition that the second statement uses
   too are among them: cells and areas, common points and distances of edges, the order of texts, pairs and groups. build.sh holds this text to a
   checksum. Nothing is opened, so no file of the proof can put something else in front of a name.

   A few words are not here, such as [Asked_laws.question_in], of which the contract says what it does. README.md lists them. *)

(* {1 Characters, lines and words} *)

let (append_means @ total) (a : Text_spec.text) (b : Text_spec.text) : {u_ : unit | Text_spec.append a b === (match a with [] -> b | c :: later -> c ::
    Text_spec.append later b)} = Text_spec.append_def a b
let (at_means @ total) (b : Text_spec.characters) (i : int) : {u_ : unit | Text_spec.at b i === (match Vox_iarray.at b i with Some c -> Maps_spec.code_of c
    | None -> -1)} = Text_spec.at_def b i
let (blank_means @ total) (c : int) : {u_ : unit | Text_spec.blank c === (c = 32 || c = 9 || c = 13)} = Text_spec.blank_def c
let (cut_means @ total) (t : Text_spec.text) : {u_ : unit | Text_spec.cut t === (match t with [] -> [ [] ] | c :: later -> (match Text_spec.cut later with
    [] -> [] | w :: more -> if Text_spec.blank c then [] :: w :: more else (c :: w) :: more))} = Text_spec.cut_def t
let (together_means @ total) (l : Text_spec.text list) : {u_ : unit | Text_spec.together l === (match l with [] -> [] | t :: later -> Text_spec.append t
    (Text_spec.together later))} = Text_spec.together_def l
let (sort_of_means @ total) (c : int) : {u_ : unit | Text_laws.sort_of c === (match c with | 32 | 9 | 13 -> Text_laws.Between | 10 -> Text_laws.Feed | 45 ->
    Text_laws.Minus | 48 -> Text_laws.Digit 0Z | 49 -> Text_laws.Digit 1Z | 50 -> Text_laws.Digit 2Z | 51 -> Text_laws.Digit 3Z | 52 -> Text_laws.Digit 4Z |
    53 -> Text_laws.Digit 5Z | 54 -> Text_laws.Digit 6Z | 55 -> Text_laws.Digit 7Z | 56 -> Text_laws.Digit 8Z | 57 -> Text_laws.Digit 9Z | _ ->
    Text_laws.Other)} = Text_laws.sort_of_def c
let (bytes_means @ total) (b : Text_spec.characters) (i : int) (stop : int) : {u_ : unit | Text_laws.bytes b i stop === (if i < 0 || i >= stop then [] else
    (match Vox_iarray.at b i with Some c -> Maps_spec.code_of c | None -> -1) :: Text_laws.bytes b (i + 1) stop)} = Text_laws.bytes_def b i stop
let (glued_means @ total) (l : Text_spec.text list) : {u_ : unit | Text_laws.glued l === (match l with [] -> [] | [ w ] -> w | w :: later ->
    Text_spec.append w (10 :: Text_laws.glued later))} = Text_laws.glued_def l
let (no_feed_means @ total) (w : Text_spec.text) : {u_ : unit | Text_laws.no_feed w === (match w with [] -> true | c :: later -> c <> 10 &&
    Text_laws.no_feed later)} = Text_laws.no_feed_def w
let (no_feeds_means @ total) (l : Text_spec.text list) : {u_ : unit | Text_laws.no_feeds l === (match l with [] -> true | w :: later -> Text_laws.no_feed w
    && Text_laws.no_feeds later)} = Text_laws.no_feeds_def l
let (stop_of_means @ total) (b : Text_spec.characters) : {u_ : unit | Text_laws.stop_of b === (let n : int = Iarray.length b in if 0 < n && Text_spec.at b
    (n - 1) = 10 then n - 1 else n)} = Text_laws.stop_of_def b
let (cut_into_means @ total) (b : Text_spec.characters) (l : Text_spec.text list) : {u_ : unit | Text_laws.cut_into b l === (Text_laws.no_feeds l &&
    Text_laws.glued l === Text_laws.bytes b 0 (Text_laws.stop_of b) && (match l with [] -> Iarray.length b = 0 | _ -> 0 < Iarray.length b))} =
    Text_laws.cut_into_def b l
let (solid_means @ total) (w : Text_spec.text) : {u_ : unit | Text_laws.solid w === (match w with [] -> true | c :: later -> (match Text_laws.sort_of c with
    Text_laws.Between -> false | _ -> true) && Text_laws.solid later)} = Text_laws.solid_def w
let (after_means @ total) (t : Text_spec.text) (w : Text_spec.text) : {u_ : unit | Text_laws.after t w === (match w with [] -> Some t | c :: more -> (match
    t with [] -> None | d :: later -> if c = d then Text_laws.after later more else None))} = Text_laws.after_def t w
let (is_cut_means @ total) (t : Text_spec.text) (l : Text_spec.text list) : {u_ : unit | Text_laws.is_cut t l === (match l with | [] -> false | w :: more ->
    Text_laws.solid w && (match Text_laws.after t w with | None -> false | Some [] -> (match more with [] -> true | _ -> false) | Some (c :: later) ->
    (match Text_laws.sort_of c with Text_laws.Between -> true | _ -> false) && Text_laws.is_cut later more))} = Text_laws.is_cut_def t l
let (places_means @ total) (w : Text_spec.text) : {u_ : unit | Text_laws.places w === (match w with [] -> 1Z | _ :: later -> Bigint.mul (Text_laws.places
    later) 10Z)} = Text_laws.places_def w
let (value_means @ total) (w : Text_spec.text) : {u_ : unit | Text_laws.value w === (match w with | [] -> Some 0Z | c :: later -> (match Text_laws.sort_of
    c, Text_laws.value later with Text_laws.Digit d, Some v -> Some (Bigint.add v (Bigint.mul (Text_laws.places later) d)) | _ -> None))} =
    Text_laws.value_def w
let (stands_for_means @ total) (w : Text_spec.text) : {u_ : unit | Text_laws.stands_for w === (match w with | [] -> None | [ _ ] -> Text_laws.value w | c ::
    later -> (match Text_laws.sort_of c, Text_laws.value later with Text_laws.Minus, Some v -> Some (Bigint.neg v) | _ -> Text_laws.value w))} =
    Text_laws.stands_for_def w
let (some_bad_means @ total) (l : Text_spec.text list) : {u_ : unit | Text_laws.some_bad l === (match l with [] -> false | w :: later -> (match w with [] ->
    false | _ -> (match Text_laws.stands_for w with None -> true | Some _ -> false)) || Text_laws.some_bad later)} = Text_laws.some_bad_def l
let (values_means @ total) (l : Text_spec.text list) : {u_ : unit | Text_laws.values l === (match l with [] -> [] | w :: later -> (match
    Text_laws.stands_for w with Some v -> v :: Text_laws.values later | None -> Text_laws.values later))} = Text_laws.values_def l
let (neat_means @ total) (place : int) (t : Text_spec.text) : {u_ : unit | Text_laws.neat place t === (match t with | [ 10 ] -> 2 <= place | 32 :: rest -> 2
    <= place && Text_laws.neat 0 rest | 45 :: rest -> place = 0 && Text_laws.neat 1 rest | 48 :: rest -> place <> 1 && place <> 3 && Text_laws.neat (if
    place = 0 then 3 else 2) rest | (49 | 50 | 51 | 52 | 53 | 54 | 55 | 56 | 57) :: rest -> place <> 3 && Text_laws.neat 2 rest | _ -> false)} =
    Text_laws.neat_def place t
let (bare_means @ total) (t : Text_spec.text) : {u_ : unit | Text_laws.bare t === (match t with [] -> [] | c :: later -> (match later with [] -> [] | _ -> c
    :: Text_laws.bare later))} = Text_laws.bare_def t
let (one_line_means @ total) (t : Text_spec.text) : {u_ : unit | Text_laws.one_line t === (match t with [] -> false | c :: later -> (match later with [] ->
    c = 10 | _ -> c <> 10 && Text_laws.one_line later))} = Text_laws.one_line_def t
let (is_line_of_means @ total) (l : Bigint.t list) (out : Text_spec.text) : {u_ : unit | Text_laws.is_line_of l out === (Text_laws.neat 0 out &&
    Text_laws.one_line out && not (Text_laws.some_bad (Text_spec.cut (Text_laws.bare out))) && Text_laws.values (Text_spec.cut (Text_laws.bare out)) === l)}
    = Text_laws.is_line_of_def l out

(* From here on the signs of arithmetic are those of whole numbers without a bound. *)
let ( + ) = Bigint.( + )
let ( - ) = Bigint.( - )
let ( * ) = Bigint.( * )
let ( / ) = Bigint.( / )
let ( mod ) = Bigint.( mod )
let ( < ) = Bigint.( < )
let ( <= ) = Bigint.( <= )
let ( ~- ) = Bigint.( ~- )

(* {1 Points, edges and outlines} *)

let (path_means @ total) (first : Shape_spec.corner) (from : Shape_spec.corner) (later : Shape_spec.ring) : {u_ : unit | Shape_spec.path first from later
    === (match later with [] -> [ { Shape_spec.a = from; b = first } ] | c :: rest -> { Shape_spec.a = from; b = c } :: Shape_spec.path first c rest)} =
    Shape_spec.path_def first from later
let (ring_edges_means @ total) (r : Shape_spec.ring) : {u_ : unit | Shape_spec.ring_edges r === (match r with [] -> [] | c :: rest -> Shape_spec.path c c
    rest)} = Shape_spec.ring_edges_def r
let (left_means @ total) (e : Shape_spec.edge) (x : Bigint.t) (y : Bigint.t) : {u_ : unit | Shape_spec.left e x y === ((e.b.x - e.a.x) * (y - e.a.y) -
    (e.b.y - e.a.y) * (x - e.a.x))} = Shape_spec.left_def e x y
let (crosses_means @ total) (e : Shape_spec.edge) (x : Bigint.t) (y : Bigint.t) : {u_ : unit | Shape_spec.crosses e x y === (if y < e.a.y then (if y < e.b.y
    then false else Shape_spec.left e x y < 0Z) else if y < e.b.y then 0Z < Shape_spec.left e x y else false)} = Shape_spec.crosses_def e x y
let (differ_means @ total) (p : bool) (q : bool) : {u_ : unit | Shape_spec.differ p q === (if p then not q else q)} = ()
let (odd_crossed_means @ total) (l : Shape_spec.edge list) (x : Bigint.t) (y : Bigint.t) : {u_ : unit | Shape_spec.odd_crossed l x y === (match l with [] ->
    false | e :: rest -> Shape_spec.differ (Shape_spec.crosses e x y) (Shape_spec.odd_crossed rest x y))} = Shape_spec.odd_crossed_def l x y
let (in_part_means @ total) (p : Shape_spec.part) (x : Bigint.t) (y : Bigint.t) : {u_ : unit | Shape_spec.in_part p x y === (match p with [] -> false | r ::
    rest -> Shape_spec.differ (Shape_spec.odd_crossed (Shape_spec.ring_edges r) x y) (Shape_spec.in_part rest x y))} = Shape_spec.in_part_def p x y
let (in_outline_means @ total) (o : Shape_spec.outline) (x : Bigint.t) (y : Bigint.t) : {u_ : unit | Shape_spec.in_outline o x y === (match o with [] ->
    false | p :: rest -> Shape_spec.in_part p x y || Shape_spec.in_outline rest x y)} = Shape_spec.in_outline_def o x y
let (climb_means @ total) (e : Shape_spec.edge) : {u_ : unit | Shape_spec.climb e === (if e.a.y < e.b.y then 1Z else -1Z)} = Shape_spec.climb_def e
let (turns_means @ total) (l : Shape_spec.edge list) (x : Bigint.t) (y : Bigint.t) : {u_ : unit | Shape_spec.turns l x y === (match l with [] -> 0Z | e ::
    rest -> Shape_spec.turns rest x y + (if Shape_spec.crosses e x y then Shape_spec.climb e else 0Z))} = Shape_spec.turns_def l x y
let (circling_means @ total) (l : Shape_spec.edge list) : {u_ : unit | Shape_spec.circling l === (match l with [] -> 0Z | e :: rest -> Shape_spec.circling
    rest + (e.a.x * e.b.y - e.b.x * e.a.y))} = Shape_spec.circling_def l
let (direction_means @ total) (r : Shape_spec.ring) : {u_ : unit | Shape_spec.direction r === (if 0Z < Shape_spec.circling (Shape_spec.ring_edges r) then 1Z
    else -1Z)} = Shape_spec.direction_def r
let (still_means @ total) (holes : Shape_spec.part) (x : Bigint.t) (y : Bigint.t) : {u_ : unit | Shape_spec.still holes x y === (match holes with [] -> true
    | r :: rest -> Shape_spec.turns (Shape_spec.ring_edges r) x y = 0Z && Shape_spec.still rest x y)} = Shape_spec.still_def holes x y
let (in_round_means @ total) (o : Shape_spec.outline) (x : Bigint.t) (y : Bigint.t) : {u_ : unit | Shape_spec.in_round o x y === (match o with [] -> false |
    p :: rest -> (match p with [] -> false | r :: holes -> Shape_spec.turns (Shape_spec.ring_edges r) x y <> 0Z && Shape_spec.still holes x y) ||
    Shape_spec.in_round rest x y)} = Shape_spec.in_round_def o x y
let (holes_sum_means @ total) (holes : Shape_spec.part) (x : Bigint.t) (y : Bigint.t) : {u_ : unit | Shape_spec.holes_sum holes x y === (match holes with []
    -> 0Z | r :: rest -> Shape_spec.direction r * Shape_spec.turns (Shape_spec.ring_edges r) x y + Shape_spec.holes_sum rest x y)} =
    Shape_spec.holes_sum_def holes x y
let (side_sum_means @ total) (o : Shape_spec.outline) (x : Bigint.t) (y : Bigint.t) : {u_ : unit | Shape_spec.side_sum o x y === (match o with [] -> 0Z | p
    :: rest -> (match p with [] -> 0Z | r :: holes -> Shape_spec.direction r * Shape_spec.turns (Shape_spec.ring_edges r) x y - Shape_spec.holes_sum holes x
    y) + Shape_spec.side_sum rest x y)} = Shape_spec.side_sum_def o x y
let (is_filled_means @ total) (fill : Shape_spec.fill) (o : Shape_spec.outline) (x : Bigint.t) (y : Bigint.t) : {u_ : unit | Shape_spec.is_filled fill o x y
    === (match fill with Shape_spec.Odd -> Shape_spec.in_outline o x y | Shape_spec.Round -> Shape_spec.in_round o x y | Shape_spec.Side -> 1Z <=
    Shape_spec.side_sum o x y)} = Shape_spec.is_filled_def fill o x y
let (least_means @ total) (p : Bigint.t) (q : Bigint.t) : {u_ : unit | Shape_spec.least p q === (if q < p then q else p)} = Shape_spec.least_def p q
let (most_means @ total) (p : Bigint.t) (q : Bigint.t) : {u_ : unit | Shape_spec.most p q === (if p < q then q else p)} = Shape_spec.most_def p q
let (on_edge_means @ total) (e : Shape_spec.edge) (x : Bigint.t) (y : Bigint.t) : {u_ : unit | Shape_spec.on_edge e x y === (Shape_spec.left e x y = 0Z &&
    Shape_spec.least e.a.x e.b.x <= x && x <= Shape_spec.most e.a.x e.b.x && Shape_spec.least e.a.y e.b.y <= y && y <= Shape_spec.most e.a.y e.b.y)} =
    Shape_spec.on_edge_def e x y
let (on_one_means @ total) (l : Shape_spec.edge list) (x : Bigint.t) (y : Bigint.t) : {u_ : unit | Shape_spec.on_one l x y === (match l with [] -> false | e
    :: rest -> Shape_spec.on_edge e x y || Shape_spec.on_one rest x y)} = Shape_spec.on_one_def l x y
let (edges_and_means @ total) (l : Shape_spec.edge list) (more : Shape_spec.edge list) : {u_ : unit | Shape_spec.edges_and l more === (match l with [] ->
    more | e :: rest -> e :: Shape_spec.edges_and rest more)} = Shape_spec.edges_and_def l more
let (part_edges_means @ total) (p : Shape_spec.part) : {u_ : unit | Shape_spec.part_edges p === (match p with [] -> [] | r :: rest -> Shape_spec.edges_and
    (Shape_spec.ring_edges r) (Shape_spec.part_edges rest))} = Shape_spec.part_edges_def p
let (all_edges_means @ total) (o : Shape_spec.outline) : {u_ : unit | Shape_spec.all_edges o === (match o with [] -> [] | p :: rest -> Shape_spec.edges_and
    (Shape_spec.part_edges p) (Shape_spec.all_edges rest))} = Shape_spec.all_edges_def o
let (belongs_means @ total) (o : Shape_spec.outline) (x : Bigint.t) (y : Bigint.t) : {u_ : unit | Shape_spec.belongs o x y === (Shape_spec.in_outline o x y
    || Shape_spec.on_one (Shape_spec.all_edges o) x y)} = Shape_spec.belongs_def o x y
let (one_side_means @ total) (p : Bigint.t) (q : Bigint.t) : {u_ : unit | Shape_spec.one_side p q === ((p < 0Z && q < 0Z) || (0Z < p && 0Z < q))} = ()
let (share_point_means @ total) (e : Shape_spec.edge) (f : Shape_spec.edge) : {u_ : unit | Shape_spec.share_point e f === (Shape_spec.least e.a.x e.b.x <=
    Shape_spec.most f.a.x f.b.x && Shape_spec.least f.a.x f.b.x <= Shape_spec.most e.a.x e.b.x && Shape_spec.least e.a.y e.b.y <= Shape_spec.most f.a.y
    f.b.y && Shape_spec.least f.a.y f.b.y <= Shape_spec.most e.a.y e.b.y && not (Shape_spec.one_side (Shape_spec.left e f.a.x f.a.y) (Shape_spec.left e
    f.b.x f.b.y)) && not (Shape_spec.one_side (Shape_spec.left f e.a.x e.a.y) (Shape_spec.left f e.b.x e.b.y)))} = Shape_spec.share_point_def e f
let (meets_one_means @ total) (e : Shape_spec.edge) (l : Shape_spec.edge list) : {u_ : unit | Shape_spec.meets_one e l === (match l with [] -> false | f ::
    rest -> Shape_spec.share_point e f || Shape_spec.meets_one e rest)} = Shape_spec.meets_one_def e l
let (edges_meet_means @ total) (k : Shape_spec.edge list) (l : Shape_spec.edge list) : {u_ : unit | Shape_spec.edges_meet k l === (match k with [] -> false
    | e :: rest -> Shape_spec.meets_one e l || Shape_spec.edges_meet rest l)} = Shape_spec.edges_meet_def k l
let (corner_in_means @ total) (k : Shape_spec.edge list) (o : Shape_spec.outline) : {u_ : unit | Shape_spec.corner_in k o === (match k with [] -> false | e
    :: rest -> Shape_spec.belongs o e.a.x e.a.y || Shape_spec.corner_in rest o)} = Shape_spec.corner_in_def k o
let (touches_means @ total) (o : Shape_spec.outline) (p : Shape_spec.outline) : {u_ : unit | Shape_spec.touches o p === (Shape_spec.edges_meet
    (Shape_spec.all_edges o) (Shape_spec.all_edges p) || Shape_spec.corner_in (Shape_spec.all_edges o) p || Shape_spec.corner_in (Shape_spec.all_edges p)
    o)} = Shape_spec.touches_def o p
let (square_means @ total) (v : Bigint.t) : {u_ : unit | Shape_spec.square v === (v * v)} = Shape_spec.square_def v
let (within_means @ total) (e : Shape_spec.edge) (reach : Bigint.t) (x : Bigint.t) (y : Bigint.t) : {u_ : unit | Shape_spec.within e reach x y === (let dx =
    e.b.x - e.a.x in let dy = e.b.y - e.a.y in let along = (x - e.a.x) * dx + (y - e.a.y) * dy in let long = Shape_spec.square dx + Shape_spec.square dy in
    if along <= 0Z then Shape_spec.square (x - e.a.x) + Shape_spec.square (y - e.a.y) <= Shape_spec.square reach else if long <= along then
    Shape_spec.square (x - e.b.x) + Shape_spec.square (y - e.b.y) <= Shape_spec.square reach else Shape_spec.square (Shape_spec.left e x y) <=
    Shape_spec.square reach * long)} = Shape_spec.within_def e reach x y
let (on_ground_means @ total) (kx : Bigint.t) (ky : Bigint.t) (n : Bigint.t) (e : Shape_spec.edge) : {u_ : unit | Shape_spec.on_ground kx ky n e === ({
    Shape_spec.a = { Shape_spec.x = n * kx * e.a.x; y = n * ky * e.a.y }; b = { Shape_spec.x = n * kx * e.b.x; y = n * ky * e.b.y } })} =
    Shape_spec.on_ground_def kx ky n e
let (is_near_means @ total) (kx : Bigint.t) (ky : Bigint.t) (reach : Bigint.t) (n : Bigint.t) (e : Shape_spec.edge) (x : Bigint.t) (y : Bigint.t) : {u_ :
    unit | Shape_spec.is_near kx ky reach n e x y === (Shape_spec.within (Shape_spec.on_ground kx ky n e) (n * reach * 1_000_000_000_000_000Z) (kx * x) (ky
    * y))} = Shape_spec.is_near_def kx ky reach n e x y
let (enters_means @ total) (e : Shape_spec.edge) (q : Shape_spec.box) : {u_ : unit | Shape_spec.enters e q === (let nw = Shape_spec.left e q.west q.north in
    let ne = Shape_spec.left e q.east q.north in let sw = Shape_spec.left e q.west q.south in let se = Shape_spec.left e q.east q.south in Shape_spec.least
    e.a.x e.b.x < q.east && q.west < Shape_spec.most e.a.x e.b.x && Shape_spec.least e.a.y e.b.y < q.north && q.south < Shape_spec.most e.a.y e.b.y &&
    ((e.a.x = e.b.x && e.a.y = e.b.y) || ((nw < 0Z || ne < 0Z || sw < 0Z || se < 0Z) && (0Z < nw || 0Z < ne || 0Z < sw || 0Z < se))))} =
    Shape_spec.enters_def e q
let (corner_times_means @ total) (n : Bigint.t) (c : Shape_spec.corner) : {u_ : unit | Shape_spec.corner_times n c === ({ Shape_spec.x = n * c.x; y = n *
    c.y })} = ()
let (ring_times_means @ total) (n : Bigint.t) (r : Shape_spec.ring) : {u_ : unit | Shape_spec.ring_times n r === (match r with [] -> [] | c :: rest ->
    Shape_spec.corner_times n c :: Shape_spec.ring_times n rest)} = Shape_spec.ring_times_def n r
let (part_times_means @ total) (n : Bigint.t) (p : Shape_spec.part) : {u_ : unit | Shape_spec.part_times n p === (match p with [] -> [] | r :: rest ->
    Shape_spec.ring_times n r :: Shape_spec.part_times n rest)} = Shape_spec.part_times_def n p
let (outline_times_means @ total) (n : Bigint.t) (o : Shape_spec.outline) : {u_ : unit | Shape_spec.outline_times n o === (match o with [] -> [] | p :: rest
    -> Shape_spec.part_times n p :: Shape_spec.outline_times n rest)} = Shape_spec.outline_times_def n o

(* {1 Cells and areas} *)

let (upright_means @ total) (p : Bigint.t) (r : Bigint.t) (weight : Bigint.t) (climbs : Bigint.t) (a : Shape_spec.corner) (b : Shape_spec.corner) : {u_ :
    unit | Cell_spec.upright p r weight climbs a b === ({ Cell_spec.low = a.y; high = b.y; cut = a.x * (b.y - a.y) - a.y * (b.x - a.x); lean = b.x - a.x;
    rise = b.y - a.y; of_part = p; of_ring = r; climbs; weight })} = Cell_spec.upright_def p r weight climbs a b
let (sides_of_means @ total) (p : Bigint.t) (r : Bigint.t) (weight : Bigint.t) (l : Shape_spec.edge list) (more : Cell_spec.side list) : {u_ : unit |
    Cell_spec.sides_of p r weight l more === (match l with | [] -> more | e :: rest -> let later = Cell_spec.sides_of p r weight rest more in if e.a.y <
    e.b.y then Cell_spec.upright p r weight 1Z e.a e.b :: later else if e.b.y < e.a.y then Cell_spec.upright p r weight (-1Z) e.b e.a :: later else later)}
    = Cell_spec.sides_of_def p r weight l more
let (part_sides_means @ total) (p : Bigint.t) (r : Bigint.t) (l : Shape_spec.part) (more : Cell_spec.side list) : {u_ : unit | Cell_spec.part_sides p r l
    more === (match l with [] -> more | g :: rest -> Cell_spec.sides_of p r (if r = 0Z then Shape_spec.direction g else 0Z - Shape_spec.direction g)
    (Shape_spec.ring_edges g) (Cell_spec.part_sides p (r + 1Z) rest more))} = Cell_spec.part_sides_def p r l more
let (outline_sides_means @ total) (p : Bigint.t) (step : Bigint.t) (o : Shape_spec.outline) (more : Cell_spec.side list) : {u_ : unit |
    Cell_spec.outline_sides p step o more === (match o with [] -> more | g :: rest -> Cell_spec.part_sides p 0Z g (Cell_spec.outline_sides (p + step) step
    rest more))} = Cell_spec.outline_sides_def p step o more
let (nowhere_means @ total) (u : unit) : {u_ : unit | Cell_spec.nowhere u === ({ Cell_spec.low = 0Z; high = 0Z; cut = 0Z; lean = 0Z; rise = 1Z; of_part =
    0Z; of_ring = 0Z; climbs = 0Z; weight = 0Z })} = Cell_spec.nowhere_def u
let (height_means @ total) (above : Bigint.t) (below : Bigint.t) : {u_ : unit | Cell_spec.height above below === ({ above; below; of_ = Cell_spec.nowhere ()
    })} = Cell_spec.height_def above below
let (before_means @ total) (p : Cell_spec.item) (q : Cell_spec.item) : {u_ : unit | Cell_spec.before p q === (p.above * q.below <= q.above * p.below)} =
    Cell_spec.before_def p q
let (merged_means @ total) (k : Cell_spec.item list) (l : Cell_spec.item list) : {u_ : unit | Cell_spec.merged k l === (match k with | [] -> l | p ::
    k_later -> (match l with | [] -> k | q :: l_later -> if Cell_spec.before p q then p :: Cell_spec.merged k_later (q :: l_later) else q ::
    Cell_spec.merged (p :: k_later) l_later))} = Cell_spec.merged_def k l
let (merged_by_two_means @ total) (l : Cell_spec.item list list) : {u_ : unit | Cell_spec.merged_by_two l === (match l with [] -> [] | k :: later -> (match
    later with [] -> [ k ] | m :: rest -> Cell_spec.merged k m :: Cell_spec.merged_by_two rest))} = Cell_spec.merged_by_two_def l
let (all_merged_means @ total) (l : Cell_spec.item list list) : {u_ : unit | Cell_spec.all_merged l === (match l with [] -> [] | k :: later ->
    Cell_spec.merged k (Cell_spec.all_merged later))} = Cell_spec.all_merged_def l
let (merged_in_means @ total) (rounds : Bigint.t) (l : Cell_spec.item list list) : {u_ : unit | Cell_spec.merged_in rounds l === (if 0Z < rounds then
    Cell_spec.merged_in (rounds - 1Z) (Cell_spec.merged_by_two l) else Cell_spec.all_merged l)} = Cell_spec.merged_in_def rounds l
let (single_means @ total) (l : Cell_spec.item list) : {u_ : unit | Cell_spec.single l === (match l with [] -> [] | p :: later -> [ p ] :: Cell_spec.single
    later)} = Cell_spec.single_def l
let (sorted_means @ total) (l : Cell_spec.item list) : {u_ : unit | Cell_spec.sorted l === (Cell_spec.merged_in 24Z (Cell_spec.single l))} =
    Cell_spec.sorted_def l
let (inner_means @ total) (bottom : Bigint.t) (top : Bigint.t) (y : Bigint.t) (rest : Cell_spec.item list) : {u_ : unit | Cell_spec.inner bottom top y rest
    === (if bottom < y && y < top then Cell_spec.height y 1Z :: rest else rest)} = Cell_spec.inner_def bottom top y rest
let (side_ends_means @ total) (bottom : Bigint.t) (top : Bigint.t) (l : Cell_spec.side list) (rest : Cell_spec.item list) : {u_ : unit | Cell_spec.side_ends
    bottom top l rest === (match l with [] -> rest | e :: later -> Cell_spec.inner bottom top e.low (Cell_spec.inner bottom top e.high (Cell_spec.side_ends
    bottom top later rest)))} = Cell_spec.side_ends_def bottom top l rest
let (crossing_means @ total) (bottom : Bigint.t) (top : Bigint.t) (e : Cell_spec.side) (f : Cell_spec.side) (rest : Cell_spec.item list) : {u_ : unit |
    Cell_spec.crossing bottom top e f rest === (let from = Shape_spec.most bottom (Shape_spec.most e.low f.low) in let upto = Shape_spec.least top
    (Shape_spec.least e.high f.high) in if from < upto then let turn = e.lean * f.rise - f.lean * e.rise in if turn = 0Z then rest else let v = f.cut *
    e.rise - e.cut * f.rise in let above = if turn < 0Z then 0Z - v else v in let below = if turn < 0Z then 0Z - turn else turn in if from * below < above
    && above < upto * below then Cell_spec.height above below :: rest else rest else rest)} = Cell_spec.crossing_def bottom top e f rest
let (crossings_of_means @ total) (bottom : Bigint.t) (top : Bigint.t) (e : Cell_spec.side) (l : Cell_spec.side list) (rest : Cell_spec.item list) : {u_ :
    unit | Cell_spec.crossings_of bottom top e l rest === (match l with [] -> rest | f :: later -> Cell_spec.crossing bottom top e f (Cell_spec.crossings_of
    bottom top e later rest))} = Cell_spec.crossings_of_def bottom top e l rest
let (crossings_means @ total) (bottom : Bigint.t) (top : Bigint.t) (l : Cell_spec.side list) (rest : Cell_spec.item list) : {u_ : unit | Cell_spec.crossings
    bottom top l rest === (match l with [] -> rest | e :: later -> Cell_spec.crossings_of bottom top e later (Cell_spec.crossings bottom top later rest))} =
    Cell_spec.crossings_def bottom top l rest
let (start_means @ total) (u : unit) : {u_ : unit | Cell_spec.start u === ({ Cell_spec.odd = []; wound = []; sum = 0Z })} = Cell_spec.start_def u
let (has_number_means @ total) (l : Bigint.t list) (v : Bigint.t) : {u_ : unit | Cell_spec.has_number l v === (match l with [] -> false | w :: rest -> w = v
    || Cell_spec.has_number rest v)} = Cell_spec.has_number_def l v
let (without_means @ total) (l : Bigint.t list) (v : Bigint.t) : {u_ : unit | Cell_spec.without l v === (match l with [] -> [] | w :: rest -> if w = v then
    Cell_spec.without rest v else w :: Cell_spec.without rest v)} = Cell_spec.without_def l v
let (turns_of_means @ total) (l : Cell_spec.wound list) (p : Bigint.t) (r : Bigint.t) : {u_ : unit | Cell_spec.turns_of l p r === (match l with [] -> 0Z | w
    :: rest -> if w.p = p && w.r = r then w.k else Cell_spec.turns_of rest p r)} = Cell_spec.turns_of_def l p r
let (without_ring_means @ total) (l : Cell_spec.wound list) (p : Bigint.t) (r : Bigint.t) : {u_ : unit | Cell_spec.without_ring l p r === (match l with []
    -> [] | w :: rest -> if w.p = p && w.r = r then Cell_spec.without_ring rest p r else w :: Cell_spec.without_ring rest p r)} = Cell_spec.without_ring_def
    l p r
let (pass_means @ total) (s : Cell_spec.passed) (e : Cell_spec.side) : {u_ : unit | Cell_spec.pass s e === (let k = Cell_spec.turns_of s.wound e.of_part
    e.of_ring + e.climbs in let others = Cell_spec.without_ring s.wound e.of_part e.of_ring in { Cell_spec.odd = (if Cell_spec.has_number s.odd e.of_part
    then Cell_spec.without s.odd e.of_part else e.of_part :: s.odd); wound = (if k = 0Z then others else { Cell_spec.p = e.of_part; r = e.of_ring; k } ::
    others); sum = s.sum + e.climbs * e.weight })} = Cell_spec.pass_def s e
let (one_of_first_means @ total) (l : Bigint.t list) : {u_ : unit | Cell_spec.one_of_first l === (match l with [] -> false | p :: rest -> 0Z <= p ||
    Cell_spec.one_of_first rest)} = Cell_spec.one_of_first_def l
let (one_of_second_means @ total) (l : Bigint.t list) : {u_ : unit | Cell_spec.one_of_second l === (match l with [] -> false | p :: rest -> p < 0Z ||
    Cell_spec.one_of_second rest)} = Cell_spec.one_of_second_def l
let (hole_wound_means @ total) (all : Cell_spec.wound list) (l : Cell_spec.wound list) (p : Bigint.t) : {u_ : unit | Cell_spec.hole_wound all l p === (match
    l with [] -> false | w :: rest -> (w.p = p && w.r <> 0Z && Cell_spec.turns_of all p w.r <> 0Z) || Cell_spec.hole_wound all rest p)} =
    Cell_spec.hole_wound_def all l p
let (one_round_means @ total) (all : Cell_spec.wound list) (l : Cell_spec.wound list) : {u_ : unit | Cell_spec.one_round all l === (match l with [] -> false
    | w :: rest -> (Cell_spec.turns_of all w.p 0Z <> 0Z && not (Cell_spec.hole_wound all all w.p)) || Cell_spec.one_round all rest)} =
    Cell_spec.one_round_def all l
let (is_in_means @ total) (fill : Shape_spec.fill) (s : Cell_spec.passed) : {u_ : unit | Cell_spec.is_in fill s === (match fill with Shape_spec.Odd ->
    Cell_spec.one_of_first s.odd | Shape_spec.Round -> Cell_spec.one_round s.wound s.wound | Shape_spec.Side -> 1Z <= s.sum)} = Cell_spec.is_in_def fill s
let (at_height_means @ total) (m : Bigint.t) (d : Bigint.t) (l : Cell_spec.side list) : {u_ : unit | Cell_spec.at_height m d l === (match l with | [] -> []
    | e :: later -> if e.low * d <= m && m < e.high * d then { Cell_spec.above = 0Z - (e.cut * d + m * e.lean); below = e.rise; of_ = e } ::
    Cell_spec.at_height m d later else Cell_spec.at_height m d later)} = Cell_spec.at_height_def m d l
let (row_means @ total) (bottom : Cell_spec.item) (top : Cell_spec.item) (held : Cell_spec.passed) (e : Cell_spec.item) (l : Cell_spec.item list) (more :
    Cell_spec.cell list) : {u_ : unit | Cell_spec.row bottom top held e l more === (match l with [] -> more | w :: rest -> { bottom; top; to_west = w;
    to_east = e; held } :: Cell_spec.row bottom top (Cell_spec.pass held w.of_) w rest more)} = Cell_spec.row_def bottom top held e l more
let (mid_above_means @ total) (a : Cell_spec.item) (b : Cell_spec.item) : {u_ : unit | Cell_spec.mid_above a b === (a.above * b.below + b.above * a.below)}
    = ()
let (mid_below_means @ total) (a : Cell_spec.item) (b : Cell_spec.item) : {u_ : unit | Cell_spec.mid_below a b === (2Z * (a.below * b.below))} = ()
let (slab_means @ total) (l : Cell_spec.side list) (a : Cell_spec.item) (b : Cell_spec.item) (more : Cell_spec.cell list) : {u_ : unit | Cell_spec.slab l a
    b more === (match Cell_spec.sorted (Cell_spec.at_height (Cell_spec.mid_above a b) (Cell_spec.mid_below a b) l) with [] -> more | e :: rest ->
    Cell_spec.row a b (Cell_spec.pass (Cell_spec.start ()) e.of_) e rest more)} = Cell_spec.slab_def l a b more
let (slabs_means @ total) (l : Cell_spec.side list) (a : Cell_spec.item) (heights : Cell_spec.item list) (more : Cell_spec.cell list) : {u_ : unit |
    Cell_spec.slabs l a heights more === (match heights with [] -> more | b :: later -> Cell_spec.slab l a b (Cell_spec.slabs l b later more))} =
    Cell_spec.slabs_def l a heights more
let (passing_means @ total) (bottom : Bigint.t) (top : Bigint.t) (l : Cell_spec.side list) : {u_ : unit | Cell_spec.passing bottom top l === (match l with
    [] -> [] | e :: later -> if e.low < top && bottom < e.high then e :: Cell_spec.passing bottom top later else Cell_spec.passing bottom top later)} =
    Cell_spec.passing_def bottom top l
let (strip_means @ total) (l : Cell_spec.side list) (bottom : Bigint.t) (top : Bigint.t) (more : Cell_spec.cell list) : {u_ : unit | Cell_spec.strip l
    bottom top more === (let here = Cell_spec.passing bottom top l in Cell_spec.slabs here (Cell_spec.height bottom 1Z) (Cell_spec.sorted
    (Cell_spec.side_ends bottom top here (Cell_spec.crossings bottom top here [ Cell_spec.height top 1Z ]))) more)} = Cell_spec.strip_def l bottom top more
let (strips_means @ total) (l : Cell_spec.side list) (u : Bigint.t) (bottom : Bigint.t) (top : Bigint.t) : {u_ : unit | Cell_spec.strips l u bottom top ===
    (if 0Z < u && bottom < top then Cell_spec.strip l bottom (bottom + u) (Cell_spec.strips l u (bottom + u) top) else [])} = Cell_spec.strips_def l u
    bottom top
let (count_means @ total) (l : Cell_spec.side list) : {u_ : unit | Cell_spec.count l === (match l with [] -> 0Z | _ :: rest -> 1Z + Cell_spec.count rest)} =
    Cell_spec.count_def l
let (strip_height_means @ total) (l : Cell_spec.side list) (bottom : Bigint.t) (top : Bigint.t) : {u_ : unit | Cell_spec.strip_height l bottom top === ((top
    - bottom) / (1Z + Shape_spec.least (Cell_spec.count l / 16Z) 1000Z) + 1Z)} = Cell_spec.strip_height_def l bottom top
let (lowest_means @ total) (v : Bigint.t) (l : Cell_spec.side list) : {u_ : unit | Cell_spec.lowest v l === (match l with [] -> v | e :: rest ->
    Shape_spec.least e.low (Cell_spec.lowest v rest))} = Cell_spec.lowest_def v l
let (highest_means @ total) (v : Bigint.t) (l : Cell_spec.side list) : {u_ : unit | Cell_spec.highest v l === (match l with [] -> v | e :: rest ->
    Shape_spec.most e.high (Cell_spec.highest v rest))} = Cell_spec.highest_def v l
let (cells_of_means @ total) (o : Shape_spec.outline) : {u_ : unit | Cell_spec.cells_of o === (let l = Cell_spec.outline_sides 0Z 1Z o [] in match l with []
    -> [] | e :: rest -> let bottom = Cell_spec.lowest e.low rest in let top = Cell_spec.highest e.high rest in Cell_spec.strips l (Cell_spec.strip_height
    (Cell_spec.passing bottom top l) bottom top) bottom top)} = Cell_spec.cells_of_def o
let (cells_of_both_means @ total) (o : Shape_spec.outline) (p : Shape_spec.outline) : {u_ : unit | Cell_spec.cells_of_both o p === (let k =
    Cell_spec.outline_sides 0Z 1Z o [] in let l = Cell_spec.outline_sides (-1Z) (-1Z) p [] in match k, l with | e :: k_rest, f :: l_rest -> let bottom =
    Shape_spec.most (Cell_spec.lowest e.low k_rest) (Cell_spec.lowest f.low l_rest) in let top = Shape_spec.least (Cell_spec.highest e.high k_rest)
    (Cell_spec.highest f.high l_rest) in let all = Cell_spec.outline_sides 0Z 1Z o l in Cell_spec.strips all (Cell_spec.strip_height (Cell_spec.passing
    bottom top all) bottom top) bottom top | _ -> [])} = Cell_spec.cells_of_both_def o p
let (none_yet_means @ total) (u : unit) : {u_ : unit | Cell_spec.none_yet u === ({ Cell_spec.n = 0Z; d = 1Z })} = Cell_spec.none_yet_def u
let (plus_means @ total) (a : Cell_spec.fraction) (b : Cell_spec.fraction) : {u_ : unit | Cell_spec.plus a b === (if a.n = 0Z then b else if b.n = 0Z then a
    else { Cell_spec.n = a.n * b.d + b.n * a.d; d = a.d * b.d })} = Cell_spec.plus_def a b
let (cell_area_means @ total) (c : Cell_spec.cell) : {u_ : unit | Cell_spec.cell_area c === (let w = c.to_west in let e = c.to_east in { Cell_spec.n =
    (w.above * e.below - e.above * w.below) * (c.top.above * c.bottom.below - c.bottom.above * c.top.below); d = (w.below * e.below) * Cell_spec.mid_below
    c.bottom c.top * (c.top.below * c.bottom.below) })} = Cell_spec.cell_area_def c
let (has_area_means @ total) (c : Cell_spec.cell) : {u_ : unit | Cell_spec.has_area c === (0Z < (Cell_spec.cell_area c).n)} = Cell_spec.has_area_def c
let (chosen_means @ total) (fill : Shape_spec.fill) (but : Shape_spec.fill option) (c : Cell_spec.cell) : {u_ : unit | Cell_spec.chosen fill but c ===
    (Cell_spec.is_in fill c.held && (match but with None -> true | Some other -> not (Cell_spec.is_in other c.held)))} = Cell_spec.chosen_def fill but c
let (area_sum_means @ total) (fill : Shape_spec.fill) (but : Shape_spec.fill option) (l : Cell_spec.cell list) : {u_ : unit | Cell_spec.area_sum fill but l
    === (match l with [] -> Cell_spec.none_yet () | c :: rest -> let more = Cell_spec.area_sum fill but rest in if Cell_spec.chosen fill but c then
    Cell_spec.plus (Cell_spec.cell_area c) more else more)} = Cell_spec.area_sum_def fill but l
let (alike_means @ total) (c : Cell_spec.cell) : {u_ : unit | Cell_spec.alike c === (not (Shape_spec.differ (Cell_spec.is_in Shape_spec.Odd c.held)
    (Cell_spec.is_in Shape_spec.Round c.held)) && not (Shape_spec.differ (Cell_spec.is_in Shape_spec.Odd c.held) (Cell_spec.is_in Shape_spec.Side c.held)))}
    = Cell_spec.alike_def c
let (all_alike_means @ total) (l : Cell_spec.cell list) : {u_ : unit | Cell_spec.all_alike l === (match l with [] -> true | c :: rest -> (Cell_spec.alike c
    || not (Cell_spec.has_area c)) && Cell_spec.all_alike rest)} = Cell_spec.all_alike_def l
let (some_common_means @ total) (l : Cell_spec.cell list) : {u_ : unit | Cell_spec.some_common l === (match l with [] -> false | c :: rest ->
    (Cell_spec.has_area c && Cell_spec.one_of_first c.held.odd && Cell_spec.one_of_second c.held.odd) || Cell_spec.some_common rest)} =
    Cell_spec.some_common_def l
let (share_area_means @ total) (o : Shape_spec.outline) (p : Shape_spec.outline) : {u_ : unit | Cell_spec.share_area o p === (Cell_spec.some_common
    (Cell_spec.cells_of_both o p))} = Cell_spec.share_area_def o p
let (in_cm2_means @ total) (kx : Bigint.t) (ky : Bigint.t) (f : Cell_spec.fraction) : {u_ : unit | Cell_spec.in_cm2 kx ky f === (let below =
    100_000_000_000_000_000_000_000_000_000_000Z * f.d in (2Z * (kx * ky * f.n) + below) / (2Z * below))} = Cell_spec.in_cm2_def kx ky f

(* {1 Texts} *)

let (join_means @ total) (a : Bigint.t list) (b : Bigint.t list) : {u_ : unit | Text_order.join a b === (match a with [] -> b | c :: rest -> c ::
    Text_order.join rest b)} = Text_order.join_def a b
let (earlier_means @ total) (a : Text_order.letters) (b : Text_order.letters) : {u_ : unit | Text_order.earlier a b === (match a, b with _, [] -> false |
    [], _ -> true | c :: a_rest, d :: b_rest -> if c = d then Text_order.earlier a_rest b_rest else c < d)} = Text_order.earlier_def a b
let (same_text_means @ total) (a : Text_order.letters) (b : Text_order.letters) : {u_ : unit | Text_order.same_text a b === (match a, b with [], [] -> true
    | c :: a_rest, d :: b_rest -> c = d && Text_order.same_text a_rest b_rest | _ -> false)} = Text_order.same_text_def a b
let (put_means @ total) (name : Text_order.letters) (l : Text_order.letters list) : {u_ : unit | Text_order.put name l === (match l with [] -> [ name ] | n
    :: rest -> if Text_order.earlier name n then name :: l else if Text_order.same_text name n then l else n :: Text_order.put name rest)} =
    Text_order.put_def name l
let (in_order_means @ total) (l : Text_order.letters option list) : {u_ : unit | Text_order.in_order l === (match l with [] -> [] | None :: rest ->
    Text_order.in_order rest | Some n :: rest -> Text_order.put n (Text_order.in_order rest))} = Text_order.in_order_def l
let (decimal_means @ total) (v : Bigint.t) (rest : Text_order.letters) : {u_ : unit | Text_order.decimal v rest === (if v < 10Z then (48Z + v) :: rest else
    Text_order.decimal (v / 10Z) ((48Z + v mod 10Z) :: rest))} = Text_order.decimal_def v rest
let (hex_means @ total) (v : Bigint.t) : {u_ : unit | Text_order.hex v === (if v < 10Z then 48Z + v else 87Z + v)} = Text_order.hex_def v

(* {1 Pairs and groups} *)

let (meets_means @ total) (how : Meet_spec.meet) (o : Shape_spec.outline) (p : Shape_spec.outline) : {u_ : unit | Meet_spec.meets how o p === (match how
    with Meet_spec.Touch -> Shape_spec.touches o p | Meet_spec.Area -> Cell_spec.share_area o p)} = Meet_spec.meets_def how o p
let (length_means @ total) (l : Text_order.letters option list) : {u_ : unit | Meet_spec.length l === (match l with [] -> 0Z | _ :: rest -> 1Z +
    Meet_spec.length rest)} = Meet_spec.length_def l
let (how_many_means @ total) (l : Text_order.letters list) : {u_ : unit | Meet_spec.how_many l === (match l with [] -> 0Z | _ :: rest -> 1Z +
    Meet_spec.how_many rest)} = Meet_spec.how_many_def l
let (pairs_of_means @ total) (how : Meet_spec.meet) (o : Shape_spec.outline) (i : Bigint.t) (ponds : Shape_spec.outline list) (j : Bigint.t) (more :
    Meet_spec.pair list) : {u_ : unit | Meet_spec.pairs_of how o i ponds j more === (match ponds with [] -> more | p :: rest -> let later =
    Meet_spec.pairs_of how o i rest (j + 1Z) more in if Meet_spec.meets how o p then { Meet_spec.body = i; pond = 0Z - j } :: later else later)} =
    Meet_spec.pairs_of_def how o i ponds j more
let (pairs_means @ total) (how : Meet_spec.meet) (bodies : Shape_spec.outline list) (i : Bigint.t) (ponds : Shape_spec.outline list) : {u_ : unit |
    Meet_spec.pairs how bodies i ponds === (match bodies with [] -> [] | o :: rest -> Meet_spec.pairs_of how o i ponds 1Z (Meet_spec.pairs how rest (i + 1Z)
    ponds))} = Meet_spec.pairs_def how bodies i ponds
let (has_means @ total) (l : Bigint.t list) (v : Bigint.t) : {u_ : unit | Meet_spec.has l v === (match l with [] -> false | w :: rest -> w = v ||
    Meet_spec.has rest v)} = Meet_spec.has_def l v
let (with__means @ total) (v : Bigint.t) (l : Bigint.t list) : {u_ : unit | Meet_spec.with_ v l === (if Meet_spec.has l v then l else v :: l)} =
    Meet_spec.with__def v l
let (swept_once_means @ total) (group : Bigint.t list) (l : Meet_spec.pair list) : {u_ : unit | Meet_spec.swept_once group l === (match l with | [] -> {
    group; left_ = []; moved = false } | p :: rest -> if Meet_spec.has group p.body || Meet_spec.has group p.pond then begin let s = Meet_spec.swept_once
    (Meet_spec.with_ p.body (Meet_spec.with_ p.pond group)) rest in { group = s.group; left_ = s.left_; moved = true } end else begin let s =
    Meet_spec.swept_once group rest in { group = s.group; left_ = p :: s.left_; moved = s.moved } end)} = Meet_spec.swept_once_def group l
let (tied_means @ total) (group : Bigint.t list) (l : Meet_spec.pair list) : {u_ : unit | Meet_spec.tied group l === (let s = Meet_spec.swept_once group l
    in if s.moved then Meet_spec.tied s.group s.left_ else s.group)} = Meet_spec.tied_def group l
let (number_of_outlines_means @ total) (l : Shape_spec.outline list) : {u_ : unit | Meet_spec.number_of_outlines l === (match l with [] -> 0Z | _ :: rest ->
    1Z + Meet_spec.number_of_outlines rest)} = Meet_spec.number_of_outlines_def l

(* {1 Census} *)

let (has_name_means @ total) (l : Text_order.letters list) (n : Text_order.letters) : {u_ : unit | Census_spec.has_name l n === (match l with [] -> false |
    m :: rest -> Text_order.same_text m n || Census_spec.has_name rest n)} = Census_spec.has_name_def l n

(* {1 Writing a question} *)

let (corners_count_means @ total) (r : Shape_spec.ring) : {u_ : unit | Question_spec.corners_count r === (match r with [] -> 0Z | _ :: rest -> 1Z +
    Question_spec.corners_count rest)} = Question_spec.corners_count_def r
let (shapes_count_means @ total) (l : Map_spec.shape list) : {u_ : unit | Question_spec.shapes_count l === (match l with [] -> 0Z | _ :: rest -> 1Z +
    Question_spec.shapes_count rest)} = Question_spec.shapes_count_def l
let (cols_count_means @ total) (l : Bigint.t option list) : {u_ : unit | Question_spec.cols_count l === (match l with [] -> 0Z | _ :: rest -> 1Z +
    Question_spec.cols_count rest)} = Question_spec.cols_count_def l
let (letters_means @ total) (n : Text_order.letters) : {u_ : unit | Question_spec.letters n === (match n with [] -> 0Z | _ :: rest -> 1Z +
    Question_spec.letters rest)} = Question_spec.letters_def n
let (or_none_means @ total) (l : Meet_spec.place list option) : {u_ : unit | Question_spec.or_none l === (match l with None -> [] | Some l -> l)} =
    Question_spec.or_none_def l
let (points_count_means @ total) (l : Census_spec.point list) : {u_ : unit | Question_spec.points_count l === (match l with [] -> 0Z | _ :: rest -> 1Z +
    Question_spec.points_count rest)} = Question_spec.points_count_def l
let (ring_written_means @ total) (r : Shape_spec.ring) (more : Bigint.t list) : {u_ : unit | Question_spec.ring_written r more === (match r with [] -> more
    | c :: rest -> c.x :: c.y :: Question_spec.ring_written rest more)} = Question_spec.ring_written_def r more
let (rings_count_means @ total) (p : Shape_spec.part) : {u_ : unit | Question_spec.rings_count p === (match p with [] -> 0Z | _ :: rest -> 1Z +
    Question_spec.rings_count rest)} = Question_spec.rings_count_def p
let (rings_written_means @ total) (p : Shape_spec.part) (more : Bigint.t list) : {u_ : unit | Question_spec.rings_written p more === (match p with [] ->
    more | r :: rest -> Question_spec.corners_count r :: Question_spec.ring_written r (Question_spec.rings_written rest more))} =
    Question_spec.rings_written_def p more
let (parts_count_means @ total) (o : Shape_spec.outline) : {u_ : unit | Question_spec.parts_count o === (match o with [] -> 0Z | _ :: rest -> 1Z +
    Question_spec.parts_count rest)} = Question_spec.parts_count_def o
let (parts_written_means @ total) (o : Shape_spec.outline) (more : Bigint.t list) : {u_ : unit | Question_spec.parts_written o more === (match o with [] ->
    more | p :: rest -> Question_spec.rings_count p :: Question_spec.rings_written p (Question_spec.parts_written rest more))} =
    Question_spec.parts_written_def o more
let (outline_written_means @ total) (o : Shape_spec.outline) (more : Bigint.t list) : {u_ : unit | Question_spec.outline_written o more ===
    (Question_spec.parts_count o :: Question_spec.parts_written o more)} = Question_spec.outline_written_def o more
let (maybe_written_means @ total) (v : Bigint.t option) (more : Bigint.t list) : {u_ : unit | Question_spec.maybe_written v more === (match v with None ->
    0Z :: more | Some v -> 1Z :: v :: more)} = Question_spec.maybe_written_def v more
let (text_written_means @ total) (n : Text_order.letters) (more : Bigint.t list) : {u_ : unit | Question_spec.text_written n more === (Question_spec.letters
    n :: Text_order.join n more)} = Question_spec.text_written_def n more
let (name_written_means @ total) (n : Text_order.letters option) (more : Bigint.t list) : {u_ : unit | Question_spec.name_written n more === (match n with
    None -> -1Z :: more | Some n -> Question_spec.text_written n more)} = Question_spec.name_written_def n more
let (names_written_means @ total) (l : Text_order.letters list) (more : Bigint.t list) : {u_ : unit | Question_spec.names_written l more === (match l with
    [] -> more | n :: rest -> Question_spec.text_written n (Question_spec.names_written rest more))} = Question_spec.names_written_def l more
let (fields_written_means @ total) (l : Text_order.letters option list) (more : Bigint.t list) : {u_ : unit | Question_spec.fields_written l more === (match
    l with [] -> more | n :: rest -> Question_spec.name_written n (Question_spec.fields_written rest more))} = Question_spec.fields_written_def l more

(* {1 Which number of the line is which} *)

let (fill_code_means @ total) (f : Shape_spec.fill) : {u_ : unit | Asked_spec.fill_code f === (match f with Shape_spec.Odd -> 0Z | Shape_spec.Round -> 1Z |
    Shape_spec.Side -> 2Z)} = Asked_spec.fill_code_def f
let (source_code_means @ total) (s : Map_spec.source) : {u_ : unit | Asked_spec.source_code s === (match s with Map_spec.Column -> 0Z | Map_spec.Each -> 1Z
    | Map_spec.Drawn -> 2Z)} = Asked_spec.source_code_def s
let (take_code_means @ total) (k : Map_spec.take) : {u_ : unit | Asked_spec.take_code k === (match k with Map_spec.Centre -> 0Z | Map_spec.Touched -> 1Z)} =
    Asked_spec.take_code_def k
let (meet_code_means @ total) (m : Meet_spec.meet) : {u_ : unit | Asked_spec.meet_code m === (match m with Meet_spec.Touch -> 0Z | Meet_spec.Area -> 1Z)} =
    Asked_spec.meet_code_def m
let (join_code_means @ total) (j : Meet_spec.join) : {u_ : unit | Asked_spec.join_code j === (match j with Meet_spec.Groups -> 0Z | Meet_spec.Each_body ->
    1Z)} = Asked_spec.join_code_def j
let (noarea_code_means @ total) (n : Census_spec.noarea) : {u_ : unit | Asked_spec.noarea_code n === (match n with Census_spec.Zero -> 0Z | Census_spec.Only
    -> 1Z)} = Asked_spec.noarea_code_def n
let (keep_code_means @ total) (k : Census_spec.keep) : {u_ : unit | Asked_spec.keep_code k === (match k with Census_spec.Closest -> 0Z | Census_spec.First
    -> 1Z)} = Asked_spec.keep_code_def k
let (shapes_asked_means @ total) (l : Map_spec.shape list) (more : Bigint.t list) : {u_ : unit | Asked_spec.shapes_asked l more === (match l with [] -> more
    | s :: rest -> Question_spec.maybe_written s.drawn (Question_spec.maybe_written s.stored (Asked_spec.shapes_asked rest more)))} =
    Asked_spec.shapes_asked_def l more
let (row_asked_means @ total) (l : Bigint.t option list) (more : Bigint.t list) : {u_ : unit | Asked_spec.row_asked l more === (match l with [] -> more | v
    :: rest -> Question_spec.maybe_written v (Asked_spec.row_asked rest more))} = Asked_spec.row_asked_def l more
let (rows_asked_means @ total) (l : Bigint.t option list list) (more : Bigint.t list) : {u_ : unit | Asked_spec.rows_asked l more === (match l with [] ->
    more | r :: rest -> Question_spec.cols_count r :: Asked_spec.row_asked r (Asked_spec.rows_asked rest more))} = Asked_spec.rows_asked_def l more
let (rows_count_means @ total) (l : Bigint.t option list list) : {u_ : unit | Asked_spec.rows_count l === (match l with [] -> 0Z | _ :: rest -> 1Z +
    Asked_spec.rows_count rest)} = Asked_spec.rows_count_def l
let (map_asked_means @ total) (m : Map_spec.map) (more : Bigint.t list) : {u_ : unit | Asked_spec.map_asked m more === (m.x0 :: m.y0 :: m.dx :: m.dy ::
    Asked_spec.rows_count m.rows :: Asked_spec.rows_asked m.rows more)} = Asked_spec.map_asked_def m more
let (outlines_asked_means @ total) (l : Shape_spec.outline list) (more : Bigint.t list) : {u_ : unit | Asked_spec.outlines_asked l more === (match l with []
    -> more | o :: rest -> Question_spec.outline_written o (Asked_spec.outlines_asked rest more))} = Asked_spec.outlines_asked_def l more
let (places_asked_means @ total) (l : Meet_spec.place list) (more : Bigint.t list) : {u_ : unit | Asked_spec.places_asked l more === (match l with [] ->
    more | p :: rest -> Question_spec.name_written p.name (Question_spec.outline_written p.land_ (Asked_spec.places_asked rest more)))} =
    Asked_spec.places_asked_def l more
let (places_count_means @ total) (l : Meet_spec.place list) : {u_ : unit | Asked_spec.places_count l === (match l with [] -> 0Z | _ :: rest -> 1Z +
    Asked_spec.places_count rest)} = Asked_spec.places_count_def l
let (waters_count_means @ total) (l : Census_spec.water list) : {u_ : unit | Asked_spec.waters_count l === (match l with [] -> 0Z | _ :: rest -> 1Z +
    Asked_spec.waters_count rest)} = Asked_spec.waters_count_def l
let (fields_asked_means @ total) (l : Text_order.letters option list) (more : Bigint.t list) : {u_ : unit | Asked_spec.fields_asked l more ===
    (Meet_spec.length l :: Question_spec.fields_written l more)} = Asked_spec.fields_asked_def l more
let (waters_asked_means @ total) (l : Census_spec.water list) (more : Bigint.t list) : {u_ : unit | Asked_spec.waters_asked l more === (match l with [] ->
    more | w :: rest -> w.size_ :: Asked_spec.fields_asked w.own (Question_spec.outline_written w.land_ (Asked_spec.waters_asked rest more)))} =
    Asked_spec.waters_asked_def l more
let (points_asked_means @ total) (l : Census_spec.point list) (more : Bigint.t list) : {u_ : unit | Asked_spec.points_asked l more === (match l with [] ->
    more | p :: rest -> p.px :: p.py :: p.pkx :: p.pky :: Question_spec.maybe_written p.psize (Asked_spec.fields_asked p.fields (Asked_spec.points_asked
    rest more)))} = Asked_spec.points_asked_def l more
let (villages_asked_means @ total) (v : Meet_spec.place list option) (more : Bigint.t list) : {u_ : unit | Asked_spec.villages_asked v more === (match v
    with None -> -1Z :: more | Some l -> Asked_spec.places_count l :: Asked_spec.places_asked l more)} = Asked_spec.villages_asked_def v more
let (asked_means @ total) (q : Question_spec.question) : {u_ : unit | Asked_spec.asked q === (match q with | Question_spec.Repair (fill, kx, ky, o, l) -> 2Z
    :: Asked_spec.fill_code fill :: kx :: ky :: Question_spec.outline_written o (Question_spec.corners_count l :: Question_spec.ring_written l []) |
    Question_spec.Remain (source, least, l) -> 3Z :: Asked_spec.source_code source :: least :: Question_spec.shapes_count l :: Asked_spec.shapes_asked l []
    | Question_spec.Pixels (b, m, n, o) -> 4Z :: Asked_spec.take_code b.take :: b.kx :: b.ky :: b.size :: b.grow :: b.small :: Question_spec.outline_written
    o (Asked_spec.map_asked m (Asked_spec.map_asked n [])) | Question_spec.Places (how, l, w, v) -> 5Z :: Asked_spec.meet_code how ::
    Meet_spec.number_of_outlines l :: Asked_spec.outlines_asked l (Asked_spec.places_count w :: Asked_spec.places_asked w (Asked_spec.villages_asked v []))
    | Question_spec.Records c -> 6Z :: Asked_spec.noarea_code c.noarea :: Asked_spec.keep_code c.keep :: c.reach :: Meet_spec.how_many c.columns ::
    Question_spec.names_written c.columns (Meet_spec.how_many c.census_columns :: Question_spec.names_written c.census_columns (Asked_spec.waters_count
    c.waters :: Asked_spec.waters_asked c.waters (Question_spec.points_count c.points :: Asked_spec.points_asked c.points []))) | Question_spec.Merge (how,
    join, l, k) -> 7Z :: Asked_spec.meet_code how :: Asked_spec.join_code join :: Meet_spec.number_of_outlines l :: Asked_spec.outlines_asked l
    (Meet_spec.number_of_outlines k :: Asked_spec.outlines_asked k []))} = Asked_spec.asked_def q
let (is_letter_means @ total) (c : Bigint.t) : {u_ : unit | Asked_spec.is_letter c === (0Z <= c && c <= 1_114_111Z && not (55_296Z <= c && c <= 57_343Z))} =
    Asked_spec.is_letter_def c
let (all_letters_means @ total) (n : Text_order.letters) : {u_ : unit | Asked_spec.all_letters n === (match n with [] -> true | c :: rest ->
    Asked_spec.is_letter c && Asked_spec.all_letters rest)} = Asked_spec.all_letters_def n
let (letters_or_none_means @ total) (n : Text_order.letters option) : {u_ : unit | Asked_spec.letters_or_none n === (match n with None -> true | Some n ->
    Asked_spec.all_letters n)} = Asked_spec.letters_or_none_def n
let (all_texts_means @ total) (l : Text_order.letters list) : {u_ : unit | Asked_spec.all_texts l === (match l with [] -> true | n :: rest ->
    Asked_spec.all_letters n && Asked_spec.all_texts rest)} = Asked_spec.all_texts_def l
let (all_names_means @ total) (l : Meet_spec.place list) : {u_ : unit | Asked_spec.all_names l === (match l with [] -> true | p :: rest ->
    Asked_spec.letters_or_none p.name && Asked_spec.all_names rest)} = Asked_spec.all_names_def l
let (all_fields_means @ total) (l : Text_order.letters option list) : {u_ : unit | Asked_spec.all_fields l === (match l with [] -> true | n :: rest ->
    Asked_spec.letters_or_none n && Asked_spec.all_fields rest)} = Asked_spec.all_fields_def l
let (all_waters_means @ total) (l : Census_spec.water list) : {u_ : unit | Asked_spec.all_waters l === (match l with [] -> true | w :: rest ->
    Asked_spec.all_fields w.own && Asked_spec.all_waters rest)} = Asked_spec.all_waters_def l
let (all_points_means @ total) (l : Census_spec.point list) : {u_ : unit | Asked_spec.all_points l === (match l with [] -> true | p :: rest ->
    Asked_spec.all_fields p.fields && Asked_spec.all_points rest)} = Asked_spec.all_points_def l
let (in_unicode_means @ total) (q : Question_spec.question) : {u_ : unit | Asked_spec.in_unicode q === (match q with | Question_spec.Places (_, _, w, v) ->
    Asked_spec.all_names w && Asked_spec.all_names (Question_spec.or_none v) | Question_spec.Records c -> Asked_spec.all_texts c.columns &&
    Asked_spec.all_texts c.census_columns && Asked_spec.all_waters c.waters && Asked_spec.all_points c.points | _ -> true)} = Asked_spec.in_unicode_def q

(* {1 The rule once more: points and reasons} *)

let (amount_means @ total) (l : ('a : immutable_data) list) : {u_ : unit | Plain.amount l === (match l with [] -> 0Z | _ :: rest -> Plain.amount rest + 1Z)}
    = Plain.amount_def l
let (counts_up_means @ total) (p : Shape_spec.corner) (q : Shape_spec.corner) (x : Bigint.t) (y : Bigint.t) : {u_ : unit | Plain.counts_up p q x y === (p.y
    <= y && y < q.y && x * (q.y - p.y) < p.x * (q.y - p.y) + (y - p.y) * (q.x - p.x))} = Plain.counts_up_def p q x y
let (last_of_means @ total) (c : Shape_spec.corner) (r : Shape_spec.ring) : {u_ : unit | Plain.last_of c r === (match r with [] -> c | d :: rest ->
    Plain.last_of d rest)} = Plain.last_of_def c r
let (ups_means @ total) (before_ : Shape_spec.corner) (r : Shape_spec.ring) (x : Bigint.t) (y : Bigint.t) : {u_ : unit | Plain.ups before_ r x y === (match
    r with [] -> 0Z | c :: rest -> (if Plain.counts_up before_ c x y then 1Z else 0Z) + Plain.ups c rest x y)} = Plain.ups_def before_ r x y
let (downs_means @ total) (before_ : Shape_spec.corner) (r : Shape_spec.ring) (x : Bigint.t) (y : Bigint.t) : {u_ : unit | Plain.downs before_ r x y ===
    (match r with [] -> 0Z | c :: rest -> (if Plain.counts_up c before_ x y then 1Z else 0Z) + Plain.downs c rest x y)} = Plain.downs_def before_ r x y
let (up_in_means @ total) (r : Shape_spec.ring) (x : Bigint.t) (y : Bigint.t) : {u_ : unit | Plain.up_in r x y === (match r with [] -> 0Z | c :: rest ->
    Plain.ups (Plain.last_of c rest) r x y)} = Plain.up_in_def r x y
let (down_in_means @ total) (r : Shape_spec.ring) (x : Bigint.t) (y : Bigint.t) : {u_ : unit | Plain.down_in r x y === (match r with [] -> 0Z | c :: rest ->
    Plain.downs (Plain.last_of c rest) r x y)} = Plain.down_in_def r x y
let (around_means @ total) (before_ : Shape_spec.corner) (r : Shape_spec.ring) : {u_ : unit | Plain.around before_ r === (match r with [] -> 0Z | c :: rest
    -> before_.x * c.y - c.x * before_.y + Plain.around c rest)} = Plain.around_def before_ r
let (is_plain_way_means @ total) (r : Shape_spec.ring) : {u_ : unit | Plain.is_plain_way r === (match r with [] -> false | c :: rest -> 0Z < Plain.around
    (Plain.last_of c rest) r)} = Plain.is_plain_way_def r
let (rings_with_means @ total) (p : Shape_spec.part) (x : Bigint.t) (y : Bigint.t) : {u_ : unit | Plain.rings_with p x y === (match p with [] -> 0Z | r ::
    rest -> (if (Plain.up_in r x y + Plain.down_in r x y) mod 2Z = 1Z then 1Z else 0Z) + Plain.rings_with rest x y)} = Plain.rings_with_def p x y
let (by_odd_means @ total) (o : Shape_spec.outline) (x : Bigint.t) (y : Bigint.t) : {u_ : unit | Plain.by_odd o x y === (match o with [] -> false | p ::
    rest -> if Plain.rings_with p x y mod 2Z = 1Z then true else Plain.by_odd rest x y)} = Plain.by_odd_def o x y
let (wound_in_means @ total) (p : Shape_spec.part) (x : Bigint.t) (y : Bigint.t) : {u_ : unit | Plain.wound_in p x y === (match p with [] -> 0Z | r :: rest
    -> (if Plain.up_in r x y = Plain.down_in r x y then 0Z else 1Z) + Plain.wound_in rest x y)} = Plain.wound_in_def p x y
let (by_round_means @ total) (o : Shape_spec.outline) (x : Bigint.t) (y : Bigint.t) : {u_ : unit | Plain.by_round o x y === (match o with [] -> false | p ::
    rest -> (match p with [] -> Plain.by_round rest x y | first :: holes -> if Plain.up_in first x y = Plain.down_in first x y || 0Z < Plain.wound_in holes
    x y then Plain.by_round rest x y else true))} = Plain.by_round_def o x y
let (part_sum_means @ total) (sign : Bigint.t) (p : Shape_spec.part) (x : Bigint.t) (y : Bigint.t) : {u_ : unit | Plain.part_sum sign p x y === (match p
    with [] -> 0Z | r :: rest -> sign * (if Plain.is_plain_way r then Plain.up_in r x y - Plain.down_in r x y else Plain.down_in r x y - Plain.up_in r x y)
    + Plain.part_sum (-1Z) rest x y)} = Plain.part_sum_def sign p x y
let (total_sum_means @ total) (o : Shape_spec.outline) (x : Bigint.t) (y : Bigint.t) : {u_ : unit | Plain.total_sum o x y === (match o with [] -> 0Z | p ::
    rest -> Plain.part_sum 1Z p x y + Plain.total_sum rest x y)} = Plain.total_sum_def o x y
let (is_there_means @ total) (fill : Shape_spec.fill) (o : Shape_spec.outline) (x : Bigint.t) (y : Bigint.t) : {u_ : unit | Plain.is_there fill o x y ===
    (match fill with Shape_spec.Odd -> Plain.by_odd o x y | Shape_spec.Round -> Plain.by_round o x y | Shape_spec.Side -> 0Z < Plain.total_sum o x y)} =
    Plain.is_there_def fill o x y
let (degrees_means @ total) (v : Bigint.t) : {u_ : unit | Plain.degrees v === (v * 1_000_000_000_000_000Z)} = ()
let (out_of_range_means @ total) (c : Shape_spec.corner) : {u_ : unit | Plain.out_of_range c === (c.x < Plain.degrees (-180Z) || Plain.degrees 180Z < c.x ||
    c.y < Plain.degrees (-60Z) || Plain.degrees 60Z < c.y)} = Plain.out_of_range_def c
let (one_out_means @ total) (l : Shape_spec.corner list) : {u_ : unit | Plain.one_out l === (match l with [] -> false | c :: rest -> if Plain.out_of_range c
    then true else Plain.one_out rest)} = Plain.one_out_def l
let (ring_out_means @ total) (p : Shape_spec.part) : {u_ : unit | Plain.ring_out p === (match p with [] -> false | r :: rest -> if Plain.one_out r then true
    else Plain.ring_out rest)} = Plain.ring_out_def p
let (corner_out_means @ total) (o : Shape_spec.outline) : {u_ : unit | Plain.corner_out o === (match o with [] -> false | p :: rest -> if Plain.ring_out p
    then true else Plain.corner_out rest)} = Plain.corner_out_def o
let (one_corner_out_means @ total) (l : Shape_spec.outline list) : {u_ : unit | Plain.one_corner_out l === (match l with [] -> false | o :: rest -> if
    Plain.corner_out o then true else Plain.one_corner_out rest)} = Plain.one_corner_out_def l
let (corners_of_means @ total) (p : Shape_spec.part) : {u_ : unit | Plain.corners_of p === (match p with [] -> 0Z | r :: rest -> Plain.corners_of rest +
    Plain.amount r)} = Plain.corners_of_def p
let (rings_and_corners_means @ total) (o : Shape_spec.outline) : {u_ : unit | Plain.rings_and_corners o === (match o with [] -> 0Z | p :: rest ->
    Plain.rings_and_corners rest + (Plain.amount p + Plain.corners_of p))} = Plain.rings_and_corners_def o
let (things_in_means @ total) (o : Shape_spec.outline) : {u_ : unit | Plain.things_in o === (1Z + Plain.amount o + Plain.rings_and_corners o)} =
    Plain.things_in_def o
let (things_in_all_means @ total) (l : Shape_spec.outline list) : {u_ : unit | Plain.things_in_all l === (match l with [] -> 0Z | o :: rest ->
    Plain.things_in_all rest + Plain.things_in o)} = Plain.things_in_all_def l
let (lands_means @ total) (l : Meet_spec.place list) : {u_ : unit | Plain.lands l === (match l with [] -> [] | p :: rest -> p.land_ :: Plain.lands rest)} =
    Plain.lands_def l
let (lands_of_waters_means @ total) (l : Census_spec.water list) : {u_ : unit | Plain.lands_of_waters l === (match l with [] -> [] | w :: rest -> w.land_ ::
    Plain.lands_of_waters rest)} = Plain.lands_of_waters_def l
let (bad_scale_means @ total) (kx : Bigint.t) (ky : Bigint.t) : {u_ : unit | Plain.bad_scale kx ky === (kx < 1Z || 120_000_000Z < kx || ky < 1Z ||
    120_000_000Z < ky)} = Plain.bad_scale_def kx ky
let (bad_area_means @ total) (v : Bigint.t) : {u_ : unit | Plain.bad_area v === (v < 0Z || 100_000_000Z * 1_000_000_000Z < v)} = Plain.bad_area_def v
let (bad_known_means @ total) (v : Bigint.t option) : {u_ : unit | Plain.bad_known v === (match v with None -> false | Some v -> Plain.bad_area v)} =
    Plain.bad_known_def v
let (bad_shape_means @ total) (l : Map_spec.shape list) : {u_ : unit | Plain.bad_shape l === (match l with [] -> false | s :: rest -> if Plain.bad_known
    s.drawn || Plain.bad_known s.stored then true else Plain.bad_shape rest)} = Plain.bad_shape_def l
let (all_pixels_means @ total) (l : Bigint.t option list list) : {u_ : unit | Plain.all_pixels l === (match l with [] -> 0Z | r :: rest -> Plain.all_pixels
    rest + Plain.amount r)} = Plain.all_pixels_def l
let (bad_grid_means @ total) (m : Map_spec.map) : {u_ : unit | Plain.bad_grid m === (Plain.out_of_range { Shape_spec.x = m.x0; y = m.y0 } || m.dx < 1Z ||
    Plain.degrees 1Z < m.dx || m.dy < 1Z || Plain.degrees 1Z < m.dy)} = Plain.bad_grid_def m
let (uneven_rows_means @ total) (l : Bigint.t option list list) : {u_ : unit | Plain.uneven_rows l === (match l with [] -> false | r :: rest -> (match rest
    with [] -> false | s :: _ -> if Plain.amount r = Plain.amount s then Plain.uneven_rows rest else true))} = Plain.uneven_rows_def l
let (bad_value_means @ total) (r : Bigint.t option list) : {u_ : unit | Plain.bad_value r === (match r with [] -> false | v :: rest -> (match v with None ->
    Plain.bad_value rest | Some v -> if v < -1_000_000_000_000_000Z || 1_000_000_000_000_000Z < v then true else Plain.bad_value rest))} =
    Plain.bad_value_def r
let (bad_row_means @ total) (l : Bigint.t option list list) : {u_ : unit | Plain.bad_row l === (match l with [] -> false | r :: rest -> if Plain.bad_value r
    then true else Plain.bad_row rest)} = Plain.bad_row_def l
let (long_name_means @ total) (l : Meet_spec.place list) : {u_ : unit | Plain.long_name l === (match l with [] -> false | p :: rest -> (match p.name with
    None -> Plain.long_name rest | Some n -> if 10_000Z < Plain.amount n then true else Plain.long_name rest))} = Plain.long_name_def l
let (no_name_means @ total) (l : Meet_spec.place list) : {u_ : unit | Plain.no_name l === (match l with [] -> false | p :: rest -> (match p.name with None
    -> true | Some _ -> Plain.no_name rest))} = Plain.no_name_def l
let (bad_point_scale_means @ total) (l : Census_spec.point list) : {u_ : unit | Plain.bad_point_scale l === (match l with [] -> false | p :: rest -> if
    Plain.bad_scale p.pkx p.pky then true else Plain.bad_point_scale rest)} = Plain.bad_point_scale_def l
let (point_out_means @ total) (l : Census_spec.point list) : {u_ : unit | Plain.point_out l === (match l with [] -> false | p :: rest -> if
    Plain.out_of_range { Shape_spec.x = p.px; y = p.py } then true else Plain.point_out rest)} = Plain.point_out_def l
let (bad_size_means @ total) (v : Bigint.t) : {u_ : unit | Plain.bad_size v === (v < 0Z || 10_000_000Z * 1_000_000Z < v)} = Plain.bad_size_def v
let (bad_water_means @ total) (l : Census_spec.water list) : {u_ : unit | Plain.bad_water l === (match l with [] -> false | w :: rest -> if Plain.bad_size
    w.size_ then true else Plain.bad_water rest)} = Plain.bad_water_def l
let (bad_point_means @ total) (l : Census_spec.point list) : {u_ : unit | Plain.bad_point l === (match l with [] -> false | p :: rest -> (match p.psize with
    None -> Plain.bad_point rest | Some v -> if Plain.bad_size v then true else Plain.bad_point rest))} = Plain.bad_point_def l
let (equal_texts_means @ total) (a : Bigint.t list) (b : Bigint.t list) : {u_ : unit | Plain.equal_texts a b === (match a with [] -> (match b with [] ->
    true | _ -> false) | c :: a -> (match b with [] -> false | d :: b -> if c = d then Plain.equal_texts a b else false))} = Plain.equal_texts_def a b
let (named_means @ total) (n : Bigint.t list) (l : Bigint.t list list) : {u_ : unit | Plain.named n l === (match l with [] -> false | m :: rest -> if
    Plain.equal_texts n m then true else Plain.named n rest)} = Plain.named_def n l
let (twice_means @ total) (l : Bigint.t list list) : {u_ : unit | Plain.twice l === (match l with [] -> false | n :: rest -> if Plain.named n rest then true
    else Plain.twice rest)} = Plain.twice_def l
let (water_row_off_means @ total) (n : Bigint.t) (l : Census_spec.water list) : {u_ : unit | Plain.water_row_off n l === (match l with [] -> false | w ::
    rest -> if Plain.amount w.own = n then Plain.water_row_off n rest else true)} = Plain.water_row_off_def n l
let (point_row_off_means @ total) (n : Bigint.t) (l : Census_spec.point list) : {u_ : unit | Plain.point_row_off n l === (match l with [] -> false | p ::
    rest -> if Plain.amount p.fields = n then Plain.point_row_off n rest else true)} = Plain.point_row_off_def n l
let (section_means @ total) (q : Question_spec.question) : {u_ : unit | Plain.section q === (match q with Question_spec.Repair _ -> 2Z |
    Question_spec.Remain _ -> 3Z | Question_spec.Pixels _ -> 4Z | Question_spec.Places _ -> 5Z | Question_spec.Records _ -> 6Z | Question_spec.Merge _ ->
    7Z)} = Plain.section_def q
let (is_against_means @ total) (q : Question_spec.question) (k : Bigint.t) : {u_ : unit | Plain.is_against q k === (match q with | Question_spec.Repair (_,
    kx, ky, o, l) -> if k = 1Z then 100_000_000Z < Plain.things_in o + Plain.amount l else if k = 2Z then Plain.bad_scale kx ky else if k = 3Z then
    Plain.corner_out o else if k = 4Z then Plain.one_out l else false | Question_spec.Remain (_, least, l) -> if k = 1Z then 1_000_000Z < Plain.amount l
    else if k = 2Z then Plain.bad_area least else if k = 3Z then Plain.bad_shape l else false | Question_spec.Pixels (b, m, n, o) -> if k = 1Z then
    100_000_000Z < Plain.things_in o || 1_000_000_000Z < Plain.all_pixels m.rows + Plain.all_pixels n.rows else if k = 2Z then Plain.bad_scale b.kx b.ky
    else if k = 3Z then Plain.bad_area b.size else if k = 4Z then Plain.corner_out o else if k = 5Z then b.grow < 0Z || 1_000_000Z < b.grow ||
    Plain.bad_area b.small else if k = 6Z then Plain.bad_grid m || Plain.bad_grid n else if k = 7Z then Plain.uneven_rows m.rows || Plain.uneven_rows n.rows
    else if k = 8Z then Plain.bad_row m.rows || Plain.bad_row n.rows else false | Question_spec.Places (_, l, w, v) -> let v = (match v with None -> [] |
    Some v -> v) in if k = 1Z then 100_000_000Z < Plain.things_in_all l + Plain.things_in_all (Plain.lands w) + Plain.things_in_all (Plain.lands v) ||
    Plain.long_name w || Plain.long_name v else if k = 2Z then Plain.one_corner_out l || Plain.one_corner_out (Plain.lands w) || Plain.one_corner_out
    (Plain.lands v) else if k = 3Z then Plain.no_name w else false | Question_spec.Records c -> if k = 1Z then 1_000_000Z < Plain.amount c.points ||
    100_000_000Z < Plain.things_in_all (Plain.lands_of_waters c.waters) || 1000Z < Plain.amount c.columns || 1000Z < Plain.amount c.census_columns else if k
    = 2Z then c.reach < 0Z || 10_000_000Z < c.reach else if k = 3Z then Plain.bad_point_scale c.points else if k = 4Z then Plain.one_corner_out
    (Plain.lands_of_waters c.waters) else if k = 5Z then Plain.point_out c.points else if k = 6Z then Plain.bad_water c.waters || Plain.bad_point c.points
    else if k = 7Z then Plain.twice c.columns || Plain.twice c.census_columns else if k = 8Z then Plain.water_row_off (Plain.amount c.columns) c.waters ||
    Plain.point_row_off (Plain.amount c.census_columns) c.points else false | Question_spec.Merge (_, _, l, p) -> if k = 1Z then 100_000_000Z <
    Plain.things_in_all l + Plain.things_in_all p else if k = 2Z then Plain.one_corner_out l || Plain.one_corner_out p else false)} = Plain.is_against_def q
    k
let (first_against_means @ total) (q : Question_spec.question) (k : Bigint.t) : {u_ : unit | Plain.first_against q k === (if 8Z < k then 0Z else if
    Plain.is_against q k then k else Plain.first_against q (k + 1Z))} = Plain.first_against_def q k
let (refused_with_means @ total) (q : Question_spec.question) : {u_ : unit | Plain.refused_with q === (let k = Plain.first_against q 1Z in if k = 0Z then 0Z
    else 10Z * Plain.section q + (k - 1Z))} = Plain.refused_with_def q

(* {1 The rule once more: sections 2 to 4} *)

let (behind_means @ total) (a : Bigint.t list) (b : Bigint.t list) : {u_ : unit | Plain_maps.behind a b === (match a with [] -> b | v :: rest -> v ::
    Plain_maps.behind rest b)} = Plain_maps.behind_def a b
let (yes_means @ total) (b : bool) : {u_ : unit | Plain_maps.yes b === (if b then 1Z else 0Z)} = Plain_maps.yes_def b
let (perhaps_means @ total) (v : Bigint.t option) : {u_ : unit | Plain_maps.perhaps v === (match v with None -> [ 0Z ] | Some v -> [ 1Z; v ])} =
    Plain_maps.perhaps_def v
let (counted_means @ total) (l : Bigint.t list) : {u_ : unit | Plain_maps.counted l === (Plain.amount l :: l)} = Plain_maps.counted_def l
let (square_cm_means @ total) (kx : Bigint.t) (ky : Bigint.t) (fill : Shape_spec.fill) (but : Shape_spec.fill option) (o : Shape_spec.outline) : {u_ : unit
    | Plain_maps.square_cm kx ky fill but o === (Cell_spec.in_cm2 kx ky (Cell_spec.area_sum fill but (Cell_spec.cells_of o)))} = Plain_maps.square_cm_def kx
    ky fill but o
let (points_there_means @ total) (fill : Shape_spec.fill) (o : Shape_spec.outline) (l : Shape_spec.corner list) : {u_ : unit | Plain_maps.points_there fill
    o l === (match l with [] -> [] | c :: rest -> Plain_maps.yes (Plain.is_there fill o c.x c.y) :: Plain_maps.points_there fill o rest)} =
    Plain_maps.points_there_def fill o l
let (repair_told_means @ total) (fill : Shape_spec.fill) (kx : Bigint.t) (ky : Bigint.t) (o : Shape_spec.outline) (l : Shape_spec.corner list) : {u_ : unit
    | Plain_maps.repair_told fill kx ky o l === (Plain_maps.behind [ Plain_maps.square_cm kx ky fill None o; Plain_maps.square_cm kx ky Shape_spec.Odd (Some
    fill) o; Plain_maps.square_cm kx ky fill (Some Shape_spec.Odd) o; Plain_maps.yes (Cell_spec.all_alike (Cell_spec.cells_of o)) ] (Plain_maps.points_there
    fill o l))} = Plain_maps.repair_told_def fill kx ky o l
let (is_measured_means @ total) (s : Map_spec.shape) : {u_ : unit | Plain_maps.is_measured s === (match s.drawn with None -> false | Some v -> v <> 0Z)} =
    Plain_maps.is_measured_def s
let (has_column_means @ total) (l : Map_spec.shape list) : {u_ : unit | Plain_maps.has_column l === (match l with [] -> false | s :: rest -> if
    Plain_maps.is_measured s && (match s.stored with None -> false | Some _ -> true) then true else Plain_maps.has_column rest)} = Plain_maps.has_column_def
    l
let (measure_means @ total) (source : Map_spec.source) (all : Map_spec.shape list) (s : Map_spec.shape) : {u_ : unit | Plain_maps.measure source all s ===
    (match source with Map_spec.Drawn -> s.drawn | Map_spec.Each -> (match s.stored with Some v -> Some v | None -> s.drawn) | Map_spec.Column -> if
    Plain_maps.has_column all then s.stored else s.drawn)} = Plain_maps.measure_def source all s
let (why_out_means @ total) (source : Map_spec.source) (limit : Bigint.t) (all : Map_spec.shape list) (s : Map_spec.shape) : {u_ : unit | Plain_maps.why_out
    source limit all s === (if (match s.drawn with None -> true | Some _ -> false) then 1Z else if not (Plain_maps.is_measured s) then 2Z else match
    Plain_maps.measure source all s with None -> 3Z | Some v -> if limit < v then 0Z else 4Z)} = Plain_maps.why_out_def source limit all s
let (area_given_means @ total) (source : Map_spec.source) (all : Map_spec.shape list) (s : Map_spec.shape) : {u_ : unit | Plain_maps.area_given source all s
    === (if Plain_maps.is_measured s then Plain_maps.measure source all s else None)} = Plain_maps.area_given_def source all s
let (numbers_left_means @ total) (source : Map_spec.source) (limit : Bigint.t) (all : Map_spec.shape list) (i : Bigint.t) (l : Map_spec.shape list) : {u_ :
    unit | Plain_maps.numbers_left source limit all i l === (match l with [] -> [] | s :: rest -> let later = Plain_maps.numbers_left source limit all (i +
    1Z) rest in if Plain_maps.why_out source limit all s = 0Z then i :: later else later)} = Plain_maps.numbers_left_def source limit all i l
let (each_told_means @ total) (source : Map_spec.source) (limit : Bigint.t) (all : Map_spec.shape list) (l : Map_spec.shape list) : {u_ : unit |
    Plain_maps.each_told source limit all l === (match l with [] -> [] | s :: rest -> Plain_maps.why_out source limit all s :: Plain_maps.behind
    (Plain_maps.perhaps (Plain_maps.area_given source all s)) (Plain_maps.each_told source limit all rest))} = Plain_maps.each_told_def source limit all l
let (remain_told_means @ total) (source : Map_spec.source) (limit : Bigint.t) (l : Map_spec.shape list) : {u_ : unit | Plain_maps.remain_told source limit l
    === (Plain_maps.behind (Plain_maps.counted (Plain_maps.numbers_left source limit l 1Z l)) (Plain_maps.each_told source limit l l))} =
    Plain_maps.remain_told_def source limit l
let (square_of_means @ total) (m : Map_spec.map) (r : Bigint.t) (c : Bigint.t) : {u_ : unit | Plain_maps.square_of m r c === (let west = m.x0 + c * m.dx in
    let north = m.y0 - r * m.dy in { west; east = west + m.dx; south = north - m.dy; north })} = Plain_maps.square_of_def m r c
let (some_near_means @ total) (b : Map_spec.body) (l : Shape_spec.edge list) (x : Bigint.t) (y : Bigint.t) : {u_ : unit | Plain_maps.some_near b l x y ===
    (match l with [] -> false | e :: rest -> if Shape_spec.is_near b.kx b.ky b.grow 2Z e x y then true else Plain_maps.some_near b rest x y)} =
    Plain_maps.some_near_def b l x y
let (some_enters_means @ total) (l : Shape_spec.edge list) (q : Shape_spec.box) : {u_ : unit | Plain_maps.some_enters l q === (match l with [] -> false | e
    :: rest -> if Shape_spec.enters e q then true else Plain_maps.some_enters rest q)} = Plain_maps.some_enters_def l q
let (is_taken_means @ total) (b : Map_spec.body) (o : Shape_spec.outline) (q : Shape_spec.box) : {u_ : unit | Plain_maps.is_taken b o q === (let x = q.west
    + q.east in let y = q.south + q.north in if Plain.by_odd (Shape_spec.outline_times 2Z o) x y then true else match b.take with Map_spec.Centre -> if
    b.size < b.small && 0Z < b.grow then Plain_maps.some_near b (Shape_spec.all_edges o) x y else false | Map_spec.Touched -> Plain_maps.some_enters
    (Shape_spec.all_edges o) q)} = Plain_maps.is_taken_def b o q
let (taken_in_row_means @ total) (b : Map_spec.body) (o : Shape_spec.outline) (m : Map_spec.map) (r : Bigint.t) (c : Bigint.t) (l : Bigint.t option list)
    (more : Bigint.t option list) : {u_ : unit | Plain_maps.taken_in_row b o m r c l more === (match l with [] -> more | v :: rest -> let later =
    Plain_maps.taken_in_row b o m r (c + 1Z) rest more in if Plain_maps.is_taken b o (Plain_maps.square_of m r c) then v :: later else later)} =
    Plain_maps.taken_in_row_def b o m r c l more
let (taken_values_means @ total) (b : Map_spec.body) (o : Shape_spec.outline) (m : Map_spec.map) (r : Bigint.t) (l : Bigint.t option list list) : {u_ : unit
    | Plain_maps.taken_values b o m r l === (match l with [] -> [] | row :: rest -> Plain_maps.taken_in_row b o m r 0Z row (Plain_maps.taken_values b o m (r
    + 1Z) rest))} = Plain_maps.taken_values_def b o m r l
let (known_ones_means @ total) (l : Bigint.t option list) : {u_ : unit | Plain_maps.known_ones l === (match l with [] -> [] | v :: rest -> (match v with
    None -> Plain_maps.known_ones rest | Some v -> v :: Plain_maps.known_ones rest))} = Plain_maps.known_ones_def l
let (no_more_than_means @ total) (v : Bigint.t) (l : Bigint.t list) : {u_ : unit | Plain_maps.no_more_than v l === (match l with [] -> true | w :: rest ->
    if v < w then false else Plain_maps.no_more_than v rest)} = Plain_maps.no_more_than_def v l
let (greatest_means @ total) (l : Bigint.t list) : {u_ : unit | Plain_maps.greatest l === (match l with [] -> None | v :: rest -> if Plain_maps.no_more_than
    v rest then Some v else Plain_maps.greatest rest)} = Plain_maps.greatest_def l
let (map_told_means @ total) (b : Map_spec.body) (o : Shape_spec.outline) (m : Map_spec.map) : {u_ : unit | Plain_maps.map_told b o m === (let l =
    Plain_maps.taken_values b o m 0Z m.rows in let known = Plain_maps.known_ones l in Plain_maps.behind (Plain_maps.perhaps (Plain_maps.greatest known))
    [ Plain.amount l; Plain.amount known ])} = Plain_maps.map_told_def b o m
let (pixels_told_means @ total) (b : Map_spec.body) (m : Map_spec.map) (n : Map_spec.map) (o : Shape_spec.outline) : {u_ : unit | Plain_maps.pixels_told b m
    n o === (Plain_maps.behind (Plain_maps.map_told b o m) (Plain_maps.map_told b o n))} = Plain_maps.pixels_told_def b m n o

(* {1 The rule once more: sections 5 to 7} *)

let (shares_with_means @ total) (e : Shape_spec.edge) (l : Shape_spec.edge list) : {u_ : unit | Plain_lists.shares_with e l === (match l with [] -> false |
    f :: rest -> if Shape_spec.share_point e f then true else Plain_lists.shares_with e rest)} = Plain_lists.shares_with_def e l
let (some_shared_means @ total) (k : Shape_spec.edge list) (l : Shape_spec.edge list) : {u_ : unit | Plain_lists.some_shared k l === (match k with [] ->
    false | e :: rest -> if Plain_lists.shares_with e l then true else Plain_lists.some_shared rest l)} = Plain_lists.some_shared_def k l
let (on_some_edge_means @ total) (l : Shape_spec.edge list) (x : Bigint.t) (y : Bigint.t) : {u_ : unit | Plain_lists.on_some_edge l x y === (match l with []
    -> false | e :: rest -> if Shape_spec.on_edge e x y then true else Plain_lists.on_some_edge rest x y)} = Plain_lists.on_some_edge_def l x y
let (is_of_means @ total) (o : Shape_spec.outline) (x : Bigint.t) (y : Bigint.t) : {u_ : unit | Plain_lists.is_of o x y === (Plain.by_odd o x y ||
    Plain_lists.on_some_edge (Shape_spec.all_edges o) x y)} = Plain_lists.is_of_def o x y
let (some_corner_of_means @ total) (l : Shape_spec.edge list) (o : Shape_spec.outline) : {u_ : unit | Plain_lists.some_corner_of l o === (match l with [] ->
    false | e :: rest -> if Plain_lists.is_of o e.a.x e.a.y then true else Plain_lists.some_corner_of rest o)} = Plain_lists.some_corner_of_def l o
let (do_meet_means @ total) (how : Meet_spec.meet) (o : Shape_spec.outline) (p : Shape_spec.outline) : {u_ : unit | Plain_lists.do_meet how o p === (match
    how with Meet_spec.Area -> Cell_spec.share_area o p | Meet_spec.Touch -> Plain_lists.some_shared (Shape_spec.all_edges o) (Shape_spec.all_edges p) ||
    Plain_lists.some_corner_of (Shape_spec.all_edges p) o || Plain_lists.some_corner_of (Shape_spec.all_edges o) p)} = Plain_lists.do_meet_def how o p
let (names_met_means @ total) (how : Meet_spec.meet) (o : Shape_spec.outline) (l : Meet_spec.place list) : {u_ : unit | Plain_lists.names_met how o l ===
    (match l with [] -> [] | p :: rest -> let later = Plain_lists.names_met how o rest in if Plain_lists.do_meet how o p.land_ then p.name :: later else
    later)} = Plain_lists.names_met_def how o l
let (text_or_empty_means @ total) (n : Bigint.t list option) : {u_ : unit | Plain_lists.text_or_empty n === (match n with None -> [] | Some n -> n)} =
    Plain_lists.text_or_empty_def n
let (with_lines_means @ total) (l : Bigint.t list option list) (more : Bigint.t list) : {u_ : unit | Plain_lists.with_lines l more === (match l with [] ->
    more | n :: rest -> Plain_maps.behind (Plain_lists.text_or_empty n) (95Z :: Plain_lists.with_lines rest more))} = Plain_lists.with_lines_def l more
let (identified_means @ total) (l : Bigint.t list option list) (i : Bigint.t) : {u_ : unit | Plain_lists.identified l i === (let number = Text_order.decimal
    i [] in if Plain.amount l = 0Z then 95Z :: number else Plain_lists.with_lines l number)} = Plain_lists.identified_def l i
let (without_name__means @ total) (l : Bigint.t list option list) : {u_ : unit | Plain_lists.without_name_ l === (match l with [] -> 0Z | n :: rest ->
    Plain_lists.without_name_ rest + (match n with None -> 1Z | Some _ -> 0Z))} = Plain_lists.without_name__def l
let (after_first_means @ total) (l : Bigint.t list list) : {u_ : unit | Plain_lists.after_first l === (match l with [] -> [] | n :: rest -> 44Z :: 32Z ::
    Plain_maps.behind n (Plain_lists.after_first rest))} = Plain_lists.after_first_def l
let (in_a_row_means @ total) (l : Bigint.t list list) : {u_ : unit | Plain_lists.in_a_row l === (match l with [] -> [] | n :: rest -> Plain_maps.behind n
    (Plain_lists.after_first rest))} = Plain_lists.in_a_row_def l
let (shorts_means @ total) (u : unit) : {u_ : unit | Plain_lists.shorts u === ([ { Plain_lists.sign = 34Z; letter = 34Z }; { Plain_lists.sign = 92Z; letter
    = 92Z }; { Plain_lists.sign = 8Z; letter = 98Z }; { Plain_lists.sign = 9Z; letter = 116Z }; { Plain_lists.sign = 10Z; letter = 110Z }; {
    Plain_lists.sign = 12Z; letter = 102Z }; { Plain_lists.sign = 13Z; letter = 114Z } ])} = Plain_lists.shorts_def u
let (letter_for_means @ total) (l : Plain_lists.short list) (c : Bigint.t) : {u_ : unit | Plain_lists.letter_for l c === (match l with [] -> None | s ::
    rest -> if s.sign = c then Some s.letter else Plain_lists.letter_for rest c)} = Plain_lists.letter_for_def l c
let (one_quoted_means @ total) (c : Bigint.t) : {u_ : unit | Plain_lists.one_quoted c === (match Plain_lists.letter_for (Plain_lists.shorts ()) c with Some
    d -> [ 92Z; d ] | None -> if 32Z <= c then [ c ] else [ 92Z; 117Z; 48Z; 48Z; Text_order.hex (c / 16Z); Text_order.hex (c mod 16Z) ])} =
    Plain_lists.one_quoted_def c
let (chars_quoted_means @ total) (n : Bigint.t list) : {u_ : unit | Plain_lists.chars_quoted n === (match n with [] -> [ 34Z ] | c :: rest ->
    Plain_maps.behind (Plain_lists.one_quoted c) (Plain_lists.chars_quoted rest))} = Plain_lists.chars_quoted_def n
let (more_quoted_means @ total) (l : Bigint.t list list) : {u_ : unit | Plain_lists.more_quoted l === (match l with [] -> [ 93Z ] | n :: rest -> 44Z :: 34Z
    :: Plain_maps.behind (Plain_lists.chars_quoted n) (Plain_lists.more_quoted rest))} = Plain_lists.more_quoted_def l
let (in_brackets_means @ total) (l : Bigint.t list list) : {u_ : unit | Plain_lists.in_brackets l === (91Z :: (match l with [] -> [ 93Z ] | n :: rest -> 34Z
    :: Plain_maps.behind (Plain_lists.chars_quoted n) (Plain_lists.more_quoted rest)))} = Plain_lists.in_brackets_def l
let (villages_told_means @ total) (l : Bigint.t list option list) : {u_ : unit | Plain_lists.villages_told l === (let names = Text_order.in_order l in
    Plain_maps.behind [ 1Z; Plain.amount l; Plain_lists.without_name_ l; Plain.amount names ] (Plain_maps.behind (if Plain.amount names = 0Z then [ -1Z ]
    else Plain_maps.counted (Plain_lists.in_a_row names)) (Plain_maps.counted (Plain_lists.in_brackets names))))} = Plain_lists.villages_told_def l
let (body_told_means @ total) (how : Meet_spec.meet) (w : Meet_spec.place list) (v : Meet_spec.place list option) (o : Shape_spec.outline) (i : Bigint.t) :
    {u_ : unit | Plain_lists.body_told how w v o i === (let l = Plain_lists.names_met how o w in Plain_maps.behind (Plain_maps.counted
    (Plain_lists.identified l i)) (Plain.amount l :: (match v with None -> [ 0Z ] | Some v -> Plain_lists.villages_told (Plain_lists.names_met how o v))))}
    = Plain_lists.body_told_def how w v o i
let (places_told_means @ total) (how : Meet_spec.meet) (w : Meet_spec.place list) (v : Meet_spec.place list option) (l : Shape_spec.outline list) (i :
    Bigint.t) : {u_ : unit | Plain_lists.places_told how w v l i === (match l with [] -> [] | o :: rest -> Plain_maps.behind (Plain_lists.body_told how w v
    o i) (Plain_lists.places_told how w v rest (i + 1Z)))} = Plain_lists.places_told_def how w v l i
let (one_close_means @ total) (reach : Bigint.t) (p : Census_spec.point) (l : Shape_spec.edge list) : {u_ : unit | Plain_lists.one_close reach p l ===
    (match l with [] -> false | e :: rest -> if Shape_spec.is_near p.pkx p.pky reach 1Z e p.px p.py then true else Plain_lists.one_close reach p rest)} =
    Plain_lists.one_close_def reach p l
let (is_close_means @ total) (reach : Bigint.t) (p : Census_spec.point) (o : Shape_spec.outline) : {u_ : unit | Plain_lists.is_close reach p o ===
    (Plain_lists.is_of o p.px p.py || Plain_lists.one_close reach p (Shape_spec.all_edges o))} = Plain_lists.is_close_def reach p o
let (comes_before_means @ total) (k : Census_spec.key option) (j : Census_spec.key) : {u_ : unit | Plain_lists.comes_before k j === (match k with None ->
    false | Some k -> k.rank < j.rank || (k.rank = j.rank && k.far < j.far))} = Plain_lists.comes_before_def k j
let (none_before_means @ total) (j : Census_spec.key) (l : Census_spec.key option list) : {u_ : unit | Plain_lists.none_before j l === (match l with [] ->
    true | k :: rest -> if Plain_lists.comes_before k j then false else Plain_lists.none_before j rest)} = Plain_lists.none_before_def j l
let (first_best_means @ total) (all : Census_spec.key option list) (i : Bigint.t) (l : Census_spec.key option list) : {u_ : unit | Plain_lists.first_best
    all i l === (match l with [] -> 0Z | k :: rest -> (match k with Some j -> if Plain_lists.none_before j all then i else Plain_lists.first_best all (i +
    1Z) rest | None -> Plain_lists.first_best all (i + 1Z) rest))} = Plain_lists.first_best_def all i l
let (between_sizes_means @ total) (a : Bigint.t) (b : Bigint.t) : {u_ : unit | Plain_lists.between_sizes a b === (Shape_spec.most (a - b) (b - a))} =
    Plain_lists.between_sizes_def a b
let (keys_of_waters_means @ total) (c : Census_spec.census) (p : Census_spec.point) (l : Census_spec.water list) : {u_ : unit | Plain_lists.keys_of_waters c
    p l === (match l with [] -> [] | w :: rest -> (if Plain_lists.is_close c.reach p w.land_ then Some { Census_spec.rank = 0Z; far =
    Plain_lists.between_sizes w.size_ (match p.psize with None -> 0Z | Some s -> s) } else None) :: Plain_lists.keys_of_waters c p rest)} =
    Plain_lists.keys_of_waters_def c p l
let (keys_there_means @ total) (l : Census_spec.key option list) : {u_ : unit | Plain_lists.keys_there l === (match l with [] -> 0Z | k :: rest ->
    Plain_lists.keys_there rest + (match k with None -> 0Z | Some _ -> 1Z))} = Plain_lists.keys_there_def l
let (chosen_by_means @ total) (c : Census_spec.census) (p : Census_spec.point) : {u_ : unit | Plain_lists.chosen_by c p === (let l =
    Plain_lists.keys_of_waters c p c.waters in if (match p.psize with None -> true | Some _ -> false) && (match c.noarea with Census_spec.Only -> true |
    Census_spec.Zero -> false) && Plain_lists.keys_there l <> 1Z then 0Z else Plain_lists.first_best l 1Z l)} = Plain_lists.chosen_by_def c p
let (all_chosen_means @ total) (c : Census_spec.census) (l : Census_spec.point list) : {u_ : unit | Plain_lists.all_chosen c l === (match l with [] -> [] |
    p :: rest -> Plain_lists.chosen_by c p :: Plain_lists.all_chosen c rest)} = Plain_lists.all_chosen_def c l
let (key_of_point_means @ total) (c : Census_spec.census) (w : Census_spec.water) (p : Census_spec.point) : {u_ : unit | Plain_lists.key_of_point c w p ===
    (match c.keep with Census_spec.First -> { Census_spec.rank = 0Z; far = 0Z } | Census_spec.Closest -> (match p.psize, c.noarea with None,
    Census_spec.Only -> { Census_spec.rank = 1Z; far = 0Z } | None, Census_spec.Zero -> { Census_spec.rank = 0Z; far = Plain_lists.between_sizes w.size_ 0Z
    } | Some s, _ -> { Census_spec.rank = 0Z; far = Plain_lists.between_sizes w.size_ s }))} = Plain_lists.key_of_point_def c w p
let (keys_of_points_means @ total) (c : Census_spec.census) (w : Census_spec.water) (b : Bigint.t) (l : Census_spec.point list) (chosen : Bigint.t list) :
    {u_ : unit | Plain_lists.keys_of_points c w b l chosen === (match l, chosen with p :: rest, k :: later -> (if k = b then Some (Plain_lists.key_of_point
    c w p) else None) :: Plain_lists.keys_of_points c w b rest later | _ -> [])} = Plain_lists.keys_of_points_def c w b l chosen
let (all_kept_means @ total) (c : Census_spec.census) (b : Bigint.t) (l : Census_spec.water list) (chosen : Bigint.t list) : {u_ : unit |
    Plain_lists.all_kept c b l chosen === (match l with [] -> [] | w :: rest -> let k = Plain_lists.keys_of_points c w b c.points chosen in
    Plain_lists.first_best k 1Z k :: Plain_lists.all_kept c (b + 1Z) rest chosen)} = Plain_lists.all_kept_def c b l chosen
let (is_uid_means @ total) (n : Bigint.t list) : {u_ : unit | Plain_lists.is_uid n === (Plain.equal_texts n [ 117Z; 105Z; 100Z ])} = Plain_lists.is_uid_def
    n
let (added_columns_means @ total) (own : Bigint.t list list) (l : Bigint.t list list) : {u_ : unit | Plain_lists.added_columns own l === (match l with [] ->
    [] | n :: rest -> let later = Plain_lists.added_columns own rest in if Plain_lists.is_uid n || Plain.named n own then later else n :: later)} =
    Plain_lists.added_columns_def own l
let (one_after_means @ total) (a : Bigint.t list list) (b : Bigint.t list list) : {u_ : unit | Plain_lists.one_after a b === (match a with [] -> b | n ::
    rest -> n :: Plain_lists.one_after rest b)} = Plain_lists.one_after_def a b
let (value_under_means @ total) (n : Bigint.t list) (names : Bigint.t list list) (values : Bigint.t list option list) : {u_ : unit | Plain_lists.value_under
    n names values === (match names, values with m :: names, v :: values -> if Plain.equal_texts n m then v else Plain_lists.value_under n names values | _
    -> None)} = Plain_lists.value_under_def n names values
let (point_with_means @ total) (l : Census_spec.point list) (i : Bigint.t) : {u_ : unit | Plain_lists.point_with l i === (match l with [] -> None | p ::
    rest -> if i = 1Z then Some p else Plain_lists.point_with rest (i - 1Z))} = Plain_lists.point_with_def l i
let (census_value_means @ total) (c : Census_spec.census) (p : Census_spec.point option) (n : Bigint.t list) : {u_ : unit | Plain_lists.census_value c p n
    === (if Plain_lists.is_uid n then None else (match p with None -> None | Some p -> Plain_lists.value_under n c.census_columns p.fields))} =
    Plain_lists.census_value_def c p n
let (text_told_means @ total) (n : Bigint.t list option) : {u_ : unit | Plain_lists.text_told n === (match n with None -> [ -1Z ] | Some n ->
    Plain_maps.counted n)} = Plain_lists.text_told_def n
let (row_told_means @ total) (c : Census_spec.census) (w : Census_spec.water) (p : Census_spec.point option) (l : Bigint.t list list) (more : Bigint.t list)
    : {u_ : unit | Plain_lists.row_told c w p l more === (match l with [] -> more | n :: rest -> Plain_maps.behind (Plain_lists.text_told (match
    Plain_lists.census_value c p n with Some v -> Some v | None -> Plain_lists.value_under n c.columns w.own)) (Plain_lists.row_told c w p rest more))} =
    Plain_lists.row_told_def c w p l more
let (rows_told_means @ total) (c : Census_spec.census) (columns : Bigint.t list list) (l : Census_spec.water list) (keeps : Bigint.t list) : {u_ : unit |
    Plain_lists.rows_told c columns l keeps === (match l, keeps with w :: rest, k :: later -> Plain_lists.row_told c w (Plain_lists.point_with c.points k)
    columns (Plain_lists.rows_told c columns rest later) | _ -> [])} = Plain_lists.rows_told_def c columns l keeps
let (texts_told_means @ total) (l : Bigint.t list list) (more : Bigint.t list) : {u_ : unit | Plain_lists.texts_told l more === (match l with [] -> more | n
    :: rest -> Plain_maps.behind (Plain_maps.counted n) (Plain_lists.texts_told rest more))} = Plain_lists.texts_told_def l more
let (records_told_means @ total) (c : Census_spec.census) : {u_ : unit | Plain_lists.records_told c === (let chosen = Plain_lists.all_chosen c c.points in
    let keeps = Plain_lists.all_kept c 1Z c.waters chosen in let columns = Plain_lists.one_after c.columns (Plain_lists.added_columns c.columns
    c.census_columns) in Plain_maps.behind (Plain_maps.counted chosen) (Plain_maps.behind (Plain_maps.counted keeps) (Plain.amount columns ::
    Plain_lists.texts_told columns (Plain_lists.rows_told c columns c.waters keeps))))} = Plain_lists.records_told_def c
let (tied_to_means @ total) (l : Meet_spec.pair list) (i : Bigint.t) (j : Bigint.t) : {u_ : unit | Plain_lists.tied_to l i j === (match l with [] -> false |
    p :: rest -> if p.body = i && p.pond = 0Z - j then true else Plain_lists.tied_to rest i j)} = Plain_lists.tied_to_def l i j
let (in_group_means @ total) (g : Bigint.t list) (v : Bigint.t) : {u_ : unit | Plain_lists.in_group g v === (match g with [] -> false | w :: rest -> if v =
    w then true else Plain_lists.in_group rest v)} = Plain_lists.in_group_def g v
let (none_lower_means @ total) (g : Bigint.t list) (k : Bigint.t) (i : Bigint.t) : {u_ : unit | Plain_lists.none_lower g k i === (if i <= k then true else
    if Plain_lists.in_group g k then false else Plain_lists.none_lower g (k + 1Z) i)} = Plain_lists.none_lower_def g k i
let (bodies_in_means @ total) (g : Bigint.t list) (i : Bigint.t) (n : Bigint.t) : {u_ : unit | Plain_lists.bodies_in g i n === (if n < i then [] else let
    later = Plain_lists.bodies_in g (i + 1Z) n in if Plain_lists.in_group g i then i :: later else later)} = Plain_lists.bodies_in_def g i n
let (ponds_in_means @ total) (g : Bigint.t list) (j : Bigint.t) (n : Bigint.t) : {u_ : unit | Plain_lists.ponds_in g j n === (if n < j then [] else let
    later = Plain_lists.ponds_in g (j + 1Z) n in if Plain_lists.in_group g (0Z - j) then j :: later else later)} = Plain_lists.ponds_in_def g j n
let (ponds_tied_means @ total) (l : Meet_spec.pair list) (i : Bigint.t) (j : Bigint.t) (n : Bigint.t) : {u_ : unit | Plain_lists.ponds_tied l i j n === (if
    n < j then [] else let later = Plain_lists.ponds_tied l i (j + 1Z) n in if Plain_lists.tied_to l i j then j :: later else later)} =
    Plain_lists.ponds_tied_def l i j n
let (tied_at_all_means @ total) (l : Meet_spec.pair list) (j : Bigint.t) : {u_ : unit | Plain_lists.tied_at_all l j === (match l with [] -> false | p ::
    rest -> if p.pond = 0Z - j then true else Plain_lists.tied_at_all rest j)} = Plain_lists.tied_at_all_def l j
let (free_ponds_means @ total) (l : Meet_spec.pair list) (j : Bigint.t) (n : Bigint.t) : {u_ : unit | Plain_lists.free_ponds l j n === (if n < j then []
    else let later = Plain_lists.free_ponds l (j + 1Z) n in if Plain_lists.tied_at_all l j then later else { Meet_spec.bodies = []; ponds = [ j ] } ::
    later)} = Plain_lists.free_ponds_def l j n
let (group_lines_means @ total) (l : Meet_spec.pair list) (i : Bigint.t) (nb : Bigint.t) (np : Bigint.t) : {u_ : unit | Plain_lists.group_lines l i nb np
    === (if nb < i then Plain_lists.free_ponds l 1Z np else let g = Meet_spec.tied [ i ] l in let later = Plain_lists.group_lines l (i + 1Z) nb np in if
    Plain_lists.none_lower g 1Z i then { Meet_spec.bodies = Plain_lists.bodies_in g 1Z nb; ponds = Plain_lists.ponds_in g 1Z np } :: later else later)} =
    Plain_lists.group_lines_def l i nb np
let (body_lines_means @ total) (l : Meet_spec.pair list) (i : Bigint.t) (nb : Bigint.t) (np : Bigint.t) : {u_ : unit | Plain_lists.body_lines l i nb np ===
    (if nb < i then Plain_lists.free_ponds l 1Z np else { Meet_spec.bodies = [ i ]; ponds = Plain_lists.ponds_tied l i 1Z np } :: Plain_lists.body_lines l
    (i + 1Z) nb np)} = Plain_lists.body_lines_def l i nb np
let (outline_with_means @ total) (l : Shape_spec.outline list) (i : Bigint.t) : {u_ : unit | Plain_lists.outline_with l i === (match l with [] -> [] | o ::
    rest -> if i = 1Z then o else Plain_lists.outline_with rest (i - 1Z))} = Plain_lists.outline_with_def l i
let (parts_then_means @ total) (o : Shape_spec.outline) (more : Shape_spec.outline) : {u_ : unit | Plain_lists.parts_then o more === (match o with [] ->
    more | p :: rest -> p :: Plain_lists.parts_then rest more)} = Plain_lists.parts_then_def o more
let (outlines_with_means @ total) (l : Shape_spec.outline list) (numbers : Bigint.t list) (more : Shape_spec.outline) : {u_ : unit |
    Plain_lists.outlines_with l numbers more === (match numbers with [] -> more | i :: rest -> Plain_lists.parts_then (Plain_lists.outline_with l i)
    (Plain_lists.outlines_with l rest more))} = Plain_lists.outlines_with_def l numbers more
let (corners_told_means @ total) (r : Shape_spec.ring) (more : Bigint.t list) : {u_ : unit | Plain_lists.corners_told r more === (match r with [] -> more |
    c :: rest -> c.x :: c.y :: Plain_lists.corners_told rest more)} = Plain_lists.corners_told_def r more
let (rings_told_means @ total) (p : Shape_spec.part) (more : Bigint.t list) : {u_ : unit | Plain_lists.rings_told p more === (match p with [] -> more | r ::
    rest -> Plain.amount r :: Plain_lists.corners_told r (Plain_lists.rings_told rest more))} = Plain_lists.rings_told_def p more
let (parts_told_means @ total) (o : Shape_spec.outline) (more : Bigint.t list) : {u_ : unit | Plain_lists.parts_told o more === (match o with [] -> more | p
    :: rest -> Plain.amount p :: Plain_lists.rings_told p (Plain_lists.parts_told rest more))} = Plain_lists.parts_told_def o more
let (each_line_means @ total) (b : Shape_spec.outline list) (p : Shape_spec.outline list) (l : Meet_spec.line list) (more : Bigint.t list) : {u_ : unit |
    Plain_lists.each_line b p l more === (match l with [] -> more | k :: rest -> let o = Plain_lists.outlines_with b k.bodies (Plain_lists.outlines_with p
    k.ponds []) in Plain_maps.behind (Plain_maps.counted k.bodies) (Plain_maps.behind (Plain_maps.counted k.ponds) (Plain.amount o :: Plain_lists.parts_told
    o (Plain_lists.each_line b p rest more))))} = Plain_lists.each_line_def b p l more
let (times_there_means @ total) (l : Meet_spec.line list) (j : Bigint.t) : {u_ : unit | Plain_lists.times_there l j === (match l with [] -> 0Z | k :: rest
    -> Plain_lists.times_there rest j + (if Plain_lists.in_group k.ponds j then 1Z else 0Z))} = Plain_lists.times_there_def l j
let (in_two_lines_means @ total) (l : Meet_spec.line list) (j : Bigint.t) (n : Bigint.t) : {u_ : unit | Plain_lists.in_two_lines l j n === (if n < j then []
    else let later = Plain_lists.in_two_lines l (j + 1Z) n in if Plain_lists.times_there l j < 2Z then later else j :: later)} =
    Plain_lists.in_two_lines_def l j n
let (merge_told_means @ total) (how : Meet_spec.meet) (join : Meet_spec.join) (b : Shape_spec.outline list) (p : Shape_spec.outline list) : {u_ : unit |
    Plain_lists.merge_told how join b p === (let l = Meet_spec.pairs how b 1Z p in let k = (match join with Meet_spec.Groups -> Plain_lists.group_lines l 1Z
    (Plain.amount b) (Plain.amount p) | Meet_spec.Each_body -> Plain_lists.body_lines l 1Z (Plain.amount b) (Plain.amount p)) in Plain.amount k ::
    Plain_lists.each_line b p k (Plain_maps.counted (Plain_lists.in_two_lines k 1Z (Plain.amount p))))} = Plain_lists.merge_told_def how join b p
let (told_means @ total) (q : Question_spec.question) : {u_ : unit | Plain_lists.told q === (match q with | Question_spec.Repair (fill, kx, ky, o, l) ->
    Plain_maps.repair_told fill kx ky o l | Question_spec.Remain (source, limit, l) -> Plain_maps.remain_told source limit l | Question_spec.Pixels (b, m,
    n, o) -> Plain_maps.pixels_told b m n o | Question_spec.Places (how, l, w, v) -> Plain_lists.places_told how w v l 0Z | Question_spec.Records c ->
    Plain_lists.records_told c | Question_spec.Merge (how, join, b, p) -> Plain_lists.merge_told how join b p)} = Plain_lists.told_def q
let (said_means @ total) (q : Question_spec.question) : {u_ : unit | Plain_lists.said q === (let k = Plain.refused_with q in if k = 0Z then 0Z ::
    Plain_lists.told q else [ k ])} = Plain_lists.said_def q

(* {1 What is given out} *)

let (said_for_means @ total) (v : Bigint.t list) : {u_ : unit | Asked_laws.said_for v === (match Asked_laws.question_in v with None -> [ 2Z ] | Some q ->
    Plain_lists.said q)} = Asked_laws.said_for_def v

(* {1 A line and all lines} *)

let (line_right_means @ total) (t : Text_spec.text) (out : Text_spec.text) : {u_ : unit | Whole_laws.line_right t out === (let v = Text_laws.values
    (Text_spec.cut t) in let a = Text_laws.values (Text_spec.cut (Text_laws.bare out)) in Text_laws.one_line out && Text_laws.is_cut t (Text_spec.cut t) &&
    Text_laws.is_cut (Text_laws.bare out) (Text_spec.cut (Text_laws.bare out)) && Text_laws.neat 0 out && not (Text_laws.some_bad (Text_spec.cut
    (Text_laws.bare out))) && (if Text_laws.some_bad (Text_spec.cut t) then a === [ 1Z ] else a === Asked_laws.said_for v))} = Whole_laws.line_right_def t
    out
let (all_right_means @ total) (l : Text_spec.text list) (out : Text_spec.text list) : {u_ : unit | Whole_laws.all_right l out === (match l, out with [], []
    -> true | t :: l, o :: out -> Whole_laws.line_right t o && Whole_laws.all_right l out | _ -> false)} = Whole_laws.all_right_def l out

(* {1 Words of the laws} *)

let (on_way_means @ total) (k : Bigint.t) (n : Bigint.t) : {u_ : unit | Point_laws.on_way k n === (0Z <= k && k <= n && 0Z < n)} = ()
let (x_at_means @ total) (e : Shape_spec.edge) (k : Bigint.t) (n : Bigint.t) : {u_ : unit | Point_laws.x_at e k n === (n * e.a.x + k * (e.b.x - e.a.x))} =
    ()
let (y_at_means @ total) (e : Shape_spec.edge) (k : Bigint.t) (n : Bigint.t) : {u_ : unit | Point_laws.y_at e k n === (n * e.a.y + k * (e.b.y - e.a.y))} =
    ()
let (strictly_in_means @ total) (q : Shape_spec.box) (n : Bigint.t) (x : Bigint.t) (y : Bigint.t) : {u_ : unit | Point_laws.strictly_in q n x y === (n *
    q.west < x && x < n * q.east && n * q.south < y && y < n * q.north)} = Point_laws.strictly_in_def q n x y
let (is_meeting_means @ total) (g : Shape_spec.edge) (e : Shape_spec.edge) (m : Parity_laws.meeting) : {u_ : unit | Parity_laws.is_meeting g e m ===
    (Point_laws.on_way m.on_g m.over && Point_laws.on_way m.on_e m.over && Point_laws.x_at g m.on_g m.over = Point_laws.x_at e m.on_e m.over &&
    Point_laws.y_at g m.on_g m.over = Point_laws.y_at e m.on_e m.over)} = Parity_laws.is_meeting_def g e m
let (unlike_means @ total) (p : bool) (q : bool) : {u_ : unit | Parity_laws.unlike p q === (if p then not q else q)} = ()
let (times_means @ total) (n : Bigint.t) (e : Shape_spec.edge) : {u_ : unit | Parity_laws.times n e === ({ Shape_spec.a = { Shape_spec.x = n * e.a.x; y = n
    * e.a.y }; b = { Shape_spec.x = n * e.b.x; y = n * e.b.y } })} = Parity_laws.times_def n e
let (odd_at_means @ total) (n : Bigint.t) (l : Shape_spec.edge list) (x : Bigint.t) (y : Bigint.t) : {u_ : unit | Parity_laws.odd_at n l x y === (match l
    with [] -> false | e :: rest -> Parity_laws.unlike (Shape_spec.crosses (Parity_laws.times n e) x y) (Parity_laws.odd_at n rest x y))} =
    Parity_laws.odd_at_def n l x y
let (part_at_means @ total) (n : Bigint.t) (p : Shape_spec.part) (x : Bigint.t) (y : Bigint.t) : {u_ : unit | Parity_laws.part_at n p x y === (match p with
    [] -> false | r :: rest -> Parity_laws.unlike (Parity_laws.odd_at n (Shape_spec.ring_edges r) x y) (Parity_laws.part_at n rest x y))} =
    Parity_laws.part_at_def n p x y
let (outline_at_means @ total) (n : Bigint.t) (o : Shape_spec.outline) (x : Bigint.t) (y : Bigint.t) : {u_ : unit | Parity_laws.outline_at n o x y ===
    (match o with [] -> false | p :: rest -> Parity_laws.part_at n p x y || Parity_laws.outline_at n rest x y)} = Parity_laws.outline_at_def n o x y
let (same_edge_means @ total) (f : Shape_spec.edge) (e : Shape_spec.edge) : {u_ : unit | Parity_laws.same_edge f e === (f.a.x = e.a.x && f.a.y = e.a.y &&
    f.b.x = e.b.x && f.b.y = e.b.y)} = ()
let (has_edge_means @ total) (l : Shape_spec.edge list) (e : Shape_spec.edge) : {u_ : unit | Parity_laws.has_edge l e === (match l with [] -> false | f ::
    rest -> Parity_laws.same_edge f e || Parity_laws.has_edge rest e)} = Parity_laws.has_edge_def l e
let (part_has_means @ total) (p : Shape_spec.part) (e : Shape_spec.edge) : {u_ : unit | Parity_laws.part_has p e === (match p with [] -> false | r :: rest
    -> Parity_laws.has_edge (Shape_spec.ring_edges r) e || Parity_laws.part_has rest e)} = Parity_laws.part_has_def p e
let (outline_has_means @ total) (o : Shape_spec.outline) (e : Shape_spec.edge) : {u_ : unit | Parity_laws.outline_has o e === (match o with [] -> false | p
    :: rest -> Parity_laws.part_has p e || Parity_laws.outline_has rest e)} = Parity_laws.outline_has_def o e
let (west_of_side_means @ total) (e : Cell_spec.side) (w : Sort_laws.height_spot) : {u_ : unit | Sort_laws.west_of_side e w === (w.x_ * e.rise < e.cut *
    w.n_ + w.y_ * e.lean)} = Sort_laws.west_of_side_def e w
let (east_of_side_means @ total) (e : Cell_spec.side) (w : Sort_laws.height_spot) : {u_ : unit | Sort_laws.east_of_side e w === (e.cut * w.n_ + w.y_ *
    e.lean < w.x_ * e.rise)} = Sort_laws.east_of_side_def e w
let (on_line_of_means @ total) (e : Cell_spec.side) (w : Sort_laws.height_spot) : {u_ : unit | Sort_laws.on_line_of e w === (not (Sort_laws.west_of_side e
    w) && not (Sort_laws.east_of_side e w))} = Sort_laws.on_line_of_def e w
let (right_side_means @ total) (e : Cell_spec.side) : {u_ : unit | Sort_laws.right_side e === (0Z < e.rise && e.high = e.low + e.rise)} =
    Sort_laws.right_side_def e
let (reaches_means @ total) (e : Cell_spec.side) (a : Cell_spec.item) (b : Cell_spec.item) : {u_ : unit | Sort_laws.reaches e a b === (e.low * a.below <=
    a.above && b.above <= e.high * b.below)} = Sort_laws.reaches_def e a b
let (turn_between_means @ total) (e : Cell_spec.side) (f : Cell_spec.side) : {u_ : unit | Sort_laws.turn_between e f === (e.lean * f.rise - f.lean *
    e.rise)} = Sort_laws.turn_between_def e f
let (strictly_between_means @ total) (v : Bigint.t) (turn : Bigint.t) (a : Cell_spec.item) (b : Cell_spec.item) : {u_ : unit | Sort_laws.strictly_between v
    turn a b === (if 0Z < turn then a.above * turn < v * a.below && v * b.below < b.above * turn else if turn < 0Z then a.above * (0Z - turn) < (0Z - v) *
    a.below && (0Z - v) * b.below < b.above * (0Z - turn) else false)} = Sort_laws.strictly_between_def v turn a b
let (cross_between_means @ total) (e : Cell_spec.side) (f : Cell_spec.side) (a : Cell_spec.item) (b : Cell_spec.item) : {u_ : unit | Sort_laws.cross_between
    e f a b === (Sort_laws.strictly_between (f.cut * e.rise - e.cut * f.rise) (Sort_laws.turn_between e f) a b)} = Sort_laws.cross_between_def e f a b
let (calm_with_means @ total) (e : Cell_spec.side) (l : Cell_spec.item list) (a : Cell_spec.item) (b : Cell_spec.item) : {u_ : unit | Sort_laws.calm_with e
    l a b === (match l with [] -> true | f :: rest -> not (Sort_laws.cross_between e f.of_ a b) && Sort_laws.calm_with e rest a b)} =
    Sort_laws.calm_with_def e l a b
let (passes_means @ total) (q : Sort_laws.test) (i : Cell_spec.item) : {u_ : unit | Sort_laws.passes q i === (match q with | Sort_laws.Positive -> 0Z <
    i.below | Sort_laws.From a -> Cell_spec.before a i | Sort_laws.Outside (a, b) -> Cell_spec.before i a || Cell_spec.before b i | Sort_laws.There (m, d,
    a, b) -> i.above = 0Z - (i.of_.cut * d + m * i.of_.lean) && i.below = i.of_.rise && Sort_laws.right_side i.of_ && Sort_laws.reaches i.of_ a b |
    Sort_laws.Calm (e, a, b) -> not (Sort_laws.cross_between e i.of_ a b) | Sort_laws.Calm_all (l, a, b) -> Sort_laws.calm_with i.of_ l a b | Sort_laws.West
    w -> Sort_laws.west_of_side i.of_ w | Sort_laws.Off w -> not (Sort_laws.on_line_of i.of_ w) | Sort_laws.Until b -> Cell_spec.before i b |
    Sort_laws.Below b -> not (Cell_spec.before b i) | Sort_laws.At_mid (m, d) -> i.above = 0Z - (i.of_.cut * d + m * i.of_.lean) && i.below = i.of_.rise &&
    Sort_laws.right_side i.of_)} = Sort_laws.passes_def q i
let (is_between_means @ total) (a : Cell_spec.item) (b : Cell_spec.item) (w : Sort_laws.height_spot) : {u_ : unit | Slab_laws.is_between a b w === (a.above
    * w.n_ < w.y_ * a.below && w.y_ * b.below < b.above * w.n_)} = Slab_laws.is_between_def a b w
let (strictly_in_cell_means @ total) (c : Cell_spec.cell) (w : Sort_laws.height_spot) : {u_ : unit | Row_laws.strictly_in_cell c w === (Slab_laws.is_between
    c.bottom c.top w && Sort_laws.east_of_side c.to_west.of_ w && Sort_laws.west_of_side c.to_east.of_ w)} = Row_laws.strictly_in_cell_def c w
let (having_means @ total) (l : Cell_spec.cell list) (w : Sort_laws.height_spot) : {u_ : unit | Row_laws.having l w === (match l with [] -> 0Z | c :: rest
    -> Row_laws.having rest w + (if Row_laws.strictly_in_cell c w then 1Z else 0Z))} = Row_laws.having_def l w
let (on_line_means @ total) (l : Cell_laws.level_line) (w : Sort_laws.height_spot) : {u_ : unit | Cell_laws.on_line l w === (l.go_east * w.x_ + l.go_north *
    w.y_ = l.to_ * w.n_)} = Cell_laws.on_line_def l w
let (on_lines_means @ total) (l : Cell_laws.level_line list) (w : Sort_laws.height_spot) : {u_ : unit | Cell_laws.on_lines l w === (match l with [] -> false
    | k :: rest -> Cell_laws.on_line k w || Cell_laws.on_lines rest w)} = Cell_laws.on_lines_def l w
let (true_lines_means @ total) (l : Cell_laws.level_line list) : {u_ : unit | Cell_laws.true_lines l === (match l with [] -> true | k :: rest -> (k.go_east
    <> 0Z || k.go_north <> 0Z) && Cell_laws.true_lines rest)} = Cell_laws.true_lines_def l
let (height_lines_means @ total) (l : Cell_spec.item list) (more : Cell_laws.level_line list) : {u_ : unit | Cell_laws.height_lines l more === (match l with
    [] -> more | h :: rest -> { Cell_laws.go_east = 0Z; go_north = h.below; to_ = h.above } :: Cell_laws.height_lines rest more)} =
    Cell_laws.height_lines_def l more
let (side_lines_means @ total) (l : Cell_spec.side list) (more : Cell_laws.level_line list) : {u_ : unit | Cell_laws.side_lines l more === (match l with []
    -> more | e :: rest -> { Cell_laws.go_east = e.rise; go_north = 0Z - e.lean; to_ = e.cut } :: Cell_laws.side_lines rest more)} =
    Cell_laws.side_lines_def l more
let (heights_of_means @ total) (here : Cell_spec.side list) (bottom : Bigint.t) (top : Bigint.t) : {u_ : unit | Cell_laws.heights_of here bottom top ===
    (Cell_spec.sorted (Cell_spec.side_ends bottom top here (Cell_spec.crossings bottom top here [ Cell_spec.height top 1Z ])))} = Cell_laws.heights_of_def
    here bottom top
let (strip_lines_means @ total) (l : Cell_spec.side list) (u : Bigint.t) (bottom : Bigint.t) (top : Bigint.t) : {u_ : unit | Cell_laws.strip_lines l u
    bottom top === (let first = { Cell_laws.go_east = 0Z; go_north = 1Z; to_ = bottom } in if 0Z < u && bottom < top then first :: Cell_laws.height_lines
    (Cell_laws.heights_of (Cell_spec.passing bottom (bottom + u) l) bottom (bottom + u)) (Cell_laws.strip_lines l u (bottom + u) top) else [ first ])} =
    Cell_laws.strip_lines_def l u bottom top
let (lines_between_means @ total) (l : Cell_spec.side list) (bottom : Bigint.t) (top : Bigint.t) : {u_ : unit | Cell_laws.lines_between l bottom top ===
    (Cell_laws.side_lines l (Cell_laws.strip_lines l (Cell_spec.strip_height (Cell_spec.passing bottom top l) bottom top) bottom top))} =
    Cell_laws.lines_between_def l bottom top
let (sides_of_both_means @ total) (o : Held_laws.pair_of) : {u_ : unit | Held_laws.sides_of_both o === (Cell_spec.outline_sides 0Z 1Z o.one
    (Cell_spec.outline_sides (-1Z) (-1Z) o.two []))} = Held_laws.sides_of_both_def o
let (cell_at_means @ total) (l : Cell_spec.cell list) (i : Bigint.t) : {u_ : unit | Held_laws.cell_at l i === (match l with [] -> None | c :: rest -> if i =
    0Z then Some c else Held_laws.cell_at rest (i - 1Z))} = Held_laws.cell_at_def l i
let (lines_in_means @ total) (g : Held_laws.range) : {u_ : unit | Held_laws.lines_in g === (Cell_laws.lines_between (Held_laws.sides_of_both g.pair)
    g.bottom_of g.top_of)} = Held_laws.lines_in_def g
let (good_cell_means @ total) (c : Cell_spec.cell) : {u_ : unit | Good_laws.good_cell c === (let a = c.bottom in let b = c.top in let q = Sort_laws.At_mid
    (Cell_spec.mid_above a b, Cell_spec.mid_below a b) in 0Z < a.below && 0Z < b.below && Cell_spec.before a b && Sort_laws.passes q c.to_west &&
    Sort_laws.passes q c.to_east && Cell_spec.before c.to_east c.to_west)} = Good_laws.good_cell_def c
let (all_good_means @ total) (l : Cell_spec.cell list) : {u_ : unit | Good_laws.all_good l === (match l with [] -> true | c :: rest -> Good_laws.good_cell c
    && Good_laws.all_good rest)} = Good_laws.all_good_def l
let (range_of_means @ total) (o : Shape_spec.outline) : {u_ : unit | Area_laws.range_of o === (let pair = { Held_laws.one = o; two = [] } in match
    Cell_spec.outline_sides 0Z 1Z o [] with [] -> { pair; bottom_of = 0Z; top_of = 0Z } | e :: rest -> { pair; bottom_of = Cell_spec.lowest e.low rest;
    top_of = Cell_spec.highest e.high rest })} = Area_laws.range_of_def o
let (lines_of_means @ total) (o : Shape_spec.outline) : {u_ : unit | Area_laws.lines_of o === (Held_laws.lines_in (Area_laws.range_of o))} =
    Area_laws.lines_of_def o
let (in_cell_means @ total) (l : Cell_spec.cell list) (i : Bigint.t) (w : Sort_laws.height_spot) : {u_ : unit | Area_laws.in_cell l i w === (match
    Held_laws.cell_at l i with None -> false | Some c -> Row_laws.strictly_in_cell c w)} = Area_laws.in_cell_def l i w
let (held_at_means @ total) (l : Cell_spec.cell list) (i : Bigint.t) : {u_ : unit | Area_laws.held_at l i === (match Held_laws.cell_at l i with None ->
    Cell_spec.start () | Some c -> c.held)} = Area_laws.held_at_def l i
let (area_at_means @ total) (l : Cell_spec.cell list) (i : Bigint.t) : {u_ : unit | Area_laws.area_at l i === (match Held_laws.cell_at l i with None ->
    false | Some c -> Cell_spec.has_area c)} = Area_laws.area_at_def l i
let (range_of_both_means @ total) (o : Shape_spec.outline) (p : Shape_spec.outline) : {u_ : unit | Area_laws.range_of_both o p === (let pair = {
    Held_laws.one = o; two = p } in match Cell_spec.outline_sides 0Z 1Z o [], Cell_spec.outline_sides (-1Z) (-1Z) p [] with | e :: k, f :: l -> { pair;
    bottom_of = Shape_spec.most (Cell_spec.lowest e.low k) (Cell_spec.lowest f.low l); top_of = Shape_spec.least (Cell_spec.highest e.high k)
    (Cell_spec.highest f.high l) } | _ -> { pair; bottom_of = 0Z; top_of = 0Z })} = Area_laws.range_of_both_def o p
let (lines_of_both_means @ total) (o : Shape_spec.outline) (p : Shape_spec.outline) : {u_ : unit | Area_laws.lines_of_both o p === (Held_laws.lines_in
    (Area_laws.range_of_both o p))} = Area_laws.lines_of_both_def o p
let (key_at_means @ total) (l : Census_spec.key option list) (i : Bigint.t) : {u_ : unit | Group_laws.key_at l i === (match l with [] -> None | k :: rest ->
    if i = 1Z then k else Group_laws.key_at rest (i - 1Z))} = Group_laws.key_at_def l i
let (growing_means @ total) (l : Text_order.letters list) : {u_ : unit | Group_laws.growing l === (match l with [] -> true | n :: rest -> (match rest with
    [] -> true | m :: _ -> Text_order.earlier n m) && Group_laws.growing rest)} = Group_laws.growing_def l
let (among_means @ total) (l : Text_order.letters option list) (n : Text_order.letters) : {u_ : unit | Group_laws.among l n === (match l with [] -> false |
    m :: rest -> (match m with None -> false | Some m -> Text_order.same_text m n) || Group_laws.among rest n)} = Group_laws.among_def l n
let (closed_means @ total) (g : Bigint.t list) (l : Meet_spec.pair list) : {u_ : unit | Group_laws.closed g l === (match l with [] -> true | p :: rest ->
    not (Shape_spec.differ (Meet_spec.has g p.body) (Meet_spec.has g p.pond)) && Group_laws.closed g rest)} = Group_laws.closed_def g l
let (all_in_means @ total) (g : Bigint.t list) (h : Bigint.t list) : {u_ : unit | Group_laws.all_in g h === (match g with [] -> true | v :: rest ->
    Meet_spec.has h v && Group_laws.all_in rest h)} = Group_laws.all_in_def g h
let (reads_means @ total) (v : Bigint.t) (l : Bigint.t list) : {u_ : unit | Word_laws.reads v l === (match l with [] -> v | c :: rest -> Word_laws.reads
    (10Z * v + (c - 48Z)) rest)} = Word_laws.reads_def v l
let (digits_only_means @ total) (l : Bigint.t list) : {u_ : unit | Word_laws.digits_only l === (match l with [] -> true | c :: rest -> 48Z <= c && c <= 57Z
    && Word_laws.digits_only rest)} = Word_laws.digits_only_def l
let (on_one_at_means @ total) (w : Sort_laws.height_spot) (l : Shape_spec.edge list) : {u_ : unit | Common_laws.on_one_at w l === (match l with [] -> false
    | e :: rest -> Shape_spec.on_edge (Parity_laws.times w.n_ e) w.x_ w.y_ || Common_laws.on_one_at w rest)} = Common_laws.on_one_at_def w l
let (belongs_at_means @ total) (o : Shape_spec.outline) (w : Sort_laws.height_spot) : {u_ : unit | Common_laws.belongs_at o w === (Plain.by_odd
    (Shape_spec.outline_times w.n_ o) w.x_ w.y_ || Common_laws.on_one_at w (Shape_spec.all_edges o))} = Common_laws.belongs_at_def o w
let (at_mid_means @ total) (e : Cell_spec.side) (a : Cell_spec.item) (b : Cell_spec.item) : {u_ : unit | Area_adds.at_mid e a b === ({ Cell_spec.above = 0Z
    - (e.cut * Cell_spec.mid_below a b + Cell_spec.mid_above a b * e.lean); below = e.rise; of_ = e })} = Area_adds.at_mid_def e a b
let (between_sides_means @ total) (w : Cell_spec.side) (e : Cell_spec.side) (a : Cell_spec.item) (b : Cell_spec.item) : {u_ : unit | Area_adds.between_sides
    w e a b === ({ Cell_spec.bottom = a; top = b; to_west = Area_adds.at_mid w a b; to_east = Area_adds.at_mid e a b; held = Cell_spec.start () })} =
    Area_adds.between_sides_def w e a b
let (mixed__means @ total) (k : Bigint.t) (l : Bigint.t) (d : Bigint.t) (m : Bigint.t) : {u_ : unit | Area_adds.mixed_ k l d m === (k * d + l * m)} =
    Area_adds.mixed__def k l d m
let (lead_means @ total) (w : Cell_spec.side) (e : Cell_spec.side) : {u_ : unit | Area_adds.lead w e === (e.cut * w.rise - w.cut * e.rise)} =
    Area_adds.lead_def w e
let (slope_means @ total) (w : Cell_spec.side) (e : Cell_spec.side) : {u_ : unit | Area_adds.slope w e === (e.lean * w.rise - w.lean * e.rise)} =
    Area_adds.slope_def w e
let (width_means @ total) (w : Cell_spec.side) (e : Cell_spec.side) (a : Cell_spec.item) : {u_ : unit | Area_adds.width w e a === (Area_adds.mixed_
    (Area_adds.lead w e) (Area_adds.slope w e) a.below a.above)} = Area_adds.width_def w e a
let (area_between_means @ total) (w : Cell_spec.side) (e : Cell_spec.side) (q : Bigint.t) (a : Bigint.t) (b : Bigint.t) : {u_ : unit |
    Area_adds.area_between w e q a b === (Cell_spec.cell_area (Area_adds.between_sides w e (Cell_spec.height a q) (Cell_spec.height b q)))} =
    Area_adds.area_between_def w e q a b
