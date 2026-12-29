(* What the words of the contract in build.sh mean: for each word of the second statement, down to the last one, the equation that says what it is, in full
   names. A word that is made to say less, or nothing, fails here, in whatever file it stands. The words of the definition that the second statement uses
   too are among them: outlines, sides, cells and areas, and how the numbers of a line are written. build.sh holds this text to a
   checksum. Nothing is opened, so no file of the proof can put something else in front of a name.

   One word is not here: [Said_laws.question_in], of which the contract says what it does. *)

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

(* {1 Writing lists} *)

let (one_if_means @ total) (b : bool) : {u_ : unit | Basic_spec.one_if b === (if b then 1Z else 0Z)} = Basic_spec.one_if_def b
let (long__means @ total) (l : ('a : immutable_data) list) : {u_ : unit | Basic_spec.long_ l === (match l with [] -> 0Z | _ :: rest -> 1Z + Basic_spec.long_
    rest)} = Basic_spec.long__def l
let (join_means @ total) (a : Bigint.t list) (b : Bigint.t list) : {u_ : unit | Basic_spec.join a b === (match a with [] -> b | v :: rest -> v ::
    Basic_spec.join rest b)} = Basic_spec.join_def a b
let (maybe_written_means @ total) (v : Bigint.t option) (more : Bigint.t list) : {u_ : unit | Basic_spec.maybe_written v more === (match v with None -> 0Z
    :: more | Some v -> 1Z :: v :: more)} = Basic_spec.maybe_written_def v more
let (maybes_written_means @ total) (l : Bigint.t option list) (more : Bigint.t list) : {u_ : unit | Basic_spec.maybes_written l more === (match l with [] ->
    more | v :: rest -> Basic_spec.maybe_written v (Basic_spec.maybes_written rest more))} = Basic_spec.maybes_written_def l more
let (list_written_means @ total) (l : Bigint.t list) (more : Bigint.t list) : {u_ : unit | Basic_spec.list_written l more === (Basic_spec.long_ l ::
    Basic_spec.join l more)} = Basic_spec.list_written_def l more
let (name_written_means @ total) (n : Basic_spec.letters option) (more : Bigint.t list) : {u_ : unit | Basic_spec.name_written n more === (match n with None
    -> -1Z :: more | Some n -> Basic_spec.list_written n more)} = Basic_spec.name_written_def n more
let (texts_written_means @ total) (l : Basic_spec.letters list) (more : Bigint.t list) : {u_ : unit | Basic_spec.texts_written l more === (match l with []
    -> more | n :: rest -> Basic_spec.list_written n (Basic_spec.texts_written rest more))} = Basic_spec.texts_written_def l more
let (names_written_means @ total) (l : Basic_spec.letters option list) (more : Bigint.t list) : {u_ : unit | Basic_spec.names_written l more === (match l
    with [] -> more | n :: rest -> Basic_spec.name_written n (Basic_spec.names_written rest more))} = Basic_spec.names_written_def l more

(* {1 Profiles} *)

let (wanted_below_means @ total) (l : Profile_spec.form list) : {u_ : unit | Profile_spec.wanted_below l === (match l with [] -> false | f :: rest -> (match
    f with Profile_spec.Below _ -> true | _ -> false) || Profile_spec.wanted_below rest)} = Profile_spec.wanted_below_def l

(* {1 Corners and outlines} *)

let (path_means @ total) (first : Outline_spec.corner) (from : Outline_spec.corner) (later : Outline_spec.ring) : {u_ : unit | Outline_spec.path first from
    later === (match later with [] -> [ { Outline_spec.a = from; b = first } ] | c :: rest -> { Outline_spec.a = from; b = c } :: Outline_spec.path first c
    rest)} = Outline_spec.path_def first from later
let (ring_edges_means @ total) (r : Outline_spec.ring) : {u_ : unit | Outline_spec.ring_edges r === (match r with [] -> [] | c :: rest -> Outline_spec.path
    c c rest)} = Outline_spec.ring_edges_def r
let (corner_times_means @ total) (n : Bigint.t) (c : Outline_spec.corner) : {u_ : unit | Outline_spec.corner_times n c === ({ Outline_spec.x = n * c.x; y =
    n * c.y })} = ()
let (ring_times_means @ total) (n : Bigint.t) (r : Outline_spec.ring) : {u_ : unit | Outline_spec.ring_times n r === (match r with [] -> [] | c :: rest ->
    Outline_spec.corner_times n c :: Outline_spec.ring_times n rest)} = Outline_spec.ring_times_def n r
let (part_times_means @ total) (n : Bigint.t) (p : Outline_spec.part) : {u_ : unit | Outline_spec.part_times n p === (match p with [] -> [] | r :: rest ->
    Outline_spec.ring_times n r :: Outline_spec.part_times n rest)} = Outline_spec.part_times_def n p
let (outline_times_means @ total) (n : Bigint.t) (o : Outline_spec.outline) : {u_ : unit | Outline_spec.outline_times n o === (match o with [] -> [] | p ::
    rest -> Outline_spec.part_times n p :: Outline_spec.outline_times n rest)} = Outline_spec.outline_times_def n o
let (least_means @ total) (p : Bigint.t) (q : Bigint.t) : {u_ : unit | Outline_spec.least p q === (if q < p then q else p)} = Outline_spec.least_def p q
let (most_means @ total) (p : Bigint.t) (q : Bigint.t) : {u_ : unit | Outline_spec.most p q === (if p < q then q else p)} = Outline_spec.most_def p q

(* {1 Sides, cells and areas} *)

let (upright_means @ total) (p : Bigint.t) (a : Outline_spec.corner) (b : Outline_spec.corner) : {u_ : unit | Cell_spec.upright p a b === ({ Cell_spec.low =
    a.y; high = b.y; cut = a.x * (b.y - a.y) - a.y * (b.x - a.x); lean = b.x - a.x; rise = b.y - a.y; of_part = p })} = Cell_spec.upright_def p a b
let (sides_of_means @ total) (p : Bigint.t) (l : Outline_spec.edge list) (more : Cell_spec.side list) : {u_ : unit | Cell_spec.sides_of p l more === (match
    l with | [] -> more | e :: rest -> let later = Cell_spec.sides_of p rest more in if e.a.y < e.b.y then Cell_spec.upright p e.a e.b :: later else if
    e.b.y < e.a.y then Cell_spec.upright p e.b e.a :: later else later)} = Cell_spec.sides_of_def p l more
let (part_sides_means @ total) (p : Bigint.t) (l : Outline_spec.part) (more : Cell_spec.side list) : {u_ : unit | Cell_spec.part_sides p l more === (match l
    with [] -> more | g :: rest -> Cell_spec.sides_of p (Outline_spec.ring_edges g) (Cell_spec.part_sides p rest more))} = Cell_spec.part_sides_def p l more
let (outline_sides_means @ total) (p : Bigint.t) (step : Bigint.t) (o : Outline_spec.outline) (more : Cell_spec.side list) : {u_ : unit |
    Cell_spec.outline_sides p step o more === (match o with [] -> more | g :: rest -> Cell_spec.part_sides p g (Cell_spec.outline_sides (p + step) step rest
    more))} = Cell_spec.outline_sides_def p step o more
let (nowhere_means @ total) (u : unit) : {u_ : unit | Cell_spec.nowhere u === ({ Cell_spec.low = 0Z; high = 0Z; cut = 0Z; lean = 0Z; rise = 1Z; of_part = 0Z
    })} = Cell_spec.nowhere_def u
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
    Cell_spec.crossing bottom top e f rest === (let from = Outline_spec.most bottom (Outline_spec.most e.low f.low) in let upto = Outline_spec.least top
    (Outline_spec.least e.high f.high) in if from < upto then let turn = e.lean * f.rise - f.lean * e.rise in if turn = 0Z then rest else let v = f.cut *
    e.rise - e.cut * f.rise in let above = if turn < 0Z then 0Z - v else v in let below = if turn < 0Z then 0Z - turn else turn in if from * below < above
    && above < upto * below then Cell_spec.height above below :: rest else rest else rest)} = Cell_spec.crossing_def bottom top e f rest
let (crossings_of_means @ total) (bottom : Bigint.t) (top : Bigint.t) (e : Cell_spec.side) (l : Cell_spec.side list) (rest : Cell_spec.item list) : {u_ :
    unit | Cell_spec.crossings_of bottom top e l rest === (match l with [] -> rest | f :: later -> Cell_spec.crossing bottom top e f (Cell_spec.crossings_of
    bottom top e later rest))} = Cell_spec.crossings_of_def bottom top e l rest
let (crossings_means @ total) (bottom : Bigint.t) (top : Bigint.t) (l : Cell_spec.side list) (rest : Cell_spec.item list) : {u_ : unit | Cell_spec.crossings
    bottom top l rest === (match l with [] -> rest | e :: later -> Cell_spec.crossings_of bottom top e later (Cell_spec.crossings bottom top later rest))} =
    Cell_spec.crossings_def bottom top l rest
let (has_number_means @ total) (l : Bigint.t list) (v : Bigint.t) : {u_ : unit | Cell_spec.has_number l v === (match l with [] -> false | w :: rest -> w = v
    || Cell_spec.has_number rest v)} = Cell_spec.has_number_def l v
let (without_means @ total) (l : Bigint.t list) (v : Bigint.t) : {u_ : unit | Cell_spec.without l v === (match l with [] -> [] | w :: rest -> if w = v then
    Cell_spec.without rest v else w :: Cell_spec.without rest v)} = Cell_spec.without_def l v
let (pass_means @ total) (s : Bigint.t list) (e : Cell_spec.side) : {u_ : unit | Cell_spec.pass s e === (if Cell_spec.has_number s e.of_part then
    Cell_spec.without s e.of_part else e.of_part :: s)} = Cell_spec.pass_def s e
let (one_of_first_means @ total) (l : Bigint.t list) : {u_ : unit | Cell_spec.one_of_first l === (match l with [] -> false | p :: rest -> 0Z <= p ||
    Cell_spec.one_of_first rest)} = Cell_spec.one_of_first_def l
let (one_of_second_means @ total) (l : Bigint.t list) : {u_ : unit | Cell_spec.one_of_second l === (match l with [] -> false | p :: rest -> p < 0Z ||
    Cell_spec.one_of_second rest)} = Cell_spec.one_of_second_def l
let (at_height_means @ total) (m : Bigint.t) (d : Bigint.t) (l : Cell_spec.side list) : {u_ : unit | Cell_spec.at_height m d l === (match l with | [] -> []
    | e :: later -> if e.low * d <= m && m < e.high * d then { Cell_spec.above = 0Z - (e.cut * d + m * e.lean); below = e.rise; of_ = e } ::
    Cell_spec.at_height m d later else Cell_spec.at_height m d later)} = Cell_spec.at_height_def m d l
let (row_means @ total) (bottom : Cell_spec.item) (top : Cell_spec.item) (held : Bigint.t list) (e : Cell_spec.item) (l : Cell_spec.item list) (more :
    Cell_spec.cell list) : {u_ : unit | Cell_spec.row bottom top held e l more === (match l with [] -> more | w :: rest -> { bottom; top; to_west = w;
    to_east = e; held } :: Cell_spec.row bottom top (Cell_spec.pass held w.of_) w rest more)} = Cell_spec.row_def bottom top held e l more
let (mid_above_means @ total) (a : Cell_spec.item) (b : Cell_spec.item) : {u_ : unit | Cell_spec.mid_above a b === (a.above * b.below + b.above * a.below)}
    = ()
let (mid_below_means @ total) (a : Cell_spec.item) (b : Cell_spec.item) : {u_ : unit | Cell_spec.mid_below a b === (2Z * (a.below * b.below))} = ()
let (slab_means @ total) (l : Cell_spec.side list) (a : Cell_spec.item) (b : Cell_spec.item) (more : Cell_spec.cell list) : {u_ : unit | Cell_spec.slab l a
    b more === (match Cell_spec.sorted (Cell_spec.at_height (Cell_spec.mid_above a b) (Cell_spec.mid_below a b) l) with [] -> more | e :: rest ->
    Cell_spec.row a b (Cell_spec.pass [] e.of_) e rest more)} = Cell_spec.slab_def l a b more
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
    (if 0Z < u && bottom < top then let next = if top < bottom + u then top else bottom + u in Cell_spec.strip l bottom next (Cell_spec.strips l u next top)
    else [])} = Cell_spec.strips_def l u bottom top
let (count_means @ total) (l : Cell_spec.side list) : {u_ : unit | Cell_spec.count l === (match l with [] -> 0Z | _ :: rest -> 1Z + Cell_spec.count rest)} =
    Cell_spec.count_def l
let (strip_height_means @ total) (l : Cell_spec.side list) (bottom : Bigint.t) (top : Bigint.t) : {u_ : unit | Cell_spec.strip_height l bottom top === ((top
    - bottom) / (1Z + Outline_spec.least (Cell_spec.count l / 16Z) 1000Z) + 1Z)} = Cell_spec.strip_height_def l bottom top
let (lowest_means @ total) (v : Bigint.t) (l : Cell_spec.side list) : {u_ : unit | Cell_spec.lowest v l === (match l with [] -> v | e :: rest ->
    Outline_spec.least e.low (Cell_spec.lowest v rest))} = Cell_spec.lowest_def v l
let (highest_means @ total) (v : Bigint.t) (l : Cell_spec.side list) : {u_ : unit | Cell_spec.highest v l === (match l with [] -> v | e :: rest ->
    Outline_spec.most e.high (Cell_spec.highest v rest))} = Cell_spec.highest_def v l
let (cells_of_both_means @ total) (o : Outline_spec.outline) (p : Outline_spec.outline) : {u_ : unit | Cell_spec.cells_of_both o p === (let k =
    Cell_spec.outline_sides 0Z 1Z o [] in let l = Cell_spec.outline_sides (-1Z) (-1Z) p [] in match k, l with | e :: k_rest, f :: l_rest -> let bottom =
    Outline_spec.most (Cell_spec.lowest e.low k_rest) (Cell_spec.lowest f.low l_rest) in let top = Outline_spec.least (Cell_spec.highest e.high k_rest)
    (Cell_spec.highest f.high l_rest) in let all = Cell_spec.outline_sides 0Z 1Z o l in Cell_spec.strips all (Cell_spec.strip_height (Cell_spec.passing
    bottom top all) bottom top) bottom top | _ -> [])} = Cell_spec.cells_of_both_def o p
let (nothing_means @ total) (u : unit) : {u_ : unit | Cell_spec.nothing u === ({ Cell_spec.n = 0Z; d = 1Z })} = Cell_spec.nothing_def u
let (plus_means @ total) (a : Cell_spec.fraction) (b : Cell_spec.fraction) : {u_ : unit | Cell_spec.plus a b === (if a.n = 0Z then b else if b.n = 0Z then a
    else { Cell_spec.n = a.n * b.d + b.n * a.d; d = a.d * b.d })} = Cell_spec.plus_def a b
let (cell_area_means @ total) (c : Cell_spec.cell) : {u_ : unit | Cell_spec.cell_area c === (let w = c.to_west in let e = c.to_east in { Cell_spec.n =
    (w.above * e.below - e.above * w.below) * (c.top.above * c.bottom.below - c.bottom.above * c.top.below); d = (w.below * e.below) * Cell_spec.mid_below
    c.bottom c.top * (c.top.below * c.bottom.below) })} = Cell_spec.cell_area_def c
let (has_area_means @ total) (c : Cell_spec.cell) : {u_ : unit | Cell_spec.has_area c === (0Z < (Cell_spec.cell_area c).n)} = Cell_spec.has_area_def c
let (in_both_means @ total) (c : Cell_spec.cell) : {u_ : unit | Cell_spec.in_both c === (Cell_spec.one_of_first c.held && Cell_spec.one_of_second c.held)} =
    Cell_spec.in_both_def c
let (both_sum_means @ total) (l : Cell_spec.cell list) : {u_ : unit | Cell_spec.both_sum l === (match l with [] -> Cell_spec.nothing () | c :: rest -> let
    more = Cell_spec.both_sum rest in if Cell_spec.in_both c then Cell_spec.plus (Cell_spec.cell_area c) more else more)} = Cell_spec.both_sum_def l
let (shared_area_means @ total) (o : Outline_spec.outline) (p : Outline_spec.outline) : {u_ : unit | Cell_spec.shared_area o p === (Cell_spec.both_sum
    (Cell_spec.cells_of_both o p))} = Cell_spec.shared_area_def o p

(* {1 Which number of the line is which} *)

let (tie_code_means @ total) (k : Years_spec.tie) : {u_ : unit | Asked_spec.tie_code k === (match k with Years_spec.Low -> 0Z | Years_spec.Middle -> 1Z |
    Years_spec.Late -> 2Z | Years_spec.Leave -> 3Z)} = Asked_spec.tie_code_def k
let (corners_asked_means @ total) (r : Outline_spec.ring) (more : Bigint.t list) : {u_ : unit | Asked_spec.corners_asked r more === (match r with [] -> more
    | c :: rest -> c.x :: c.y :: Asked_spec.corners_asked rest more)} = Asked_spec.corners_asked_def r more
let (rings_asked_means @ total) (p : Outline_spec.part) (more : Bigint.t list) : {u_ : unit | Asked_spec.rings_asked p more === (match p with [] -> more | r
    :: rest -> Basic_spec.long_ r :: Asked_spec.corners_asked r (Asked_spec.rings_asked rest more))} = Asked_spec.rings_asked_def p more
let (parts_asked_means @ total) (o : Outline_spec.outline) (more : Bigint.t list) : {u_ : unit | Asked_spec.parts_asked o more === (match o with [] -> more
    | p :: rest -> Basic_spec.long_ p :: Asked_spec.rings_asked p (Asked_spec.parts_asked rest more))} = Asked_spec.parts_asked_def o more
let (lists_asked_means @ total) (l : Bigint.t option list list) (more : Bigint.t list) : {u_ : unit | Asked_spec.lists_asked l more === (match l with [] ->
    more | r :: rest -> Basic_spec.long_ r :: Basic_spec.maybes_written r (Asked_spec.lists_asked rest more))} = Asked_spec.lists_asked_def l more
let (lines_asked_means @ total) (l : Join_spec.table_line list) (more : Bigint.t list) : {u_ : unit | Asked_spec.lines_asked l more === (match l with [] ->
    more | x :: rest -> Basic_spec.name_written x.key (Basic_spec.long_ x.values :: Basic_spec.names_written x.values (Asked_spec.lines_asked rest more)))}
    = Asked_spec.lines_asked_def l more
let (table_asked_means @ total) (x : Join_spec.table) (more : Bigint.t list) : {u_ : unit | Asked_spec.table_asked x more === (Basic_spec.long_ x.columns ::
    Basic_spec.texts_written x.columns (Basic_spec.long_ x.lines :: Asked_spec.lines_asked x.lines more))} = Asked_spec.table_asked_def x more
let (tables_asked_means @ total) (l : Join_spec.table option list) (more : Bigint.t list) : {u_ : unit | Asked_spec.tables_asked l more === (match l with []
    -> more | x :: rest -> (match x with None -> 0Z :: Asked_spec.tables_asked rest more | Some x -> 1Z :: Asked_spec.table_asked x (Asked_spec.tables_asked
    rest more)))} = Asked_spec.tables_asked_def l more
let (dates_asked_means @ total) (l : Series_spec.date list) (more : Bigint.t list) : {u_ : unit | Asked_spec.dates_asked l more === (match l with [] -> more
    | x :: rest -> x.day :: Basic_spec.maybe_written x.ndvi (Basic_spec.maybe_written x.weight (Asked_spec.dates_asked rest more)))} =
    Asked_spec.dates_asked_def l more
let (fires_asked_means @ total) (l : Series_spec.fire list) (more : Bigint.t list) : {u_ : unit | Asked_spec.fires_asked l more === (match l with [] -> more
    | x :: rest -> x.inside :: Basic_spec.maybe_written x.power (Basic_spec.maybe_written x.peak (Basic_spec.maybe_written x.days (Asked_spec.fires_asked
    rest more))))} = Asked_spec.fires_asked_def l more
let (asked_means @ total) (q : Question_spec.question) : {u_ : unit | Asked_spec.asked q === (match q with | Question_spec.Cells g -> 2Z ::
    Basic_spec.one_if g.by_parts :: Basic_spec.one_if g.fill :: g.side :: g.least_part :: Basic_spec.long_ g.land_ :: Asked_spec.parts_asked g.land_ [] |
    Question_spec.Crops (over, crops, cells) -> 3Z :: over :: Basic_spec.list_written crops (Basic_spec.long_ cells :: Asked_spec.lists_asked cells []) |
    Question_spec.Tables j -> 4Z :: Basic_spec.one_if j.outer :: Basic_spec.one_if j.refuse :: Basic_spec.one_if j.latest :: Asked_spec.table_asked
    j.first_table (Basic_spec.long_ j.others :: Asked_spec.tables_asked j.others []) | Question_spec.Pixel (a, b, d, e) -> [ 5Z; a; b; d; e ] |
    Question_spec.Years (skip, tie, years, pixels) -> 6Z :: Basic_spec.one_if skip :: Asked_spec.tie_code tie :: years :: Basic_spec.long_ pixels ::
    Asked_spec.lists_asked pixels [] | Question_spec.Soil (wanted, l, m) -> 7Z :: Basic_spec.list_written wanted (Basic_spec.long_ l ::
    Basic_spec.maybes_written l (Basic_spec.long_ m :: Basic_spec.maybes_written m [])) | Question_spec.Greenness g -> 8Z :: Basic_spec.one_if g.closed ::
    g.first_day :: g.last_day :: Basic_spec.list_written g.drop (Basic_spec.long_ g.dates :: Asked_spec.dates_asked g.dates []) | Question_spec.Fires
    (years, least_days, l) -> 9Z :: years :: least_days :: Basic_spec.long_ l :: Asked_spec.fires_asked l [] | Question_spec.Profile text -> 10Z ::
    Basic_spec.list_written text [] | Question_spec.Dry c -> 11Z :: Basic_spec.maybe_written c [] | Question_spec.Slope x -> (match x with None -> [ 12Z; 0Z
    ] | Some x -> [ 12Z; 1Z; x.over_; x.under ]))} = Asked_spec.asked_def q
let (is_letter_means @ total) (c : Bigint.t) : {u_ : unit | Asked_spec.is_letter c === (0Z <= c && c <= 1_114_111Z && not (55_296Z <= c && c <= 57_343Z))} =
    Asked_spec.is_letter_def c
let (all_letters_means @ total) (n : Basic_spec.letters) : {u_ : unit | Asked_spec.all_letters n === (match n with [] -> true | c :: rest ->
    Asked_spec.is_letter c && Asked_spec.all_letters rest)} = Asked_spec.all_letters_def n
let (letters_or_none_means @ total) (n : Basic_spec.letters option) : {u_ : unit | Asked_spec.letters_or_none n === (match n with None -> true | Some n ->
    Asked_spec.all_letters n)} = Asked_spec.letters_or_none_def n
let (all_texts_means @ total) (l : Basic_spec.letters list) : {u_ : unit | Asked_spec.all_texts l === (match l with [] -> true | n :: rest ->
    Asked_spec.all_letters n && Asked_spec.all_texts rest)} = Asked_spec.all_texts_def l
let (all_values_means @ total) (l : Basic_spec.letters option list) : {u_ : unit | Asked_spec.all_values l === (match l with [] -> true | n :: rest ->
    Asked_spec.letters_or_none n && Asked_spec.all_values rest)} = Asked_spec.all_values_def l
let (all_lines_means @ total) (l : Join_spec.table_line list) : {u_ : unit | Asked_spec.all_lines l === (match l with [] -> true | x :: rest ->
    Asked_spec.letters_or_none x.key && Asked_spec.all_values x.values && Asked_spec.all_lines rest)} = Asked_spec.all_lines_def l
let (table_said_means @ total) (x : Join_spec.table) : {u_ : unit | Asked_spec.table_said x === (Asked_spec.all_texts x.columns && Asked_spec.all_lines
    x.lines)} = Asked_spec.table_said_def x
let (tables_said_means @ total) (l : Join_spec.table option list) : {u_ : unit | Asked_spec.tables_said l === (match l with [] -> true | x :: rest -> (match
    x with None -> true | Some x -> Asked_spec.table_said x) && Asked_spec.tables_said rest)} = Asked_spec.tables_said_def l
let (rows_even_means @ total) (years : Bigint.t) (l : Bigint.t option list list) : {u_ : unit | Asked_spec.rows_even years l === (match l with [] -> true |
    r :: rest -> Basic_spec.long_ r = years && Asked_spec.rows_even years rest)} = Asked_spec.rows_even_def years l
let (is_question_means @ total) (q : Question_spec.question) : {u_ : unit | Asked_spec.is_question q === (match q with | Question_spec.Tables j ->
    Asked_spec.table_said j.first_table && Asked_spec.tables_said j.others | Question_spec.Years (_, _, years, pixels) -> Asked_spec.rows_even (if years <
    0Z then 0Z else years) pixels | Question_spec.Profile text -> Asked_spec.all_letters text | Question_spec.Slope (Some x) -> 0Z < x.under | _ -> true)} =
    Asked_spec.is_question_def q

(* {1 The rule once more: words of several sections} *)

let (amount_means @ total) (l : ('a : immutable_data) list) : {u_ : unit | Plain.amount l === (match l with [] -> 0Z | _ :: rest -> Plain.amount rest + 1Z)}
    = Plain.amount_def l
let (follow_means @ total) (a : Bigint.t list) (b : Bigint.t list) : {u_ : unit | Plain.follow a b === (match a with [] -> b | v :: rest -> v ::
    Plain.follow rest b)} = Plain.follow_def a b
let (counted_means @ total) (l : Bigint.t list) : {u_ : unit | Plain.counted l === (Plain.amount l :: l)} = Plain.counted_def l
let (maybe_said_means @ total) (v : Bigint.t option) : {u_ : unit | Plain.maybe_said v === (match v with None -> [ 0Z ] | Some v -> [ 1Z; v ])} =
    Plain.maybe_said_def v
let (maybes_said_means @ total) (l : Bigint.t option list) : {u_ : unit | Plain.maybes_said l === (match l with [] -> [] | v :: rest -> Plain.follow
    (Plain.maybe_said v) (Plain.maybes_said rest))} = Plain.maybes_said_def l
let (yes_means @ total) (b : bool) : {u_ : unit | Plain.yes b === (if b then 1Z else 0Z)} = Plain.yes_def b
let (rounded_means @ total) (a : Bigint.t) (b : Bigint.t) : {u_ : unit | Plain.rounded a b === (let q = a / b in if b <= 2Z * (a - q * b) then q + 1Z else
    q)} = Plain.rounded_def a b
let (one_of_means @ total) (v : Bigint.t) (l : Bigint.t list) : {u_ : unit | Plain.one_of v l === (match l with [] -> false | w :: rest -> Plain.one_of v
    rest || v = w)} = Plain.one_of_def v l
let (out_means @ total) (low : Bigint.t) (v : Bigint.t) (high : Bigint.t) : {u_ : unit | Plain.out low v high === (v < low || high < v)} = Plain.out_def low
    v high
let (some_out_means @ total) (low : Bigint.t) (high : Bigint.t) (l : Bigint.t list) : {u_ : unit | Plain.some_out low high l === (match l with [] -> false |
    v :: rest -> Plain.out low v high || Plain.some_out low high rest)} = Plain.some_out_def low high l
let (maybe_out_means @ total) (low : Bigint.t) (v : Bigint.t option) (high : Bigint.t) : {u_ : unit | Plain.maybe_out low v high === (match v with None ->
    false | Some v -> Plain.out low v high)} = Plain.maybe_out_def low v high
let (one_out_means @ total) (low : Bigint.t) (high : Bigint.t) (l : Bigint.t option list) : {u_ : unit | Plain.one_out low high l === (match l with [] ->
    false | v :: rest -> Plain.maybe_out low v high || Plain.one_out low high rest)} = Plain.one_out_def low high l
let (one_row_out_means @ total) (low : Bigint.t) (high : Bigint.t) (l : Bigint.t option list list) : {u_ : unit | Plain.one_row_out low high l === (match l
    with [] -> false | r :: rest -> Plain.one_out low high r || Plain.one_row_out low high rest)} = Plain.one_row_out_def low high l
let (amount_all_means @ total) (l : Bigint.t option list list) : {u_ : unit | Plain.amount_all l === (match l with [] -> 0Z | r :: rest -> Plain.amount_all
    rest + Plain.amount r)} = Plain.amount_all_def l
let (first_reason_means @ total) (l : Plain.reason list) : {u_ : unit | Plain.first_reason l === (match l with [] -> [] | r :: rest -> if r.holds_ then
    r.given_out else Plain.first_reason rest)} = Plain.first_reason_def l

(* {1 The rule once more: sections 3 and 7} *)

let (times_seen_means @ total) (k : Bigint.t) (l : Bigint.t option list) : {u_ : unit | Plain_land.times_seen k l === (match l with [] -> 0Z | v :: rest ->
    Plain_land.times_seen k rest + (match v with None -> 0Z | Some c -> Plain.yes (c = k)))} = Plain_land.times_seen_def k l
let (seen_up_to_means @ total) (k : Bigint.t) (l : Bigint.t option list) : {u_ : unit | Plain_land.seen_up_to k l === (if k <= 0Z then 0Z else
    Plain_land.seen_up_to (k - 1Z) l + Plain_land.times_seen k l)} = Plain_land.seen_up_to_def k l
let (crops_up_to_means @ total) (k : Bigint.t) (crops : Bigint.t list) (l : Bigint.t option list) : {u_ : unit | Plain_land.crops_up_to k crops l === (if k
    <= 0Z then 0Z else Plain_land.crops_up_to (k - 1Z) crops l + (if Plain.one_of k crops then Plain_land.times_seen k l else 0Z))} =
    Plain_land.crops_up_to_def k crops l
let (cell_said_means @ total) (over : Bigint.t) (crops : Bigint.t list) (l : Bigint.t option list) : {u_ : unit | Plain_land.cell_said over crops l === (let
    a = Plain_land.crops_up_to 13Z crops l in let b = Plain_land.seen_up_to 13Z l in Plain.amount l :: b :: Plain.follow (Plain.maybe_said (if b = 0Z then
    None else Some (Plain.rounded (a * 1_000_000Z) b))) [ Plain.yes (b <> 0Z && 0Z < 1_000Z * a - over * b) ])} = Plain_land.cell_said_def over crops l
let (crops_said_means @ total) (over : Bigint.t) (crops : Bigint.t list) (cells : Bigint.t option list list) : {u_ : unit | Plain_land.crops_said over crops
    cells === (match cells with [] -> [] | l :: rest -> Plain.follow (Plain_land.cell_said over crops l) (Plain_land.crops_said over crops rest))} =
    Plain_land.crops_said_def over crops cells
let (crops_reasons_means @ total) (over : Bigint.t) (crops : Bigint.t list) (cells : Bigint.t option list list) : {u_ : unit | Plain_land.crops_reasons over
    crops cells === ([ { Plain.given_out = [ 30Z ]; holds_ = 10_000_000Z < Plain.amount cells || 1_000_000_000Z < Plain.amount_all cells }; {
    Plain.given_out = [ 31Z ]; holds_ = Plain.out 0Z over 1_000Z }; { Plain.given_out = [ 32Z ]; holds_ = Plain.some_out 1Z 13Z crops }; { Plain.given_out =
    [ 33Z ]; holds_ = Plain.one_row_out 1Z 13Z cells } ])} = Plain_land.crops_reasons_def over crops cells
let (is_wanted_land_means @ total) (wanted : Bigint.t list) (c : Bigint.t option) : {u_ : unit | Plain_land.is_wanted_land wanted c === (match c with None
    -> false | Some c -> Plain.one_of c wanted)} = Plain_land.is_wanted_land_def wanted c
let (value_said_means @ total) (wanted : Bigint.t list) (v : Bigint.t option) (c : Bigint.t option) : {u_ : unit | Plain_land.value_said wanted v c === (if
    Plain_land.is_wanted_land wanted c then v else None)} = Plain_land.value_said_def wanted v c
let (soil_said_values_means @ total) (wanted : Bigint.t list) (l : Bigint.t option list) (m : Bigint.t option list) : {u_ : unit |
    Plain_land.soil_said_values wanted l m === (match l, m with v :: l, c :: m -> Plain_land.value_said wanted v c :: Plain_land.soil_said_values wanted l m
    | _ -> [])} = Plain_land.soil_said_values_def wanted l m
let (known_ones_means @ total) (l : Bigint.t option list) : {u_ : unit | Plain_land.known_ones l === (match l with [] -> 0Z | v :: rest ->
    Plain_land.known_ones rest + (match v with None -> 0Z | Some _ -> 1Z))} = Plain_land.known_ones_def l
let (wanted_pixels_means @ total) (wanted : Bigint.t list) (m : Bigint.t option list) : {u_ : unit | Plain_land.wanted_pixels wanted m === (match m with []
    -> 0Z | c :: rest -> Plain_land.wanted_pixels wanted rest + Plain.yes (Plain_land.is_wanted_land wanted c))} = Plain_land.wanted_pixels_def wanted m
let (values_without_class_means @ total) (l : Bigint.t option list) (m : Bigint.t option list) : {u_ : unit | Plain_land.values_without_class l m === (match
    l, m with v :: l, c :: m -> Plain_land.values_without_class l m + (match v, c with Some _, None -> 1Z | _ -> 0Z) | _ -> 0Z)} =
    Plain_land.values_without_class_def l m
let (soil_said_means @ total) (wanted : Bigint.t list) (l : Bigint.t option list) (m : Bigint.t option list) : {u_ : unit | Plain_land.soil_said wanted l m
    === (let kept = Plain_land.soil_said_values wanted l m in let first = Plain_land.known_ones kept in let second = Plain_land.wanted_pixels wanted m -
    first in let fourth = Plain_land.values_without_class l m in let third = Plain_land.known_ones l - first - fourth in Plain.follow (Plain.maybes_said
    kept) [ first; second; third; fourth; Plain.amount l - (first + second + third + fourth) ])} = Plain_land.soil_said_def wanted l m
let (soil_reasons_means @ total) (wanted : Bigint.t list) (l : Bigint.t option list) (m : Bigint.t option list) : {u_ : unit | Plain_land.soil_reasons
    wanted l m === ([ { Plain.given_out = [ 70Z ]; holds_ = 1_000_000_000Z < Plain.amount l || 1_000_000_000Z < Plain.amount m }; { Plain.given_out = [ 71Z
    ]; holds_ = Plain.amount l <> Plain.amount m }; { Plain.given_out = [ 72Z ]; holds_ = Plain.some_out 1Z 13Z wanted }; { Plain.given_out = [ 73Z ];
    holds_ = Plain.one_out 1Z 13Z m }; { Plain.given_out = [ 74Z ]; holds_ = Plain.one_out (-1_000_000_000_000Z) 1_000_000_000_000Z l } ])} =
    Plain_land.soil_reasons_def wanted l m

(* {1 The rule once more: section 6} *)

let (in_year_means @ total) (y : Bigint.t) (l : Bigint.t option list) : {u_ : unit | Plain_years.in_year y l === (match l with [] -> None | v :: rest -> if
    y = 1Z then v else Plain_years.in_year (y - 1Z) rest)} = Plain_years.in_year_def y l
let (ballot_means @ total) (skip : bool) (l : Bigint.t option list) (y : Bigint.t) : {u_ : unit | Plain_years.ballot skip l y === (match Plain_years.in_year
    y l with Some c -> c | None -> if skip then 0Z else 14Z)} = Plain_years.ballot_def skip l y
let (polled_means @ total) (skip : bool) (l : Bigint.t option list) (c : Bigint.t) (y : Bigint.t) : {u_ : unit | Plain_years.polled skip l c y === (if y <=
    0Z then 0Z else Plain_years.polled skip l c (y - 1Z) + Plain.yes (Plain_years.ballot skip l y = c))} = Plain_years.polled_def skip l c y
let (polls_means @ total) (skip : bool) (l : Bigint.t option list) (c : Bigint.t) : {u_ : unit | Plain_years.polls skip l c === (Plain_years.polled skip l c
    (Plain.amount l))} = Plain_years.polls_def skip l c
let (none_better_means @ total) (skip : bool) (l : Bigint.t option list) (c : Bigint.t) (k : Bigint.t) : {u_ : unit | Plain_years.none_better skip l c k ===
    (k <= 0Z || (Plain_years.polls skip l k <= Plain_years.polls skip l c && Plain_years.none_better skip l c (k - 1Z)))} = Plain_years.none_better_def skip
    l c k
let (leads_means @ total) (skip : bool) (l : Bigint.t option list) (c : Bigint.t) : {u_ : unit | Plain_years.leads skip l c === (0Z < c && 0Z <
    Plain_years.polls skip l c && Plain_years.none_better skip l c 14Z)} = Plain_years.leads_def skip l c
let (leading_means @ total) (skip : bool) (l : Bigint.t option list) (k : Bigint.t) : {u_ : unit | Plain_years.leading skip l k === (if k <= 0Z then 0Z else
    Plain_years.leading skip l (k - 1Z) + Plain.yes (Plain_years.leads skip l k))} = Plain_years.leading_def skip l k
let (lowest_ahead_means @ total) (skip : bool) (l : Bigint.t option list) (k : Bigint.t) : {u_ : unit | Plain_years.lowest_ahead skip l k === (if k <= 0Z
    then 0Z else let lower = Plain_years.lowest_ahead skip l (k - 1Z) in if lower <> 0Z then lower else if Plain_years.leads skip l k then k else 0Z)} =
    Plain_years.lowest_ahead_def skip l k
let (leader_in_means @ total) (skip : bool) (l : Bigint.t option list) (y : Bigint.t) : {u_ : unit | Plain_years.leader_in skip l y === (if 1Z <= y && y <=
    Plain.amount l && Plain_years.leads skip l (Plain_years.ballot skip l y) then Plain_years.ballot skip l y else 0Z)} = Plain_years.leader_in_def skip l y
let (latest_ahead_means @ total) (skip : bool) (l : Bigint.t option list) (y : Bigint.t) : {u_ : unit | Plain_years.latest_ahead skip l y === (if y <= 0Z
    then 0Z else let c = Plain_years.leader_in skip l y in if c <> 0Z then c else Plain_years.latest_ahead skip l (y - 1Z))} = Plain_years.latest_ahead_def
    skip l y
let (nearest_ahead_means @ total) (skip : bool) (l : Bigint.t option list) (d : Bigint.t) : {u_ : unit | Plain_years.nearest_ahead skip l d === (if
    Plain.amount l <= d then 0Z else if (Plain.amount l + 1Z - d) mod 2Z = 0Z then let c = Plain_years.leader_in skip l ((Plain.amount l + 1Z - d) / 2Z) in
    if c <> 0Z then c else let c = Plain_years.leader_in skip l ((Plain.amount l + 1Z + d) / 2Z) in if c <> 0Z then c else Plain_years.nearest_ahead skip l
    (d + 1Z) else Plain_years.nearest_ahead skip l (d + 1Z))} = Plain_years.nearest_ahead_def skip l d
let (some_class_means @ total) (c : Bigint.t) : {u_ : unit | Plain_years.some_class c === (if 1Z <= c && c <= 13Z then Some c else None)} =
    Plain_years.some_class_def c
let (class_said_means @ total) (skip : bool) (tie : Plain_years.choice) (l : Bigint.t option list) : {u_ : unit | Plain_years.class_said skip tie l === (if
    Plain_years.leading skip l 14Z = 1Z then Plain_years.lowest_ahead skip l 14Z else match tie with Low -> Plain_years.lowest_ahead skip l 14Z | Middle ->
    Plain_years.nearest_ahead skip l 0Z | Late -> Plain_years.latest_ahead skip l (Plain.amount l) | Leave -> 0Z)} = Plain_years.class_said_def skip tie l
let (classes_known_means @ total) (l : Bigint.t option list) : {u_ : unit | Plain_years.classes_known l === (match l with [] -> 0Z | v :: rest ->
    Plain_years.classes_known rest + (match v with None -> 0Z | Some _ -> 1Z))} = Plain_years.classes_known_def l
let (pixel_classes_means @ total) (skip : bool) (tie : Plain_years.choice) (l : Bigint.t option list) : {u_ : unit | Plain_years.pixel_classes skip tie l
    === (let c = Plain_years.lowest_ahead skip l 14Z in Plain.follow (Plain.maybe_said (Plain_years.some_class (Plain_years.class_said skip tie l))) [ (if c
    = 0Z then 0Z else Plain_years.polls skip l c); Plain_years.classes_known l; Plain.yes (2Z <= Plain_years.leading skip l 14Z) ])} =
    Plain_years.pixel_classes_def skip tie l
let (years_said_means @ total) (skip : bool) (tie : Plain_years.choice) (pixels : Bigint.t option list list) : {u_ : unit | Plain_years.years_said skip tie
    pixels === (match pixels with [] -> [] | l :: rest -> Plain.follow (Plain_years.pixel_classes skip tie l) (Plain_years.years_said skip tie rest))} =
    Plain_years.years_said_def skip tie pixels
let (years_reasons_means @ total) (years : Bigint.t) (pixels : Bigint.t option list list) : {u_ : unit | Plain_years.years_reasons years pixels === ([ {
    Plain.given_out = [ 60Z ]; holds_ = Plain.out 1Z years 100Z }; { Plain.given_out = [ 61Z ]; holds_ = Plain.one_row_out 1Z 13Z pixels } ])} =
    Plain_years.years_reasons_def years pixels

(* {1 The rule once more: sections 8 and 9} *)

let (is_bad_means @ total) (drop : Bigint.t list) (x : Plain_series.dated) : {u_ : unit | Plain_series.is_bad drop x === ((match x.Series_spec.ndvi with
    None -> true | Some _ -> false) || (match drop with [] -> false | _ -> (match x.Series_spec.weight with None -> true | Some w -> Plain.one_of w drop)))}
    = Plain_series.is_bad_def drop x
let (value_kept_means @ total) (drop : Bigint.t list) (x : Plain_series.dated) : {u_ : unit | Plain_series.value_kept drop x === (if Plain_series.is_bad
    drop x then None else x.Series_spec.ndvi)} = Plain_series.value_kept_def drop x
let (good_said_means @ total) (drop : Bigint.t list) (l : Plain_series.dated list) : {u_ : unit | Plain_series.good_said drop l === (match l with [] -> [] |
    x :: rest -> Plain_series.value_kept drop x :: Plain_series.good_said drop rest)} = Plain_series.good_said_def drop l
let (lies_means @ total) (p : Plain_series.place_) (x : Plain_series.dated) : {u_ : unit | Plain_series.lies p x === (match p with Plain_series.Everywhere
    -> true | Plain_series.Before a -> x.Series_spec.day < a | Plain_series.After b -> b < x.Series_spec.day | Plain_series.From_on b -> b <=
    x.Series_spec.day)} = Plain_series.lies_def p x
let (dates_at_means @ total) (p : Plain_series.place_) (l : Plain_series.dated list) : {u_ : unit | Plain_series.dates_at p l === (match l with [] -> 0Z | x
    :: rest -> Plain_series.dates_at p rest + Plain.yes (Plain_series.lies p x))} = Plain_series.dates_at_def p l
let (goods_at_means @ total) (p : Plain_series.place_) (drop : Bigint.t list) (l : Plain_series.dated list) : {u_ : unit | Plain_series.goods_at p drop l
    === (match l with [] -> 0Z | x :: rest -> Plain_series.goods_at p drop rest + Plain.yes (Plain_series.lies p x && not (Plain_series.is_bad drop x)))} =
    Plain_series.goods_at_def p drop l
let (sum_at_means @ total) (p : Plain_series.place_) (drop : Bigint.t list) (l : Plain_series.dated list) : {u_ : unit | Plain_series.sum_at p drop l ===
    (match l with [] -> 0Z | x :: rest -> Plain_series.sum_at p drop rest + (if Plain_series.lies p x then (match Plain_series.value_kept drop x with None
    -> 0Z | Some v -> v) else 0Z))} = Plain_series.sum_at_def p drop l
let (behind_means @ total) (closed : bool) (last : Bigint.t) : {u_ : unit | Plain_series.behind closed last === (if closed then Plain_series.After last else
    Plain_series.From_on last)} = Plain_series.behind_def closed last
let (green_said_means @ total) (closed : bool) (first : Bigint.t) (last : Bigint.t) (drop : Bigint.t list) (l : Plain_series.dated list) : {u_ : unit |
    Plain_series.green_said closed first last drop l === (let later = Plain_series.behind closed last in let k = Plain_series.goods_at
    Plain_series.Everywhere drop l - Plain_series.goods_at (Plain_series.Before first) drop l - Plain_series.goods_at later drop l in let s =
    Plain_series.sum_at Plain_series.Everywhere drop l - Plain_series.sum_at (Plain_series.Before first) drop l - Plain_series.sum_at later drop l in
    Plain.follow (Plain.maybes_said (Plain_series.good_said drop l)) (Plain.follow (Plain.maybe_said (if k = 0Z then None else Some (Plain.rounded s k)))
    [ k; Plain_series.dates_at Plain_series.Everywhere l - Plain_series.dates_at (Plain_series.Before first) l - Plain_series.dates_at later l ]))} =
    Plain_series.green_said_def closed first last drop l
let (day_out_means @ total) (l : Plain_series.dated list) : {u_ : unit | Plain_series.day_out l === (match l with [] -> false | x :: rest -> Plain.out
    (-1_000_000Z) x.Series_spec.day 1_000_000Z || Plain_series.day_out rest)} = Plain_series.day_out_def l
let (ndvi_out_means @ total) (l : Plain_series.dated list) : {u_ : unit | Plain_series.ndvi_out l === (match l with [] -> false | x :: rest ->
    Plain.maybe_out (-10_000Z) x.Series_spec.ndvi 10_000Z || Plain_series.ndvi_out rest)} = Plain_series.ndvi_out_def l
let (weight_out_means @ total) (l : Plain_series.dated list) : {u_ : unit | Plain_series.weight_out l === (match l with [] -> false | x :: rest ->
    Plain.maybe_out 0Z x.Series_spec.weight 100Z || Plain_series.weight_out rest)} = Plain_series.weight_out_def l
let (green_reasons_means @ total) (first : Bigint.t) (last : Bigint.t) (drop : Bigint.t list) (l : Plain_series.dated list) : {u_ : unit |
    Plain_series.green_reasons first last drop l === ([ { Plain.given_out = [ 80Z ]; holds_ = 100_000Z < Plain.amount l || 1_000Z < Plain.amount drop }; {
    Plain.given_out = [ 81Z ]; holds_ = Plain.out (-1_000_000Z) first 1_000_000Z || Plain.out (-1_000_000Z) last 1_000_000Z || last < first }; {
    Plain.given_out = [ 82Z ]; holds_ = Plain_series.day_out l }; { Plain.given_out = [ 83Z ]; holds_ = Plain_series.ndvi_out l }; { Plain.given_out = [ 84Z
    ]; holds_ = Plain_series.weight_out l || Plain.some_out 0Z 100Z drop } ])} = Plain_series.green_reasons_def first last drop l
let (figure_of_means @ total) (f : Plain_series.figure) (x : Plain_series.burnt) : {u_ : unit | Plain_series.figure_of f x === (match f with
    Plain_series.Power -> x.Series_spec.power | Plain_series.Peak -> x.Series_spec.peak | Plain_series.Days -> x.Series_spec.days)} =
    Plain_series.figure_of_def f x
let (inside_all_means @ total) (l : Plain_series.burnt list) : {u_ : unit | Plain_series.inside_all l === (match l with [] -> 0Z | x :: rest ->
    Plain_series.inside_all rest + x.Series_spec.inside)} = Plain_series.inside_all_def l
let (inside_without_means @ total) (f : Plain_series.figure) (l : Plain_series.burnt list) : {u_ : unit | Plain_series.inside_without f l === (match l with
    [] -> 0Z | x :: rest -> Plain_series.inside_without f rest + (match Plain_series.figure_of f x with None -> x.Series_spec.inside | Some _ -> 0Z))} =
    Plain_series.inside_without_def f l
let (with_part_means @ total) (f : Plain_series.figure) (l : Plain_series.burnt list) : {u_ : unit | Plain_series.with_part f l === (match l with [] -> 0Z |
    x :: rest -> Plain_series.with_part f rest + (match Plain_series.figure_of f x with None -> 0Z | Some v -> v) * x.Series_spec.inside)} =
    Plain_series.with_part_def f l
let (none_known_means @ total) (f : Plain_series.figure) (l : Plain_series.burnt list) : {u_ : unit | Plain_series.none_known f l === (match l with [] ->
    true | x :: rest -> (match Plain_series.figure_of f x with None -> true | Some _ -> false) && Plain_series.none_known f rest)} =
    Plain_series.none_known_def f l
let (peak_from_means @ total) (m : Bigint.t option) (l : Plain_series.burnt list) : {u_ : unit | Plain_series.peak_from m l === (match l with | [] -> m | x
    :: rest -> Plain_series.peak_from (match x.Series_spec.peak with None -> m | Some v -> (match m with None -> Some v | Some w -> if w <= v then Some v
    else m)) rest)} = Plain_series.peak_from_def m l
let (with_number_means @ total) (f : Plain_series.figure) (l : Plain_series.burnt list) : {u_ : unit | Plain_series.with_number f l ===
    (Plain_series.inside_all l - Plain_series.inside_without f l)} = Plain_series.with_number_def f l
let (fires_said_means @ total) (years : Bigint.t) (least : Bigint.t) (l : Plain_series.burnt list) : {u_ : unit | Plain_series.fires_said years least l ===
    (let days = Plain_series.with_part Plain_series.Days l in Plain.follow (Plain.maybe_said (if Plain_series.none_known Plain_series.Power l then None else
    Some (Plain.rounded (Plain_series.with_part Plain_series.Power l * 100Z) (Plain_series.with_number Plain_series.Power l * years)))) (Plain.follow
    (Plain.maybe_said (Plain_series.peak_from None l)) (Plain.follow (Plain.maybe_said (if Plain_series.none_known Plain_series.Days l then None else if
    least * 1_000Z <= days then Some (Plain.rounded days (years * 1_000Z)) else Some 0Z)) [ Plain_series.inside_all l; Plain_series.with_number
    Plain_series.Days l ])))} = Plain_series.fires_said_def years least l
let (inside_out_means @ total) (l : Plain_series.burnt list) : {u_ : unit | Plain_series.inside_out l === (match l with [] -> false | x :: rest -> Plain.out
    1Z x.Series_spec.inside 1_000_000Z || Plain_series.inside_out rest)} = Plain_series.inside_out_def l
let (figure_out_means @ total) (l : Plain_series.burnt list) : {u_ : unit | Plain_series.figure_out l === (match l with | [] -> false | x :: rest ->
    Plain.maybe_out 0Z x.Series_spec.power 600_000_000Z || Plain.maybe_out 0Z x.Series_spec.peak 10_000_000Z || Plain.maybe_out 0Z x.Series_spec.days
    21_960Z || Plain_series.figure_out rest)} = Plain_series.figure_out_def l
let (fires_reasons_means @ total) (years : Bigint.t) (least : Bigint.t) (l : Plain_series.burnt list) : {u_ : unit | Plain_series.fires_reasons years least
    l === ([ { Plain.given_out = [ 90Z ]; holds_ = 1_000_000Z < Plain.amount l }; { Plain.given_out = [ 91Z ]; holds_ = Plain.out 1Z years 60Z }; {
    Plain.given_out = [ 92Z ]; holds_ = Plain.out 0Z least 1_000_000Z }; { Plain.given_out = [ 93Z ]; holds_ = Plain_series.inside_out l }; {
    Plain.given_out = [ 94Z ]; holds_ = Plain_series.figure_out l } ])} = Plain_series.fires_reasons_def years least l

(* {1 The rule once more: sections 5, 11 and 12} *)

let (turned_area_means @ total) (a : Bigint.t) (b : Bigint.t) (d : Bigint.t) (e : Bigint.t) : {u_ : unit | Plain_small.turned_area a b d e === (if b * d < a
    * e then a * e - b * d else b * d - a * e)} = Plain_small.turned_area_def a b d e
let (pixel_said_means @ total) (a : Bigint.t) (b : Bigint.t) (d : Bigint.t) (e : Bigint.t) : {u_ : unit | Plain_small.pixel_said a b d e ===
    ([ Plain.rounded (Plain_small.turned_area a b d e) 100_000_000_000_000Z ])} = Plain_small.pixel_said_def a b d e
let (far_out_means @ total) (v : Bigint.t) : {u_ : unit | Plain_small.far_out v === (Plain.out (-1_000_000_000_000_000Z) v 1_000_000_000_000_000Z)} =
    Plain_small.far_out_def v
let (pixel_reasons_means @ total) (a : Bigint.t) (b : Bigint.t) (d : Bigint.t) (e : Bigint.t) : {u_ : unit | Plain_small.pixel_reasons a b d e === ([ {
    Plain.given_out = [ 50Z ]; holds_ = Plain_small.far_out a || Plain_small.far_out b || Plain_small.far_out d || Plain_small.far_out e }; {
    Plain.given_out = [ 51Z ]; holds_ = a * e = b * d } ])} = Plain_small.pixel_reasons_def a b d e
let (dry_said_means @ total) (c : Bigint.t option) : {u_ : unit | Plain_small.dry_said c === (Plain.maybe_said (match c with None -> None | Some c -> Some
    (Plain.rounded (c * 7_500Z) (17_500Z - c))))} = Plain_small.dry_said_def c
let (dry_reasons_means @ total) (c : Bigint.t option) : {u_ : unit | Plain_small.dry_reasons c === ([ { Plain.given_out = [ 110Z ]; holds_ = Plain.maybe_out
    0Z c 10_000Z } ])} = Plain_small.dry_reasons_def c
let (small_enough_means @ total) (x : Plain_small.square_of_tangent) (d : Bigint.t) : {u_ : unit | Plain_small.small_enough x d === (let v = 2Z * d - 1Z in
    v * v * x.Small_spec.under <= 4_000_000_000_000Z * x.Small_spec.over_)} = Plain_small.small_enough_def x d
let (put_together_means @ total) (x : Plain_small.square_of_tangent) (power : Bigint.t) (d : Bigint.t) : {u_ : unit | Plain_small.put_together x power d ===
    (if power <= 0Z then d else Plain_small.put_together x (power / 2Z) (if Plain_small.small_enough x (d + power) then d + power else d))} =
    Plain_small.put_together_def x power d
let (slope_said_means @ total) (x : Plain_small.square_of_tangent option) : {u_ : unit | Plain_small.slope_said x === (Plain.maybe_said (match x with None
    -> None | Some x -> Some (Plain_small.put_together x 8_589_934_592Z 0Z)))} = Plain_small.slope_said_def x
let (divides_both_means @ total) (k : Bigint.t) (a : Bigint.t) (b : Bigint.t) : {u_ : unit | Plain_small.divides_both k a b === (a mod k = 0Z && b mod k =
    0Z)} = Plain_small.divides_both_def k a b
let (largest_common_means @ total) (a : Bigint.t) (b : Bigint.t) (k : Bigint.t) : {u_ : unit | Plain_small.largest_common a b k === (if k <= 1Z then 1Z else
    if Plain_small.divides_both k a b then k else Plain_small.largest_common a b (k - 1Z))} = Plain_small.largest_common_def a b k
let (slope_out_means @ total) (x : Plain_small.square_of_tangent) : {u_ : unit | Plain_small.slope_out x === (let a = x.Small_spec.over_ in let b =
    x.Small_spec.under in a < 0Z || 242_000_000Z * b < a || 16_000_000_000_000_000_000_000_000Z < b / Plain_small.largest_common a b b)} =
    Plain_small.slope_out_def x
let (slope_reasons_means @ total) (x : Plain_small.square_of_tangent option) : {u_ : unit | Plain_small.slope_reasons x === ([ { Plain.given_out = [ 120Z ];
    holds_ = (match x with None -> false | Some x -> Plain_small.slope_out x) } ])} = Plain_small.slope_reasons_def x

(* {1 The rule once more: section 10} *)

let (before_comma_means @ total) (l : Bigint.t list) : {u_ : unit | Plain_profile.before_comma l === (match l with [] -> [] | c :: rest -> if c = 44Z then
    [] else c :: Plain_profile.before_comma rest)} = Plain_profile.before_comma_def l
let (behind_comma_means @ total) (l : Bigint.t list) : {u_ : unit | Plain_profile.behind_comma l === (match l with [] -> None | c :: rest -> if c = 44Z then
    Some rest else Plain_profile.behind_comma rest)} = Plain_profile.behind_comma_def l
let (cut_up_means @ total) (n : Bigint.t) (l : Bigint.t list) : {u_ : unit | Plain_profile.cut_up n l === (Plain_profile.before_comma l :: (if n <= 0Z then
    [] else match Plain_profile.behind_comma l with None -> [] | Some rest -> Plain_profile.cut_up (n - 1Z) rest))} = Plain_profile.cut_up_def n l
let (all_pieces_means @ total) (l : Bigint.t list) : {u_ : unit | Plain_profile.all_pieces l === (Plain_profile.cut_up (Plain.amount l) l)} =
    Plain_profile.all_pieces_def l
let (skip_blanks_means @ total) (l : Bigint.t list) : {u_ : unit | Plain_profile.skip_blanks l === (match l with [] -> [] | c :: rest -> if c <> 32Z then l
    else Plain_profile.skip_blanks rest)} = Plain_profile.skip_blanks_def l
let (turned_onto_means @ total) (l : Bigint.t list) (behind : Bigint.t list) : {u_ : unit | Plain_profile.turned_onto l behind === (match l with [] ->
    behind | c :: rest -> Plain_profile.turned_onto rest (c :: behind))} = Plain_profile.turned_onto_def l behind
let (turned_round_means @ total) (l : Bigint.t list) : {u_ : unit | Plain_profile.turned_round l === (Plain_profile.turned_onto l [])} =
    Plain_profile.turned_round_def l
let (back_trimmed_means @ total) (l : Bigint.t list) : {u_ : unit | Plain_profile.back_trimmed l === (Plain_profile.turned_round (Plain_profile.skip_blanks
    (Plain_profile.turned_round l)))} = Plain_profile.back_trimmed_def l
let (trimmed_means @ total) (l : Bigint.t list) : {u_ : unit | Plain_profile.trimmed l === (Plain_profile.back_trimmed (Plain_profile.skip_blanks l))} =
    Plain_profile.trimmed_def l
let (is_figure__means @ total) (c : Bigint.t) : {u_ : unit | Plain_profile.is_figure_ c === (Plain.one_of c [ 48Z; 49Z; 50Z; 51Z; 52Z; 53Z; 54Z; 55Z; 56Z;
    57Z ])} = Plain_profile.is_figure__def c
let (figures_only_means @ total) (l : Bigint.t list) : {u_ : unit | Plain_profile.figures_only l === (match l with [] -> true | c :: rest ->
    Plain_profile.figures_only rest && Plain_profile.is_figure_ c)} = Plain_profile.figures_only_def l
let (ten_to_means @ total) (n : Bigint.t) : {u_ : unit | Plain_profile.ten_to n === (if n <= 0Z then 1Z else Plain_profile.ten_to (n - 1Z) * 10Z)} =
    Plain_profile.ten_to_def n
let (by_place_means @ total) (l : Bigint.t list) : {u_ : unit | Plain_profile.by_place l === (match l with [] -> 0Z | c :: rest -> (c - 48Z) *
    Plain_profile.ten_to (Plain.amount rest) + Plain_profile.by_place rest)} = Plain_profile.by_place_def l
let (before_the_point_means @ total) (l : Bigint.t list) : {u_ : unit | Plain_profile.before_the_point l === (match l with [] -> [] | c :: rest -> if c =
    46Z then [] else c :: Plain_profile.before_the_point rest)} = Plain_profile.before_the_point_def l
let (behind_the_point_means @ total) (l : Bigint.t list) : {u_ : unit | Plain_profile.behind_the_point l === (match l with [] -> None | c :: rest -> if c =
    46Z then Some rest else Plain_profile.behind_the_point rest)} = Plain_profile.behind_the_point_def l
let (without_sign_means @ total) (l : Bigint.t list) : {u_ : unit | Plain_profile.without_sign l === (let a = Plain_profile.before_the_point l in if
    Plain.amount a = 0Z || not (Plain_profile.figures_only a) then None else match Plain_profile.behind_the_point l with | None -> Some
    (Plain_profile.by_place a * 1_000_000Z) | Some b -> if Plain.out 1Z (Plain.amount b) 6Z || not (Plain_profile.figures_only b) then None else Some
    (Plain_profile.by_place a * 1_000_000Z + Plain_profile.by_place b * Plain_profile.ten_to (6Z - Plain.amount b)))} = Plain_profile.without_sign_def l
let (minus_of_means @ total) (v : Bigint.t option) : {u_ : unit | Plain_profile.minus_of v === (match v with None -> None | Some v -> Some (-1Z * v))} =
    Plain_profile.minus_of_def v
let (begins_with_means @ total) (c : Bigint.t) (l : Bigint.t list) : {u_ : unit | Plain_profile.begins_with c l === (match l with [] -> false | d :: _ -> c
    = d)} = Plain_profile.begins_with_def c l
let (behind_first_means @ total) (l : Bigint.t list) : {u_ : unit | Plain_profile.behind_first l === (match l with [] -> [] | _ :: rest -> rest)} =
    Plain_profile.behind_first_def l
let (number_said_means @ total) (l : Bigint.t list) : {u_ : unit | Plain_profile.number_said l === (if Plain_profile.begins_with 45Z l then
    Plain_profile.minus_of (Plain_profile.without_sign (Plain_profile.behind_first l)) else Plain_profile.without_sign l)} = Plain_profile.number_said_def l
let (to_minus_means @ total) (l : Bigint.t list) : {u_ : unit | Plain_profile.to_minus l === (match l with [] -> [] | c :: rest -> if c = 45Z then [] else c
    :: Plain_profile.to_minus rest)} = Plain_profile.to_minus_def l
let (past_minus_means @ total) (l : Bigint.t list) : {u_ : unit | Plain_profile.past_minus l === (match l with [] -> None | c :: rest -> if c = 45Z then
    Some rest else Plain_profile.past_minus rest)} = Plain_profile.past_minus_def l
let (left_of_it_means @ total) (l : Bigint.t list) : {u_ : unit | Plain_profile.left_of_it l === (match l with [] -> [] | c :: rest -> if
    Plain_profile.is_figure_ c then c :: Plain_profile.to_minus rest else c :: Plain_profile.left_of_it rest)} = Plain_profile.left_of_it_def l
let (right_of_it_means @ total) (l : Bigint.t list) : {u_ : unit | Plain_profile.right_of_it l === (match l with [] -> None | c :: rest -> if
    Plain_profile.is_figure_ c then Plain_profile.past_minus rest else Plain_profile.right_of_it rest)} = Plain_profile.right_of_it_def l
let (range_said_means @ total) (piece : Bigint.t list) : {u_ : unit | Plain_profile.range_said piece === (let l = Plain_profile.trimmed piece in if
    Plain_profile.begins_with 60Z l then (match Plain_profile.number_said (Plain_profile.skip_blanks (Plain_profile.behind_first l)) with None ->
    Profile_spec.Unread | Some a -> Profile_spec.Below a) else if Plain_profile.begins_with 62Z l then (match Plain_profile.number_said
    (Plain_profile.skip_blanks (Plain_profile.behind_first l)) with None -> Profile_spec.Unread | Some a -> Profile_spec.From a) else match
    Plain_profile.right_of_it l with | None -> (match Plain_profile.number_said l with None -> Profile_spec.Unread | Some a -> Profile_spec.Alone a) | Some
    b -> (match Plain_profile.number_said (Plain_profile.back_trimmed (Plain_profile.left_of_it l)), Plain_profile.number_said (Plain_profile.skip_blanks b)
    with | Some a, Some b -> Profile_spec.Span (a, b) | _ -> Profile_spec.Unread))} = Plain_profile.range_said_def piece
let (ranges_said_means @ total) (l : Bigint.t list list) : {u_ : unit | Plain_profile.ranges_said l === (match l with [] -> [] | p :: rest ->
    Plain_profile.range_said p :: Plain_profile.ranges_said rest)} = Plain_profile.ranges_said_def l
let (too_far_means @ total) (v : Bigint.t) : {u_ : unit | Plain_profile.too_far v === (Plain.out (-1_000_000_000_000_000Z) v 1_000_000_000_000_000Z)} =
    Plain_profile.too_far_def v
let (fault_said_means @ total) (f : Plain_profile.span_said) : {u_ : unit | Plain_profile.fault_said f === (match f with | Profile_spec.Unread -> 1Z |
    Profile_spec.Below a -> if Plain_profile.too_far a then 2Z else 0Z | Profile_spec.From a -> if Plain_profile.too_far a then 2Z else 0Z |
    Profile_spec.Alone a -> if Plain_profile.too_far a then 2Z else 3Z | Profile_spec.Span (a, b) -> if Plain_profile.too_far a then 2Z else if
    Plain_profile.too_far b then 2Z else if a < b then 0Z else 4Z)} = Plain_profile.fault_said_def f
let (sound_ones_means @ total) (l : Plain_profile.span_said list) : {u_ : unit | Plain_profile.sound_ones l === (match l with [] -> 0Z | f :: rest -> if
    Plain_profile.fault_said f = 0Z then Plain_profile.sound_ones rest + 1Z else 0Z)} = Plain_profile.sound_ones_def l
let (fault_at_means @ total) (l : Plain_profile.span_said list) (i : Bigint.t) : {u_ : unit | Plain_profile.fault_at l i === (match l with [] -> 0Z | f ::
    rest -> if i = 1Z then Plain_profile.fault_said f else Plain_profile.fault_at rest (i - 1Z))} = Plain_profile.fault_at_def l i
let (profile_reasons_means @ total) (text : Bigint.t list) : {u_ : unit | Plain_profile.profile_reasons text === (let l = Plain_profile.ranges_said
    (Plain_profile.all_pieces text) in let place = Plain_profile.sound_ones l + 1Z in [ { Plain.given_out = [ 100Z ]; holds_ = 10_000Z < Plain.amount text
    }; { Plain.given_out = [ 100Z + Plain_profile.fault_at l place; place ]; holds_ = place <= Plain.amount l } ])} = Plain_profile.profile_reasons_def text
let (lower_limit_means @ total) (f : Plain_profile.span_said) : {u_ : unit | Plain_profile.lower_limit f === (match f with Profile_spec.From a |
    Profile_spec.Span (a, _) -> Some a | _ -> None)} = Plain_profile.lower_limit_def f
let (upper_limit_means @ total) (f : Plain_profile.span_said) : {u_ : unit | Plain_profile.upper_limit f === (match f with Profile_spec.Below b |
    Profile_spec.Span (_, b) -> Some b | _ -> None)} = Plain_profile.upper_limit_def f
let (is_range_means @ total) (f : Plain_profile.span_said) : {u_ : unit | Plain_profile.is_range f === (match f with Profile_spec.Alone _ |
    Profile_spec.Unread -> false | _ -> true)} = Plain_profile.is_range_def f
let (holds_value_means @ total) (f : Plain_profile.span_said) (x : Bigint.t) : {u_ : unit | Plain_profile.holds_value f x === (Plain_profile.is_range f &&
    (match Plain_profile.lower_limit f with None -> true | Some a -> not (x < a)) && (match Plain_profile.upper_limit f with None -> true | Some b -> not (b
    <= x)))} = Plain_profile.holds_value_def f x
let (some_holds_means @ total) (l : Plain_profile.span_said list) (x : Bigint.t) : {u_ : unit | Plain_profile.some_holds l x === (match l with [] -> false |
    f :: rest -> Plain_profile.some_holds rest x || Plain_profile.holds_value f x)} = Plain_profile.some_holds_def l x
let (is_change_means @ total) (l : Plain_profile.span_said list) (x : Bigint.t) : {u_ : unit | Plain_profile.is_change l x === (if Plain_profile.some_holds
    l x then not (Plain_profile.some_holds l (x - 1Z)) else Plain_profile.some_holds l (x - 1Z))} = Plain_profile.is_change_def l x
let (better_means @ total) (l : Plain_profile.span_said list) (past : Bigint.t option) (v : Bigint.t option) (best : Bigint.t option) : {u_ : unit |
    Plain_profile.better l past v best === (match v with | None -> best | Some v -> if Plain_profile.is_change l v && (match past with None -> true | Some p
    -> p < v) then (match best with None -> Some v | Some b -> if v < b then Some v else best) else best)} = Plain_profile.better_def l past v best
let (next_change_means @ total) (all : Plain_profile.span_said list) (past : Bigint.t option) (l : Plain_profile.span_said list) : {u_ : unit |
    Plain_profile.next_change all past l === (match l with [] -> None | f :: rest -> Plain_profile.better all past (Plain_profile.lower_limit f)
    (Plain_profile.better all past (Plain_profile.upper_limit f) (Plain_profile.next_change all past rest)))} = Plain_profile.next_change_def all past l
let (cuts_behind_means @ total) (l : Plain_profile.span_said list) (past : Bigint.t option) (n : Bigint.t) : {u_ : unit | Plain_profile.cuts_behind l past n
    === (if n <= 0Z then [] else match Plain_profile.next_change l past l with None -> [] | Some c -> c :: Plain_profile.cuts_behind l (Some c) (n - 1Z))} =
    Plain_profile.cuts_behind_def l past n
let (cuts_said_means @ total) (l : Plain_profile.span_said list) : {u_ : unit | Plain_profile.cuts_said l === (Plain_profile.cuts_behind l None (2Z *
    Plain.amount l))} = Plain_profile.cuts_said_def l
let (labels_from_means @ total) (l : Plain_profile.span_said list) (cuts : Bigint.t list) : {u_ : unit | Plain_profile.labels_from l cuts === (match cuts
    with [] -> [] | c :: rest -> Plain.yes (Plain_profile.some_holds l c) :: Plain_profile.labels_from l rest)} = Plain_profile.labels_from_def l cuts
let (profile_said_means @ total) (text : Bigint.t list) : {u_ : unit | Plain_profile.profile_said text === (let l = Plain_profile.ranges_said
    (Plain_profile.all_pieces text) in let cuts = Plain_profile.cuts_said l in let first = match cuts with [] -> Plain_profile.some_holds l 0Z | c :: _ ->
    Plain_profile.some_holds l (c - 1Z) in Plain.follow (Plain.counted cuts) (Plain.yes first :: Plain_profile.labels_from l cuts))} =
    Plain_profile.profile_said_def text

(* {1 The rule once more: section 4} *)

let (no_difference_means @ total) (a : Plain_join.words) (b : Plain_join.words) : {u_ : unit | Plain_join.no_difference a b === (match a, b with c :: a, d
    :: b -> Plain_join.no_difference a b && c = d | _ -> true)} = Plain_join.no_difference_def a b
let (alike_means @ total) (a : Plain_join.words) (b : Plain_join.words) : {u_ : unit | Plain_join.alike a b === (Plain.amount a = Plain.amount b &&
    Plain_join.no_difference a b)} = Plain_join.alike_def a b
let (among_means @ total) (n : Plain_join.words) (l : Plain_join.words list) : {u_ : unit | Plain_join.among n l === (match l with [] -> false | m :: rest
    -> Plain_join.among n rest || Plain_join.alike m n)} = Plain_join.among_def n l
let (keys_match_means @ total) (a : Plain_join.words option) (b : Plain_join.words option) : {u_ : unit | Plain_join.keys_match a b === (match a with None
    -> false | Some a -> (match b with None -> false | Some b -> Plain_join.alike a b))} = Plain_join.keys_match_def a b
let (lines_with_means @ total) (key : Plain_join.words option) (l : Plain_join.line_in list) : {u_ : unit | Plain_join.lines_with key l === (match l with []
    -> [] | x :: rest -> let later = Plain_join.lines_with key rest in if Plain_join.keys_match x.Join_spec.key key then x :: later else later)} =
    Plain_join.lines_with_def key l
let (begun_means @ total) (columns : Plain_join.words list) (l : Plain_join.line_in list) : {u_ : unit | Plain_join.begun columns l === (match l with [] ->
    [] | x :: rest -> { Join_spec.of_key = x.Join_spec.key; gifts = [ { Join_spec.names = columns; given = x.Join_spec.values } ] } :: Plain_join.begun
    columns rest)} = Plain_join.begun_def columns l
let (with_held_means @ total) (l : Plain_join.held list) (g : Plain_join.held) : {u_ : unit | Plain_join.with_held l g === (match l with [] -> [ g ] | h ::
    rest -> h :: Plain_join.with_held rest g)} = Plain_join.with_held_def l g
let (one_for_each_means @ total) (r : Plain_join.line_so_far) (columns : Plain_join.words list) (l : Plain_join.line_in list) (more : Plain_join.line_so_far
    list) : {u_ : unit | Plain_join.one_for_each r columns l more === (match l with [] -> more | x :: rest -> { r with Join_spec.gifts =
    Plain_join.with_held r.Join_spec.gifts { Join_spec.names = columns; given = x.Join_spec.values } } :: Plain_join.one_for_each r columns rest more)} =
    Plain_join.one_for_each_def r columns l more
let (replaced_means @ total) (stays : bool) (t : Plain_join.table_in) (l : Plain_join.line_so_far list) : {u_ : unit | Plain_join.replaced stays t l ===
    (match l with | [] -> [] | r :: rest -> let later = Plain_join.replaced stays t rest in (match Plain_join.lines_with r.Join_spec.of_key
    t.Join_spec.lines with [] -> if stays then r :: later else later | found -> Plain_join.one_for_each r t.Join_spec.columns found later))} =
    Plain_join.replaced_def stays t l
let (after_all_means @ total) (stays : bool) (l : Plain_join.line_so_far list) (tables : Plain_join.table_in option list) : {u_ : unit |
    Plain_join.after_all stays l tables === (match tables with [] -> l | x :: rest -> Plain_join.after_all stays (match x with None -> l | Some t ->
    Plain_join.replaced stays t l) rest)} = Plain_join.after_all_def stays l tables
let (lines_after_means @ total) (stays : bool) (first : Plain_join.table_in) (tables : Plain_join.table_in option list) : {u_ : unit |
    Plain_join.lines_after stays first tables === (Plain_join.after_all stays (Plain_join.begun first.Join_spec.columns first.Join_spec.lines) tables)} =
    Plain_join.lines_after_def stays first tables
let (names_and_means @ total) (a : Plain_join.words list) (b : Plain_join.words list) : {u_ : unit | Plain_join.names_and a b === (match a with [] -> b | n
    :: rest -> n :: Plain_join.names_and rest b)} = Plain_join.names_and_def a b
let (not_there_means @ total) (l : Plain_join.words list) (more : Plain_join.words list) : {u_ : unit | Plain_join.not_there l more === (match more with []
    -> [] | n :: rest -> if Plain_join.among n l then Plain_join.not_there l rest else n :: Plain_join.not_there l rest)} = Plain_join.not_there_def l more
let (columns_after_means @ total) (l : Plain_join.words list) (tables : Plain_join.table_in option list) : {u_ : unit | Plain_join.columns_after l tables
    === (match tables with [] -> l | x :: rest -> Plain_join.columns_after (match x with None -> l | Some t -> Plain_join.names_and l (Plain_join.not_there
    l t.Join_spec.columns)) rest)} = Plain_join.columns_after_def l tables
let (place_of_means @ total) (n : Plain_join.words) (l : Plain_join.words list) : {u_ : unit | Plain_join.place_of n l === (match l with [] -> 0Z | m ::
    rest -> if Plain_join.alike m n then 1Z else let k = Plain_join.place_of n rest in if k = 0Z then 0Z else k + 1Z)} = Plain_join.place_of_def n l
let (value_at_means @ total) (k : Bigint.t) (l : Plain_join.words option list) : {u_ : unit | Plain_join.value_at k l === (match l with [] -> None | v ::
    rest -> if k = 1Z then v else Plain_join.value_at (k - 1Z) rest)} = Plain_join.value_at_def k l
let (known_values_means @ total) (n : Plain_join.words) (l : Plain_join.held list) : {u_ : unit | Plain_join.known_values n l === (match l with | [] -> [] |
    g :: rest -> let k = Plain_join.place_of n g.Join_spec.names in let later = Plain_join.known_values n rest in if k = 0Z then later else match
    Plain_join.value_at k g.Join_spec.given with None -> later | Some v -> v :: later)} = Plain_join.known_values_def n l
let (first_of_all_means @ total) (l : Plain_join.words list) : {u_ : unit | Plain_join.first_of_all l === (match l with [] -> None | v :: _ -> Some v)} =
    Plain_join.first_of_all_def l
let (last_one_means @ total) (l : Plain_join.words list) : {u_ : unit | Plain_join.last_one l === (match l with [] -> None | v :: rest -> (match
    Plain_join.last_one rest with None -> Some v | w -> w))} = Plain_join.last_one_def l
let (one_unlike_means @ total) (v : Plain_join.words) (l : Plain_join.words list) : {u_ : unit | Plain_join.one_unlike v l === (match l with [] -> false | w
    :: rest -> Plain_join.one_unlike v rest || not (Plain_join.alike w v))} = Plain_join.one_unlike_def v l
let (two_differ_means @ total) (l : Plain_join.words list) : {u_ : unit | Plain_join.two_differ l === (match l with [] -> false | v :: rest ->
    Plain_join.one_unlike v rest || Plain_join.two_differ rest)} = Plain_join.two_differ_def l
let (text_said_means @ total) (n : Plain_join.words) : {u_ : unit | Plain_join.text_said n === (Plain.counted n)} = Plain_join.text_said_def n
let (texts_said_means @ total) (l : Plain_join.words list) : {u_ : unit | Plain_join.texts_said l === (match l with [] -> [] | n :: rest -> Plain.follow
    (Plain_join.text_said n) (Plain_join.texts_said rest))} = Plain_join.texts_said_def l
let (name_said_means @ total) (n : Plain_join.words option) : {u_ : unit | Plain_join.name_said n === (match n with None -> [ -1Z ] | Some n ->
    Plain_join.text_said n)} = Plain_join.name_said_def n
let (cells_said_means @ total) (latest : bool) (columns : Plain_join.words list) (l : Plain_join.held list) : {u_ : unit | Plain_join.cells_said latest
    columns l === (match columns with [] -> [] | n :: rest -> let known = Plain_join.known_values n l in Plain.follow (Plain_join.name_said (if latest then
    Plain_join.last_one known else Plain_join.first_of_all known)) (Plain_join.cells_said latest rest l))} = Plain_join.cells_said_def latest columns l
let (doubtful_means @ total) (columns : Plain_join.words list) (l : Plain_join.held list) : {u_ : unit | Plain_join.doubtful columns l === (match columns
    with [] -> [] | n :: rest -> let later = Plain_join.doubtful rest l in if Plain_join.two_differ (Plain_join.known_values n l) then n :: later else
    later)} = Plain_join.doubtful_def columns l
let (row_said_means @ total) (latest : bool) (columns : Plain_join.words list) (r : Plain_join.line_so_far) : {u_ : unit | Plain_join.row_said latest
    columns r === (let d = Plain_join.doubtful columns r.Join_spec.gifts in Plain.follow (Plain_join.name_said r.Join_spec.of_key) (Plain.follow
    (Plain_join.cells_said latest columns r.Join_spec.gifts) (Plain.amount d :: Plain_join.texts_said d)))} = Plain_join.row_said_def latest columns r
let (rows_said_means @ total) (latest : bool) (columns : Plain_join.words list) (l : Plain_join.line_so_far list) : {u_ : unit | Plain_join.rows_said latest
    columns l === (match l with [] -> [] | r :: rest -> Plain.follow (Plain_join.row_said latest columns r) (Plain_join.rows_said latest columns rest))} =
    Plain_join.rows_said_def latest columns l
let (raised_means @ total) (l : Bigint.t list) : {u_ : unit | Plain_join.raised l === (match l with [] -> [] | v :: rest -> (v + 1Z) :: Plain_join.raised
    rest)} = Plain_join.raised_def l
let (absent_ones_means @ total) (tables : Plain_join.table_in option list) : {u_ : unit | Plain_join.absent_ones tables === (match tables with [] -> [] | x
    :: rest -> let later = Plain_join.raised (Plain_join.absent_ones rest) in (match x with None -> 1Z :: later | Some _ -> later))} =
    Plain_join.absent_ones_def tables
let (join_said_means @ total) (stays : bool) (latest : bool) (first : Plain_join.table_in) (tables : Plain_join.table_in option list) : {u_ : unit |
    Plain_join.join_said stays latest first tables === (let columns = Plain_join.columns_after first.Join_spec.columns tables in let rows =
    Plain_join.lines_after stays first tables in Plain.follow (Plain.amount columns :: Plain_join.texts_said columns) (Plain.follow (Plain.amount rows ::
    Plain_join.rows_said latest columns rows) (Plain.counted (Plain_join.absent_ones tables))))} = Plain_join.join_said_def stays latest first tables
let (is_long_means @ total) (t : Plain_join.table_in) : {u_ : unit | Plain_join.is_long t === (1_000Z < Plain.amount t.Join_spec.columns || 1_000_000Z <
    Plain.amount t.Join_spec.lines)} = Plain_join.is_long_def t
let (one_long_means @ total) (l : Plain_join.table_in option list) : {u_ : unit | Plain_join.one_long l === (match l with [] -> false | x :: rest ->
    Plain_join.one_long rest || (match x with None -> false | Some t -> Plain_join.is_long t))} = Plain_join.one_long_def l
let (name_twice_means @ total) (l : Plain_join.words list) : {u_ : unit | Plain_join.name_twice l === (match l with [] -> false | n :: rest ->
    Plain_join.name_twice rest || Plain_join.among n rest)} = Plain_join.name_twice_def l
let (one_name_twice_means @ total) (l : Plain_join.table_in option list) : {u_ : unit | Plain_join.one_name_twice l === (match l with [] -> false | x ::
    rest -> Plain_join.one_name_twice rest || (match x with None -> false | Some t -> Plain_join.name_twice t.Join_spec.columns))} =
    Plain_join.one_name_twice_def l
let (one_unfilled_means @ total) (n : Bigint.t) (l : Plain_join.line_in list) : {u_ : unit | Plain_join.one_unfilled n l === (match l with [] -> false | x
    :: rest -> Plain_join.one_unfilled n rest || Plain.amount x.Join_spec.values <> n)} = Plain_join.one_unfilled_def n l
let (one_has_unfilled_means @ total) (l : Plain_join.table_in option list) : {u_ : unit | Plain_join.one_has_unfilled l === (match l with [] -> false | x ::
    rest -> Plain_join.one_has_unfilled rest || (match x with None -> false | Some t -> Plain_join.one_unfilled (Plain.amount t.Join_spec.columns)
    t.Join_spec.lines))} = Plain_join.one_has_unfilled_def l
let (one_repeated_means @ total) (all : Plain_join.line_in list) (l : Plain_join.line_in list) : {u_ : unit | Plain_join.one_repeated all l === (match l
    with [] -> false | x :: rest -> Plain_join.one_repeated all rest || 2Z <= Plain.amount (Plain_join.lines_with x.Join_spec.key all))} =
    Plain_join.one_repeated_def all l
let (place_repeated_means @ total) (l : Plain_join.table_in option list) : {u_ : unit | Plain_join.place_repeated l === (match l with | [] -> 0Z | x :: rest
    -> if (match x with None -> false | Some t -> Plain_join.one_repeated t.Join_spec.lines t.Join_spec.lines) then 1Z else let k =
    Plain_join.place_repeated rest in if k = 0Z then 0Z else k + 1Z)} = Plain_join.place_repeated_def l
let (first_ones_means @ total) (k : Bigint.t) (l : Plain_join.table_in option list) : {u_ : unit | Plain_join.first_ones k l === (if k <= 0Z then [] else
    match l with [] -> [] | x :: rest -> x :: Plain_join.first_ones (k - 1Z) rest)} = Plain_join.first_ones_def k l
let (is_there_means @ total) (k : Bigint.t) (l : Plain_join.table_in option list) : {u_ : unit | Plain_join.is_there k l === (match l with [] -> false | x
    :: rest -> if k = 1Z then (match x with None -> false | Some _ -> true) else Plain_join.is_there (k - 1Z) rest)} = Plain_join.is_there_def k l
let (one_large_means @ total) (stays : bool) (first : Plain_join.table_in) (tables : Plain_join.table_in option list) (k : Bigint.t) : {u_ : unit |
    Plain_join.one_large stays first tables k === (if k <= 0Z then false else Plain_join.one_large stays first tables (k - 1Z) || (Plain_join.is_there k
    tables && 10_000_000Z < Plain.amount (Plain_join.lines_after stays first (Plain_join.first_ones k tables))))} = Plain_join.one_large_def stays first
    tables k
let (join_reasons_means @ total) (stays : bool) (once : bool) (first : Plain_join.table_in) (tables : Plain_join.table_in option list) : {u_ : unit |
    Plain_join.join_reasons stays once first tables === (let place = Plain_join.place_repeated tables in [ { Plain.given_out = [ 40Z ]; holds_ = 100Z <
    Plain.amount tables || Plain_join.is_long first || Plain_join.one_long tables }; { Plain.given_out = [ 41Z ]; holds_ = Plain_join.name_twice
    first.Join_spec.columns || Plain_join.one_name_twice tables }; { Plain.given_out = [ 42Z ]; holds_ = Plain_join.one_unfilled (Plain.amount
    first.Join_spec.columns) first.Join_spec.lines || Plain_join.one_has_unfilled tables }; { Plain.given_out = [ 43Z; place ]; holds_ = once && place <> 0Z
    }; { Plain.given_out = [ 44Z ]; holds_ = Plain_join.one_large stays first tables (Plain.amount tables) } ])} = Plain_join.join_reasons_def stays once
    first tables

(* {1 The rule once more: section 2} *)

let (is_passed_means @ total) (a : Plain_grid.spot) (b : Plain_grid.spot) (x : Bigint.t) (y : Bigint.t) : {u_ : unit | Plain_grid.is_passed a b x y === (let
    up = b.Outline_spec.y - a.Outline_spec.y in let there = a.Outline_spec.x * up + (y - a.Outline_spec.y) * (b.Outline_spec.x - a.Outline_spec.x) in
    (a.Outline_spec.y <= y && y < b.Outline_spec.y && x * up < there) || (b.Outline_spec.y <= y && y < a.Outline_spec.y && there < x * up))} =
    Plain_grid.is_passed_def a b x y
let (passed_from_means @ total) (first : Plain_grid.spot) (from : Plain_grid.spot) (later : Plain_grid.loop) (x : Bigint.t) (y : Bigint.t) : {u_ : unit |
    Plain_grid.passed_from first from later x y === (match later with [] -> Plain.yes (Plain_grid.is_passed from first x y) | c :: rest ->
    Plain_grid.passed_from first c rest x y + Plain.yes (Plain_grid.is_passed from c x y))} = Plain_grid.passed_from_def first from later x y
let (passed_of_means @ total) (r : Plain_grid.loop) (x : Bigint.t) (y : Bigint.t) : {u_ : unit | Plain_grid.passed_of r x y === (match r with [] -> 0Z | c
    :: rest -> Plain_grid.passed_from c c rest x y)} = Plain_grid.passed_of_def r x y
let (passed_of_part_means @ total) (p : Plain_grid.loop list) (x : Bigint.t) (y : Bigint.t) : {u_ : unit | Plain_grid.passed_of_part p x y === (match p with
    [] -> 0Z | r :: rest -> Plain_grid.passed_of_part rest x y + Plain_grid.passed_of r x y)} = Plain_grid.passed_of_part_def p x y
let (is_inside_means @ total) (o : Plain_grid.region) (x : Bigint.t) (y : Bigint.t) : {u_ : unit | Plain_grid.is_inside o x y === (match o with [] -> false
    | p :: rest -> Plain_grid.is_inside rest x y || Plain_grid.passed_of_part p x y mod 2Z = 1Z)} = Plain_grid.is_inside_def o x y
let (first_loops_means @ total) (n : Bigint.t) (p : Plain_grid.loop list) : {u_ : unit | Plain_grid.first_loops n p === (if n <= 0Z then [] else match p
    with [] -> [] | r :: rest -> r :: Plain_grid.first_loops (n - 1Z) rest)} = Plain_grid.first_loops_def n p
let (outer_loops_means @ total) (o : Plain_grid.region) : {u_ : unit | Plain_grid.outer_loops o === (match o with [] -> [] | p :: rest ->
    Plain_grid.first_loops 1Z p :: Plain_grid.outer_loops rest)} = Plain_grid.outer_loops_def o
let (alone_means @ total) (o : Plain_grid.region) : {u_ : unit | Plain_grid.alone o === (match o with [] -> [] | p :: rest -> [ p ] :: Plain_grid.alone
    rest)} = Plain_grid.alone_def o
let (shapes_said_means @ total) (apart : bool) (filled : bool) (o : Plain_grid.region) : {u_ : unit | Plain_grid.shapes_said apart filled o === (if apart
    then Plain_grid.alone (if filled then Plain_grid.outer_loops o else o) else [ (if filled then Plain_grid.outer_loops o else o) ])} =
    Plain_grid.shapes_said_def apart filled o
let (measured_means @ total) (d : Plain_grid.direction) (c : Plain_grid.spot) : {u_ : unit | Plain_grid.measured d c === (match d with Plain_grid.Eastward
    -> c.Outline_spec.x | Plain_grid.Northward -> c.Outline_spec.y)} = Plain_grid.measured_def d c
let (loop_numbers_means @ total) (d : Plain_grid.direction) (r : Plain_grid.loop) : {u_ : unit | Plain_grid.loop_numbers d r === (match r with [] -> [] | c
    :: rest -> Plain_grid.measured d c :: Plain_grid.loop_numbers d rest)} = Plain_grid.loop_numbers_def d r
let (part_numbers_means @ total) (d : Plain_grid.direction) (p : Plain_grid.loop list) : {u_ : unit | Plain_grid.part_numbers d p === (match p with [] -> []
    | r :: rest -> Plain.follow (Plain_grid.loop_numbers d r) (Plain_grid.part_numbers d rest))} = Plain_grid.part_numbers_def d p
let (region_numbers_means @ total) (d : Plain_grid.direction) (o : Plain_grid.region) : {u_ : unit | Plain_grid.region_numbers d o === (match o with [] ->
    [] | p :: rest -> Plain.follow (Plain_grid.part_numbers d p) (Plain_grid.region_numbers d rest))} = Plain_grid.region_numbers_def d o
let (smallest_means @ total) (v : Bigint.t) (l : Bigint.t list) : {u_ : unit | Plain_grid.smallest v l === (match l with [] -> v | w :: rest ->
    Plain_grid.smallest (if v <= w then v else w) rest)} = Plain_grid.smallest_def v l
let (largest_means @ total) (v : Bigint.t) (l : Bigint.t list) : {u_ : unit | Plain_grid.largest v l === (match l with [] -> v | w :: rest ->
    Plain_grid.largest (if w <= v then v else w) rest)} = Plain_grid.largest_def v l
let (extent_of_means @ total) (d : Plain_grid.direction) (o : Plain_grid.region) : {u_ : unit | Plain_grid.extent_of d o === (match
    Plain_grid.region_numbers d o with [] -> None | v :: rest -> Some { Plain_grid.from_ = Plain_grid.smallest v rest; upto_ = Plain_grid.largest v rest })}
    = Plain_grid.extent_of_def d o
let (squares_in_means @ total) (side : Bigint.t) (e : Plain_grid.extent) : {u_ : unit | Plain_grid.squares_in side e === ((e.upto_ - e.from_) / side + 1Z)}
    = Plain_grid.squares_in_def side e
let (rectangle_means @ total) (west : Bigint.t) (south : Bigint.t) (east : Bigint.t) (north : Bigint.t) : {u_ : unit | Plain_grid.rectangle west south east
    north === ([ [ [ { Outline_spec.x = west; y = south }; { Outline_spec.x = east; y = south }; { Outline_spec.x = east; y = north }; { Outline_spec.x =
    west; y = north } ] ] ])} = Plain_grid.rectangle_def west south east north
let (square_said_means @ total) (side : Bigint.t) (e : Plain_grid.extent) (n : Plain_grid.extent) (i : Bigint.t) (j : Bigint.t) : {u_ : unit |
    Plain_grid.square_said side e n i j === (let west = e.from_ + side * i in let south = n.from_ + side * j in Plain_grid.rectangle west south (west +
    side) (south + side))} = Plain_grid.square_said_def side e n i j
let (enough_means @ total) (side : Bigint.t) (least : Bigint.t) (a : Plain_grid.area) : {u_ : unit | Plain_grid.enough side least a === (0Z <= 1_000Z *
    a.Cell_spec.n - least * side * side * a.Cell_spec.d)} = Plain_grid.enough_def side least a
let (squares_from_means @ total) (o : Plain_grid.region) (side : Bigint.t) (least : Bigint.t) (e : Plain_grid.extent) (n : Plain_grid.extent) (k : Bigint.t)
    : {u_ : unit | Plain_grid.squares_from o side least e n k === (let rows = Plain_grid.squares_in side n in if Plain_grid.squares_in side e * rows <= k ||
    rows <= 0Z then [] else let i = k / rows in let j = k mod rows in let a = Cell_spec.shared_area o (Plain_grid.square_said side e n i j) in let later =
    Plain_grid.squares_from o side least e n (k + 1Z) in if Plain_grid.enough side least a then { Plain_grid.column = i; row_ = j; has_ = a } :: later else
    later)} = Plain_grid.squares_from_def o side least e n k
let (squares_said_means @ total) (side : Bigint.t) (l : Plain_grid.square_kept list) : {u_ : unit | Plain_grid.squares_said side l === (match l with [] ->
    [] | c :: rest -> c.column :: c.row_ :: Plain.rounded (c.has_.Cell_spec.n * 1_000_000Z) (c.has_.Cell_spec.d * side * side) :: Plain_grid.squares_said
    side rest)} = Plain_grid.squares_said_def side l
let (remains_means @ total) (a : Plain_grid.area) (l : Plain_grid.square_kept list) : {u_ : unit | Plain_grid.remains a l === (match l with | [] -> a | c ::
    rest -> Plain_grid.remains { Cell_spec.n = a.Cell_spec.n * c.has_.Cell_spec.d - c.has_.Cell_spec.n * a.Cell_spec.d; d = a.Cell_spec.d *
    c.has_.Cell_spec.d } rest)} = Plain_grid.remains_def a l
let (left_said_means @ total) (whole : Plain_grid.area) (l : Plain_grid.square_kept list) : {u_ : unit | Plain_grid.left_said whole l === (let r =
    Plain_grid.remains whole l in if whole.Cell_spec.n = 0Z then None else Some (Plain.rounded (r.Cell_spec.n * whole.Cell_spec.d * 1_000_000Z)
    (r.Cell_spec.d * whole.Cell_spec.n)))} = Plain_grid.left_said_def whole l
let (shape_said_means @ total) (side : Bigint.t) (least : Bigint.t) (o : Plain_grid.region) : {u_ : unit | Plain_grid.shape_said side least o === (match
    Plain_grid.extent_of Plain_grid.Eastward o, Plain_grid.extent_of Plain_grid.Northward o with | Some e, Some n -> let l = Plain_grid.squares_from o side
    least e n 0Z in Plain.amount l :: Plain.follow (Plain_grid.squares_said side l) (Plain.maybe_said (Plain_grid.left_said (Cell_spec.shared_area o
    (Plain_grid.rectangle e.from_ n.from_ e.upto_ n.upto_)) l)) | _ -> 0Z :: Plain.maybe_said None)} = Plain_grid.shape_said_def side least o
let (all_said_means @ total) (side : Bigint.t) (least : Bigint.t) (l : Plain_grid.region list) : {u_ : unit | Plain_grid.all_said side least l === (match l
    with [] -> [] | o :: rest -> Plain.follow (Plain_grid.shape_said side least o) (Plain_grid.all_said side least rest))} = Plain_grid.all_said_def side
    least l
let (grid_said_means @ total) (apart : bool) (filled : bool) (side : Bigint.t) (least : Bigint.t) (o : Plain_grid.region) : {u_ : unit |
    Plain_grid.grid_said apart filled side least o === (let l = Plain_grid.shapes_said apart filled o in Plain.amount l :: Plain_grid.all_said side least
    l)} = Plain_grid.grid_said_def apart filled side least o
let (things_in_part_means @ total) (p : Plain_grid.loop list) : {u_ : unit | Plain_grid.things_in_part p === (match p with [] -> 0Z | r :: rest ->
    Plain_grid.things_in_part rest + Plain.amount r + 1Z)} = Plain_grid.things_in_part_def p
let (things_in_means @ total) (o : Plain_grid.region) : {u_ : unit | Plain_grid.things_in o === (match o with [] -> 1Z | p :: rest -> Plain_grid.things_in
    rest + Plain_grid.things_in_part p + 1Z)} = Plain_grid.things_in_def o
let (squares_of_means @ total) (side : Bigint.t) (o : Plain_grid.region) : {u_ : unit | Plain_grid.squares_of side o === (match Plain_grid.extent_of
    Plain_grid.Eastward o, Plain_grid.extent_of Plain_grid.Northward o with Some e, Some n -> Plain_grid.squares_in side e * Plain_grid.squares_in side n |
    _ -> 0Z)} = Plain_grid.squares_of_def side o
let (squares_of_all_means @ total) (side : Bigint.t) (l : Plain_grid.region list) : {u_ : unit | Plain_grid.squares_of_all side l === (match l with [] -> 0Z
    | o :: rest -> Plain_grid.squares_of_all side rest + Plain_grid.squares_of side o)} = Plain_grid.squares_of_all_def side l
let (grid_reasons_means @ total) (apart : bool) (filled : bool) (side : Bigint.t) (least : Bigint.t) (o : Plain_grid.region) : {u_ : unit |
    Plain_grid.grid_reasons apart filled side least o === ([ { Plain.given_out = [ 20Z ]; holds_ = 100_000_000Z < Plain_grid.things_in o }; {
    Plain.given_out = [ 21Z ]; holds_ = Plain.out 1Z side 1_000_000_000_000_000Z }; { Plain.given_out = [ 22Z ]; holds_ = Plain.out 1Z least 1_000Z }; {
    Plain.given_out = [ 23Z ]; holds_ = Plain.some_out (-180_000_000_000_000_000Z) 180_000_000_000_000_000Z (Plain_grid.region_numbers Plain_grid.Eastward
    o) || Plain.some_out (-60_000_000_000_000_000Z) 60_000_000_000_000_000Z (Plain_grid.region_numbers Plain_grid.Northward o) }; { Plain.given_out = [ 24Z
    ]; holds_ = 10_000_000Z < Plain_grid.squares_of_all side (Plain_grid.shapes_said apart filled o) } ])} = Plain_grid.grid_reasons_def apart filled side
    least o

(* {1 The rule once more: a whole question} *)

let (reasons_means @ total) (q : Plain_said.asked_question) : {u_ : unit | Plain_said.reasons q === (match q with | Question_spec.Cells g ->
    Plain_grid.grid_reasons g.by_parts g.fill g.side g.least_part g.land_ | Question_spec.Crops (over, crops, cells) -> Plain_land.crops_reasons over crops
    cells | Question_spec.Tables j -> Plain_join.join_reasons j.outer j.refuse j.first_table j.others | Question_spec.Pixel (a, b, d, e) ->
    Plain_small.pixel_reasons a b d e | Question_spec.Years (_, _, years, pixels) -> Plain_years.years_reasons years pixels | Question_spec.Soil (wanted, l,
    m) -> Plain_land.soil_reasons wanted l m | Question_spec.Greenness g -> Plain_series.green_reasons g.first_day g.last_day g.drop g.dates |
    Question_spec.Fires (years, least, l) -> Plain_series.fires_reasons years least l | Question_spec.Profile text -> Plain_profile.profile_reasons text |
    Question_spec.Dry c -> Plain_small.dry_reasons c | Question_spec.Slope x -> Plain_small.slope_reasons x)} = Plain_said.reasons_def q
let (figures_means @ total) (q : Plain_said.asked_question) : {u_ : unit | Plain_said.figures q === (match q with | Question_spec.Cells g ->
    Plain_grid.grid_said g.by_parts g.fill g.side g.least_part g.land_ | Question_spec.Crops (over, crops, cells) -> Plain_land.crops_said over crops cells
    | Question_spec.Tables j -> Plain_join.join_said j.outer j.latest j.first_table j.others | Question_spec.Pixel (a, b, d, e) -> Plain_small.pixel_said a
    b d e | Question_spec.Years (skip, tie, _, pixels) -> Plain_years.years_said skip tie pixels | Question_spec.Soil (wanted, l, m) -> Plain_land.soil_said
    wanted l m | Question_spec.Greenness g -> Plain_series.green_said g.closed g.first_day g.last_day g.drop g.dates | Question_spec.Fires (years, least, l)
    -> Plain_series.fires_said years least l | Question_spec.Profile text -> Plain_profile.profile_said text | Question_spec.Dry c -> Plain_small.dry_said c
    | Question_spec.Slope x -> Plain_small.slope_said x)} = Plain_said.figures_def q
let (said_means @ total) (q : Plain_said.asked_question) : {u_ : unit | Plain_said.said q === (match Plain.first_reason (Plain_said.reasons q) with [] -> 0Z
    :: Plain_said.figures q | why -> why)} = Plain_said.said_def q

(* {1 What is given out} *)

let (said_for_means @ total) (v : Bigint.t list) : {u_ : unit | Said_laws.said_for v === (match Said_laws.question_in v with None -> [ 2Z ] | Some q ->
    Plain_said.said q)} = Said_laws.said_for_def v

(* {1 A line and all lines} *)

let (line_right_means @ total) (t : Text_spec.text) (out : Text_spec.text) : {u_ : unit | Whole_laws.line_right t out === (let v = Text_laws.values
    (Text_spec.cut t) in let a = Text_laws.values (Text_spec.cut (Text_laws.bare out)) in Text_laws.one_line out && Text_laws.is_cut t (Text_spec.cut t) &&
    Text_laws.is_cut (Text_laws.bare out) (Text_spec.cut (Text_laws.bare out)) && Text_laws.neat 0 out && not (Text_laws.some_bad (Text_spec.cut
    (Text_laws.bare out))) && (if Text_laws.some_bad (Text_spec.cut t) then a === [ 1Z ] else a === Said_laws.said_for v))} = Whole_laws.line_right_def t
    out
let (all_right_means @ total) (l : Text_spec.text list) (out : Text_spec.text list) : {u_ : unit | Whole_laws.all_right l out === (match l, out with [], []
    -> true | t :: l, o :: out -> Whole_laws.line_right t o && Whole_laws.all_right l out | _ -> false)} = Whole_laws.all_right_def l out

(* {1 Words of the laws} *)

let (on_way_means @ total) (k : Bigint.t) (n : Bigint.t) : {u_ : unit | Point_laws.on_way k n === (0Z <= k && k <= n && 0Z < n)} = ()
let (x_at_means @ total) (e : Outline_spec.edge) (k : Bigint.t) (n : Bigint.t) : {u_ : unit | Point_laws.x_at e k n === (n * e.a.x + k * (e.b.x - e.a.x))} =
    ()
let (y_at_means @ total) (e : Outline_spec.edge) (k : Bigint.t) (n : Bigint.t) : {u_ : unit | Point_laws.y_at e k n === (n * e.a.y + k * (e.b.y - e.a.y))} =
    ()
let (is_meeting_means @ total) (g : Outline_spec.edge) (e : Outline_spec.edge) (m : Parity_laws.meeting) : {u_ : unit | Parity_laws.is_meeting g e m ===
    (Point_laws.on_way m.on_g m.over && Point_laws.on_way m.on_e m.over && Point_laws.x_at g m.on_g m.over = Point_laws.x_at e m.on_e m.over &&
    Point_laws.y_at g m.on_g m.over = Point_laws.y_at e m.on_e m.over)} = Parity_laws.is_meeting_def g e m
let (same_edge_means @ total) (f : Outline_spec.edge) (e : Outline_spec.edge) : {u_ : unit | Parity_laws.same_edge f e === (f.a.x = e.a.x && f.a.y = e.a.y
    && f.b.x = e.b.x && f.b.y = e.b.y)} = ()
let (has_edge_means @ total) (l : Outline_spec.edge list) (e : Outline_spec.edge) : {u_ : unit | Parity_laws.has_edge l e === (match l with [] -> false | f
    :: rest -> Parity_laws.same_edge f e || Parity_laws.has_edge rest e)} = Parity_laws.has_edge_def l e
let (part_has_means @ total) (p : Outline_spec.part) (e : Outline_spec.edge) : {u_ : unit | Parity_laws.part_has p e === (match p with [] -> false | r ::
    rest -> Parity_laws.has_edge (Outline_spec.ring_edges r) e || Parity_laws.part_has rest e)} = Parity_laws.part_has_def p e
let (outline_has_means @ total) (o : Outline_spec.outline) (e : Outline_spec.edge) : {u_ : unit | Parity_laws.outline_has o e === (match o with [] -> false
    | p :: rest -> Parity_laws.part_has p e || Parity_laws.outline_has rest e)} = Parity_laws.outline_has_def o e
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
    i.below | Sort_laws.Is_from a -> Cell_spec.before a i | Sort_laws.Outside (a, b) -> Cell_spec.before i a || Cell_spec.before b i | Sort_laws.There (m,
    d, a, b) -> i.above = 0Z - (i.of_.cut * d + m * i.of_.lean) && i.below = i.of_.rise && Sort_laws.right_side i.of_ && Sort_laws.reaches i.of_ a b |
    Sort_laws.Calm (e, a, b) -> not (Sort_laws.cross_between e i.of_ a b) | Sort_laws.Calm_all (l, a, b) -> Sort_laws.calm_with i.of_ l a b | Sort_laws.West
    w -> Sort_laws.west_of_side i.of_ w | Sort_laws.Off w -> not (Sort_laws.on_line_of i.of_ w) | Sort_laws.Until b -> Cell_spec.before i b |
    Sort_laws.Is_below b -> not (Cell_spec.before b i) | Sort_laws.At_mid (m, d) -> i.above = 0Z - (i.of_.cut * d + m * i.of_.lean) && i.below = i.of_.rise
    && Sort_laws.right_side i.of_)} = Sort_laws.passes_def q i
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
    bottom top === (let first = { Cell_laws.go_east = 0Z; go_north = 1Z; to_ = bottom } in if 0Z < u && bottom < top then let next = if top < bottom + u
    then top else bottom + u in first :: Cell_laws.height_lines (Cell_laws.heights_of (Cell_spec.passing bottom next l) bottom next) (Cell_laws.strip_lines
    l u next top) else [ first ])} = Cell_laws.strip_lines_def l u bottom top
let (lines_between_means @ total) (l : Cell_spec.side list) (bottom : Bigint.t) (top : Bigint.t) : {u_ : unit | Cell_laws.lines_between l bottom top ===
    (Cell_laws.side_lines l (Cell_laws.strip_lines l (Cell_spec.strip_height (Cell_spec.passing bottom top l) bottom top) bottom top))} =
    Cell_laws.lines_between_def l bottom top
let (good_cell_means @ total) (c : Cell_spec.cell) : {u_ : unit | Good_laws.good_cell c === (let a = c.bottom in let b = c.top in let q = Sort_laws.At_mid
    (Cell_spec.mid_above a b, Cell_spec.mid_below a b) in 0Z < a.below && 0Z < b.below && Cell_spec.before a b && Sort_laws.passes q c.to_west &&
    Sort_laws.passes q c.to_east && Cell_spec.before c.to_east c.to_west)} = Good_laws.good_cell_def c
let (all_good_means @ total) (l : Cell_spec.cell list) : {u_ : unit | Good_laws.all_good l === (match l with [] -> true | c :: rest -> Good_laws.good_cell c
    && Good_laws.all_good rest)} = Good_laws.all_good_def l
let (sides_of_both_means @ total) (o : Held_laws.pair_of) : {u_ : unit | Held_laws.sides_of_both o === (Cell_spec.outline_sides 0Z 1Z o.one
    (Cell_spec.outline_sides (-1Z) (-1Z) o.two []))} = Held_laws.sides_of_both_def o
let (cell_at_means @ total) (l : Cell_spec.cell list) (i : Bigint.t) : {u_ : unit | Held_laws.cell_at l i === (match l with [] -> None | c :: rest -> if i =
    0Z then Some c else Held_laws.cell_at rest (i - 1Z))} = Held_laws.cell_at_def l i
let (lines_in_means @ total) (g : Held_laws.range) : {u_ : unit | Held_laws.lines_in g === (Cell_laws.lines_between (Held_laws.sides_of_both g.pair)
    g.bottom_of g.top_of)} = Held_laws.lines_in_def g
let (in_cell_means @ total) (l : Cell_spec.cell list) (i : Bigint.t) (w : Sort_laws.height_spot) : {u_ : unit | Area_laws.in_cell l i w === (match
    Held_laws.cell_at l i with None -> false | Some c -> Row_laws.strictly_in_cell c w)} = Area_laws.in_cell_def l i w
let (held_at_means @ total) (l : Cell_spec.cell list) (i : Bigint.t) : {u_ : unit | Area_laws.held_at l i === (match Held_laws.cell_at l i with None -> [] |
    Some c -> c.held)} = Area_laws.held_at_def l i
let (area_at_means @ total) (l : Cell_spec.cell list) (i : Bigint.t) : {u_ : unit | Area_laws.area_at l i === (match Held_laws.cell_at l i with None ->
    false | Some c -> Cell_spec.has_area c)} = Area_laws.area_at_def l i
let (range_of_both_means @ total) (o : Outline_spec.outline) (p : Outline_spec.outline) : {u_ : unit | Area_laws.range_of_both o p === (let pair = {
    Held_laws.one = o; two = p } in match Cell_spec.outline_sides 0Z 1Z o [], Cell_spec.outline_sides (-1Z) (-1Z) p [] with | e :: k, f :: l -> { pair;
    bottom_of = Outline_spec.most (Cell_spec.lowest e.low k) (Cell_spec.lowest f.low l); top_of = Outline_spec.least (Cell_spec.highest e.high k)
    (Cell_spec.highest f.high l) } | _ -> { pair; bottom_of = 0Z; top_of = 0Z })} = Area_laws.range_of_both_def o p
let (lines_of_both_means @ total) (o : Outline_spec.outline) (p : Outline_spec.outline) : {u_ : unit | Area_laws.lines_of_both o p === (Held_laws.lines_in
    (Area_laws.range_of_both o p))} = Area_laws.lines_of_both_def o p
let (both_at_means @ total) (l : Cell_spec.cell list) (i : Bigint.t) : {u_ : unit | Area_laws.both_at l i === (match Held_laws.cell_at l i with None ->
    false | Some c -> Cell_spec.in_both c)} = Area_laws.both_at_def l i
let (width_at_means @ total) (e : Cell_spec.side) (w : Cell_spec.side) (p : Bigint.t) (q : Bigint.t) : {u_ : unit | Area_laws.width_at e w p q === ((e.cut *
    q + p * e.lean) * w.rise - (w.cut * q + p * w.lean) * e.rise)} = Area_laws.width_at_def e w p q
let (growing_means @ total) (l : Bigint.t list) : {u_ : unit | Cuts_laws.growing l === (match l with [] -> true | v :: rest -> (match rest with [] -> true |
    w :: _ -> v < w) && Cuts_laws.growing rest)} = Cuts_laws.growing_def l
let (label_at_means @ total) (now : bool) (cuts : Bigint.t list) (x : Bigint.t) : {u_ : unit | Cuts_laws.label_at now cuts x === (match cuts with [] -> now
    | c :: rest -> if x < c then now else Cuts_laws.label_at (not now) rest x)} = Cuts_laws.label_at_def now cuts x
let (none_holds_means @ total) (l : Plain.reason list) : {u_ : unit | Word_laws.none_holds l === (match l with [] -> true | r :: rest -> not r.holds_ &&
    Word_laws.none_holds rest)} = Word_laws.none_holds_def l
let (reasons_and_means @ total) (a : Plain.reason list) (b : Plain.reason list) : {u_ : unit | Word_laws.reasons_and a b === (match a with [] -> b | r ::
    rest -> r :: Word_laws.reasons_and rest b)} = Word_laws.reasons_and_def a b
