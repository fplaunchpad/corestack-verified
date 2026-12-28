(* What the words of the contract in build.sh mean: for each word of the second statement, and for each word with which the contract speaks of what both
   statements share, the equation that says what it is, in full names. So the tables, the limits, the numbers of the reasons and their order stand here
   once more, and a word that is made to say less, or another thing, fails here. build.sh holds this text to a checksum. Nothing is opened, so no file of
   the proof can put something else in front of a name.

   Not here are [grid_of], [enters], [share], [length_of], [is_plain], [read] and [cut]: the contract says of each what it does. *)
let (at_means @ total) (b : Text_spec.characters) (i : int) : {this : unit | Text_spec.at b i === (match Vox_iarray.at b i with Some c ->
    Maps_spec.code_of c | None -> -1)} = Text_spec.at_def b i
let (append_means @ total) (a : Text_spec.text) (b : Text_spec.text) : {this : unit | Text_spec.append a b === (match a with [] -> b | c :: later -> c
    :: Text_spec.append later b)} = Text_spec.append_def a b
let (sort_of_means @ total) (c : int) : {this : unit | Text_laws.sort_of c === (match c with | 32 | 9 | 13 -> Between | 10 -> Feed | 45 -> Minus | 48
    -> Digit 0Z | 49 -> Digit 1Z | 50 -> Digit 2Z | 51 -> Digit 3Z | 52 -> Digit 4Z | 53 -> Digit 5Z | 54 -> Digit 6Z | 55 -> Digit 7Z | 56 -> Digit 8Z |
    57 -> Digit 9Z | _ -> Other)} = Text_laws.sort_of_def c
let (bytes_means @ total) (b : Text_spec.characters) (i : int) (stop : int) : {this : unit | Text_laws.bytes b i stop === (if i < 0 || i >= stop then
    [] else (match Vox_iarray.at b i with Some c -> Maps_spec.code_of c | None -> -1) :: Text_laws.bytes b (i + 1) stop)} = Text_laws.bytes_def b i stop
let (glued_means @ total) (l : Text_spec.text list) : {this : unit | Text_laws.glued l === (match l with [] -> [] | [ w ] -> w | w :: later ->
    Text_spec.append w (10 :: Text_laws.glued later))} = Text_laws.glued_def l
let (no_feed_means @ total) (w : Text_spec.text) : {this : unit | Text_laws.no_feed w === (match w with [] -> true | c :: later -> c <> 10 &&
    Text_laws.no_feed later)} = Text_laws.no_feed_def w
let (no_feeds_means @ total) (l : Text_spec.text list) : {this : unit | Text_laws.no_feeds l === (match l with [] -> true | w :: later ->
    Text_laws.no_feed w && Text_laws.no_feeds later)} = Text_laws.no_feeds_def l
let (stop_of_means @ total) (b : Text_spec.characters) : {this : unit | Text_laws.stop_of b === (let n : int = Iarray.length b in if 0 < n &&
    Text_spec.at b (n - 1) = 10 then n - 1 else n)} = Text_laws.stop_of_def b
let (cut_into_means @ total) (b : Text_spec.characters) (l : Text_spec.text list) : {this : unit | Text_laws.cut_into b l === (Text_laws.no_feeds l &&
    Text_laws.glued l === Text_laws.bytes b 0 (Text_laws.stop_of b) && (match l with [] -> Iarray.length b = 0 | _ -> 0 < Iarray.length b))} =
    Text_laws.cut_into_def b l
let (solid_means @ total) (w : Text_spec.text) : {this : unit | Text_laws.solid w === (match w with [] -> true | c :: later -> (match
    Text_laws.sort_of c with Between -> false | _ -> true) && Text_laws.solid later)} = Text_laws.solid_def w
let (after_means @ total) (t : Text_spec.text) (w : Text_spec.text) : {this : unit | Text_laws.after t w === (match w with [] -> Some t | c :: more ->
    (match t with [] -> None | d :: later -> if c = d then Text_laws.after later more else None))} = Text_laws.after_def t w
let (is_cut_means @ total) (t : Text_spec.text) (l : Text_spec.text list) : {this : unit | Text_laws.is_cut t l === (match l with | [] -> false | w ::
    more -> Text_laws.solid w && (match Text_laws.after t w with | None -> false | Some [] -> (match more with [] -> true | _ -> false) | Some (c ::
    later) -> (match Text_laws.sort_of c with Between -> true | _ -> false) && Text_laws.is_cut later more))} = Text_laws.is_cut_def t l
let (places_means @ total) (w : Text_spec.text) : {this : unit | Text_laws.places w === (match w with [] -> 1Z | _ :: later -> Bigint.mul
    (Text_laws.places later) 10Z)} = Text_laws.places_def w
let (value_means @ total) (w : Text_spec.text) : {this : unit | Text_laws.value w === (match w with | [] -> Some 0Z | c :: later -> (match
    Text_laws.sort_of c, Text_laws.value later with Digit d, Some v -> Some (Bigint.add v (Bigint.mul (Text_laws.places later) d)) | _ -> None))} =
    Text_laws.value_def w
let (stands_for_means @ total) (w : Text_spec.text) : {this : unit | Text_laws.stands_for w === (match w with | [] -> None | [ _ ] -> Text_laws.value
    w | c :: later -> (match Text_laws.sort_of c, Text_laws.value later with Minus, Some v -> Some (Bigint.neg v) | _ -> Text_laws.value w))} =
    Text_laws.stands_for_def w
let (some_bad_means @ total) (l : Text_spec.text list) : {this : unit | Text_laws.some_bad l === (match l with [] -> false | w :: later -> (match w
    with [] -> false | _ -> (match Text_laws.stands_for w with None -> true | Some _ -> false)) || Text_laws.some_bad later)} = Text_laws.some_bad_def l
let (values_means @ total) (l : Text_spec.text list) : {this : unit | Text_laws.values l === (match l with [] -> [] | w :: later -> (match
    Text_laws.stands_for w with Some v -> v :: Text_laws.values later | None -> Text_laws.values later))} = Text_laws.values_def l
let (neat_means @ total) (place : int) (t : Text_spec.text) : {this : unit | Text_laws.neat place t === (match t with | [ 10 ] -> 2 <= place | 32 ::
    rest -> 2 <= place && Text_laws.neat 0 rest | 45 :: rest -> place = 0 && Text_laws.neat 1 rest | 48 :: rest -> place <> 1 && place <> 3 &&
    Text_laws.neat (if place = 0 then 3 else 2) rest | (49 | 50 | 51 | 52 | 53 | 54 | 55 | 56 | 57) :: rest -> place <> 3 && Text_laws.neat 2 rest | _ ->
    false)} = Text_laws.neat_def place t
let (bare_means @ total) (t : Text_spec.text) : {this : unit | Text_laws.bare t === (match t with [] -> [] | c :: later -> (match later with [] -> []
    | _ -> c :: Text_laws.bare later))} = Text_laws.bare_def t
let (one_line_means @ total) (t : Text_spec.text) : {this : unit | Text_laws.one_line t === (match t with [] -> false | c :: later -> (match later
    with [] -> c = 10 | _ -> c <> 10 && Text_laws.one_line later))} = Text_laws.one_line_def t
let (line_right_means @ total) (t : Text_spec.text) (out : Text_spec.text) : {this : unit | Whole_laws.line_right t out === (let v = Text_laws.values
    (Text_spec.cut t) in let a = Text_laws.values (Text_spec.cut (Text_laws.bare out)) in Text_laws.one_line out && Text_laws.neat 0 out &&
    Text_laws.is_cut t (Text_spec.cut t) && Text_laws.is_cut (Text_laws.bare out) (Text_spec.cut (Text_laws.bare out)) && not (Text_laws.some_bad
    (Text_spec.cut (Text_laws.bare out))) && (if Text_laws.some_bad (Text_spec.cut t) then a === [ 1Z ] else match Question_spec.read v with None -> a ===
    [ 2Z ] | Some q -> Plain.says q a))} = Whole_laws.line_right_def t out
let (all_right_means @ total) (l : Text_spec.text list) (out : Text_spec.text list) : {this : unit | Whole_laws.all_right l out === (match l, out with
    [], [] -> true | t :: l, o :: out -> Whole_laws.line_right t o && Whole_laws.all_right l out | _ -> false)} = Whole_laws.all_right_def l out
let (octet_means @ total) (b : Text_spec.characters) (i : int) : {this : unit | Bytes_spec.octet b i === (let c = Text_spec.at b i in if 0 <= c && c
    <= 255 then c else 0)} = Bytes_spec.octet_def b i
let (four_means @ total) (b : Text_spec.characters) (i : int) : {this : unit | Bytes_spec.four b i === (Bytes_spec.octet b i + 256 * Bytes_spec.octet
    b (i + 1) + 65_536 * Bytes_spec.octet b (i + 2) + 16_777_216 * Bytes_spec.octet b (i + 3))} = Bytes_spec.four_def b i
let (upper_means @ total) (b : Text_spec.characters) (i : int) : {this : unit | Bytes_spec.upper b i === (let v = Bytes_spec.four b i in if v <
    2_147_483_648 then v else v - 4_294_967_296)} = Bytes_spec.upper_def b i
let (word_means @ total) (b : Text_spec.characters) (i : int) : {this : unit | Bytes_spec.word b i === (Bigint.add (Bigint.of_int (Bytes_spec.four b
    i)) (Bigint.mul 4_294_967_296Z (Bigint.of_int (Bytes_spec.upper b (i + 4)))))} = Bytes_spec.word_def b i
let (half_means @ total) (b : Text_spec.characters) (i : int) : {this : unit | Bytes_spec.half b i === (Bigint.add (Bigint.of_int (Bytes_spec.four b
    i)) (Bigint.mul 4_294_967_296Z (Bigint.of_int (Bytes_spec.four b (i + 4)))))} = Bytes_spec.half_def b i
let (wide_means @ total) (b : Text_spec.characters) (i : int) : {this : unit | Bytes_spec.wide b i === (Bigint.add (Bytes_spec.half b i) (Bigint.mul
    18_446_744_073_709_551_616Z (Bytes_spec.half b (i + 8))))} = Bytes_spec.wide_def b i
let (whole_means @ total) (v : Bigint.t) : {this : unit | Bytes_spec.whole v === (match Bigint.to_int_opt v with Some v -> v | None -> -1)} =
    Bytes_spec.whole_def v
let (is_missing_means @ total) (v : Bigint.t) : {this : unit | Bytes_spec.is_missing v === (Bigint.equal v (-1_000_000_000_000_000_000Z))} =
    Bytes_spec.is_missing_def v
let (is_own_means @ total) (b : Text_spec.characters) : {this : unit | Clart_spec.is_own b === (Bigint.equal (Bytes_spec.word b 8) 0Z)} =
    Clart_spec.is_own_def b
let (spot_means @ total) (i : int) : {this : unit | Clart_spec.spot i === (32 + 34 * i)} = Clart_spec.spot_def i
let (in_area_means @ total) (b : Text_spec.characters) (i : int) : {this : unit | Clart_spec.in_area b i === (Bytes_spec.octet b (Clart_spec.spot i) =
    1)} = Clart_spec.in_area_def b i
let (potential_means @ total) (b : Text_spec.characters) (i : int) : {this : unit | Clart_spec.potential b i === (Bytes_spec.octet b (Clart_spec.spot
    i + 1))} = Clart_spec.potential_def b i
let (upper_part_means @ total) (b : Text_spec.characters) (i : int) : {this : unit | Clart_spec.upper_part b i === (Bytes_spec.wide b (Clart_spec.spot
    i + 2))} = Clart_spec.upper_part_def b i
let (lower_part_means @ total) (b : Text_spec.characters) (i : int) : {this : unit | Clart_spec.lower_part b i === (Bytes_spec.wide b (Clart_spec.spot
    i + 18))} = Clart_spec.lower_part_def b i
(* From here on the signs of arithmetic are those of whole numbers without a bound. *)
let ( + ) = Bigint.( + )
let ( - ) = Bigint.( - )
let ( * ) = Bigint.( * )
let ( / ) = Bigint.( / )
let ( mod ) = Bigint.( mod )
let ( < ) = Bigint.( < )
let ( <= ) = Bigint.( <= )
let (length_means @ total) (l : Letters_spec.letters) : {this : unit | Letters_spec.length l === (match l with [] -> 0Z | _ :: rest -> 1Z +
    Letters_spec.length rest)} = Letters_spec.length_def l
let (how_many_means @ total) (l : Letters_spec.words list) : {this : unit | Yield_spec.how_many l === (match l with [] -> 0Z | _ :: rest -> 1Z +
    Yield_spec.how_many rest)} = Yield_spec.how_many_def l
let (aquifers_means @ total) (l : Rock_spec.aquifer list) : {this : unit | Rock_spec.aquifers l === (match l with [] -> 0Z | _ :: rest -> 1Z +
    Rock_spec.aquifers rest)} = Rock_spec.aquifers_def l
let (less_means @ total) (a : Fraction_spec.fraction) (b : Fraction_spec.fraction) : {this : unit | Fraction_spec.less a b === (let e : Bigint.t = a.d
    in let g : Bigint.t = b.d in a.n * g < b.n * e)} = Fraction_spec.less_def a b
let (fraction_whole_means @ total) (n : Bigint.t) : {this : unit | let it = Fraction_spec.whole n in let d : Bigint.t = it.d in it.n = n && d = 1Z} =
    Fraction_spec.whole_def n
let (last_means @ total) (from : Region_spec.point) (p : Region_spec.path) : {this : unit | Region_spec.last from p === (match p with [] -> from |
    next :: rest -> Region_spec.last next rest)} = Region_spec.last_def from p
let (path_edges_means @ total) (from : Region_spec.point) (p : Region_spec.path) (onto : Region_spec.edge list) : {this : unit |
    Region_spec.path_edges from p onto === (match p with [] -> onto | next :: rest -> { a = from; b = next } :: Region_spec.path_edges next rest onto)} =
    Region_spec.path_edges_def from p onto
let (ring_edges_means @ total) (p : Region_spec.path) (onto : Region_spec.edge list) : {this : unit | Region_spec.ring_edges p onto === (match p with
    [] -> onto | first :: rest -> { a = Region_spec.last first rest; b = first } :: Region_spec.path_edges first rest onto)} = Region_spec.ring_edges_def
    p onto
let (differ_means @ total) (a : bool) (b : bool) : {this : unit | Region_spec.differ a b === (if a then not b else b)} = ()
let (corners_means @ total) (p : Region_spec.path) : {this : unit | Region_spec.corners p === (match p with [] -> 0Z | _ :: rest -> 1Z +
    Region_spec.corners rest)} = Region_spec.corners_def p
let (size_of_part_means @ total) (p : Region_spec.part) : {this : unit | Region_spec.size_of_part p === (match p with [] -> 0Z | r :: rest -> 1Z +
    Region_spec.corners r + Region_spec.size_of_part rest)} = Region_spec.size_of_part_def p
let (size_of_region_means @ total) (r : Region_spec.region) : {this : unit | Region_spec.size_of_region r === (match r with [] -> 0Z | p :: rest -> 1Z
    + Region_spec.size_of_part p + Region_spec.size_of_region rest)} = Region_spec.size_of_region_def r
let (some_enters_means @ total) (g : Raster_spec.grid) (l : Region_spec.edge list) (r : Bigint.t) (c : Bigint.t) : {this : unit |
    Raster_spec.some_enters g l r c === (match l with [] -> false | e :: rest -> Raster_spec.enters g e r c || Raster_spec.some_enters g rest r c)} =
    Raster_spec.some_enters_def g l r c
let (part_enters_means @ total) (g : Raster_spec.grid) (p : Region_spec.part) (r : Bigint.t) (c : Bigint.t) : {this : unit | Raster_spec.part_enters g
    p r c === (match p with [] -> false | q :: rest -> Raster_spec.some_enters g (Region_spec.ring_edges q []) r c || Raster_spec.part_enters g rest r c)}
    = Raster_spec.part_enters_def g p r c
let (region_enters_means @ total) (g : Raster_spec.grid) (l : Region_spec.region) (r : Bigint.t) (c : Bigint.t) : {this : unit |
    Raster_spec.region_enters g l r c === (match l with [] -> false | p :: rest -> Raster_spec.part_enters g p r c || Raster_spec.region_enters g rest r
    c)} = Raster_spec.region_enters_def g l r c
let (size_of_outlines_means @ total) (l : Raster_spec.outline list) : {this : unit | Raster_spec.size_of_outlines l === (match l with [] -> 0Z | o ::
    rest -> 1Z + Region_spec.size_of_region o.parts + Raster_spec.size_of_outlines rest)} = Raster_spec.size_of_outlines_def l
let (way_means @ total) (p : Region_spec.point) (q : Region_spec.point) : {this : unit | Stream_spec.way p q === ({ x = q.x - p.x; y = q.y - p.y })} =
    Stream_spec.way_def p q
let (at_share_means @ total) (p : Region_spec.point) (q : Region_spec.point) (s : Fraction_spec.fraction) : {this : unit | let it =
    Stream_spec.at_share p q s in let k : Bigint.t = s.d in let size : Bigint.t = it.size in it.sx = p.x * k + s.n * (Stream_spec.way p q).x && it.sy =
    p.y * k + s.n * (Stream_spec.way p q).y && size = k} = Stream_spec.at_share_def p q s
let (size_of_streams_means @ total) (l : Stream_spec.stream list) : {this : unit | Stream_spec.size_of_streams l === (match l with [] -> 0Z | s ::
    rest -> 1Z + Region_spec.size_of_part s.paths + Stream_spec.size_of_streams rest)} = Stream_spec.size_of_streams_def l
let (put_means @ total) (l : Bigint.t list) (onto : Bigint.t list) : {this : unit | Put_spec.put l onto === (match l with [] -> onto | v :: rest -> v
    :: Put_spec.put rest onto)} = Put_spec.put_def l onto
let (put_words_means @ total) (w : Letters_spec.words) (onto : Bigint.t list) : {this : unit | Put_spec.put_words w onto === (match w with Gone -> -1Z
    :: onto | Text l -> Letters_spec.length l :: Put_spec.put l onto)} = Put_spec.put_words_def w onto
let (put_texts_means @ total) (l : Letters_spec.words list) (onto : Bigint.t list) : {this : unit | Put_spec.put_texts l onto === (match l with [] ->
    onto | w :: rest -> Put_spec.put_words w (Put_spec.put_texts rest onto))} = Put_spec.put_texts_def l onto
let (put_aquifers_means @ total) (l : Rock_spec.aquifer list) (onto : Bigint.t list) : {this : unit | Put_spec.put_aquifers l onto === (match l with |
    [] -> onto | a :: rest -> Put_spec.put_words a.Rock_spec.principal (Put_spec.put_words a.Rock_spec.major (Put_spec.put_words a.Rock_spec.age
    (a.Rock_spec.factor :: Put_spec.put_aquifers rest onto))))} = Put_spec.put_aquifers_def l onto
let (put_corners_means @ total) (p : Region_spec.path) (onto : Bigint.t list) : {this : unit | Put_spec.put_corners p onto === (match p with [] ->
    onto | c :: rest -> c.x :: c.y :: Put_spec.put_corners rest onto)} = Put_spec.put_corners_def p onto
let (paths_means @ total) (l : Region_spec.part) : {this : unit | Put_spec.paths l === (match l with [] -> 0Z | _ :: rest -> 1Z + Put_spec.paths
    rest)} = Put_spec.paths_def l
let (put_paths_means @ total) (l : Region_spec.part) (onto : Bigint.t list) : {this : unit | Put_spec.put_paths l onto === (match l with [] -> onto |
    p :: rest -> Region_spec.corners p :: Put_spec.put_corners p (Put_spec.put_paths rest onto))} = Put_spec.put_paths_def l onto
let (parts_means @ total) (l : Region_spec.region) : {this : unit | Put_spec.parts l === (match l with [] -> 0Z | _ :: rest -> 1Z + Put_spec.parts
    rest)} = Put_spec.parts_def l
let (put_parts_means @ total) (l : Region_spec.region) (onto : Bigint.t list) : {this : unit | Put_spec.put_parts l onto === (match l with [] -> onto
    | p :: rest -> Put_spec.paths p :: Put_spec.put_paths p (Put_spec.put_parts rest onto))} = Put_spec.put_parts_def l onto
let (outlines_means @ total) (l : Raster_spec.outline list) : {this : unit | Put_spec.outlines l === (match l with [] -> 0Z | _ :: rest -> 1Z +
    Put_spec.outlines rest)} = Put_spec.outlines_def l
let (put_outlines_means @ total) (l : Raster_spec.outline list) (onto : Bigint.t list) : {this : unit | Put_spec.put_outlines l onto === (match l with
    [] -> onto | o :: rest -> o.Raster_spec.value :: Put_spec.parts o.Raster_spec.parts :: Put_spec.put_parts o.Raster_spec.parts (Put_spec.put_outlines
    rest onto))} = Put_spec.put_outlines_def l onto
let (streams_means @ total) (l : Stream_spec.stream list) : {this : unit | Put_spec.streams l === (match l with [] -> 0Z | _ :: rest -> 1Z +
    Put_spec.streams rest)} = Put_spec.streams_def l
let (put_streams_means @ total) (l : Stream_spec.stream list) (onto : Bigint.t list) : {this : unit | Put_spec.put_streams l onto === (match l with []
    -> onto | s :: rest -> s.Stream_spec.order :: Put_spec.paths s.Stream_spec.paths :: Put_spec.put_paths s.Stream_spec.paths (Put_spec.put_streams rest
    onto))} = Put_spec.put_streams_def l onto
let (mark_means @ total) (b : bool) : {this : unit | Put_spec.mark b === (if b then 1Z else 0Z)} = Put_spec.mark_def b
let (line_of_means @ total) (q : Question_spec.question) : {this : unit | Put_spec.line_of q === (match q with | Too_many (_, l) -> l | Lengths (g, r,
    s) -> 2Z :: g.Stream_spec.kx :: g.Stream_spec.ky :: g.Stream_spec.area :: g.Stream_spec.times :: (Region_spec.size_of_region r +
    Stream_spec.size_of_streams s) :: Put_spec.parts r :: Put_spec.put_parts r (Put_spec.streams s :: Put_spec.put_streams s []) | Map m -> 3Z ::
    m.Raster_spec.pixel_side :: Put_spec.mark (match m.Raster_spec.ends with Raster_spec.Cut -> false | Raster_spec.Whole -> true) :: Put_spec.mark (match
    m.Raster_spec.take with Raster_spec.Centre -> false | Raster_spec.Touched -> true) :: Raster_spec.size_of_outlines m.Raster_spec.outlines ::
    Put_spec.outlines m.Raster_spec.outlines :: Put_spec.put_outlines m.Raster_spec.outlines [] | Class c -> 4Z :: Put_spec.mark (match c.how_ with
    Rock_spec.Word -> false | Rock_spec.Part -> true) :: Put_spec.mark c.skip_ :: Put_spec.mark c.once_ :: Put_spec.put_words c.group (Put_spec.put_words
    c.name (Put_spec.put_words c.age_ (Rock_spec.aquifers c.list :: Put_spec.put_aquifers c.list (Letters_spec.length c.may :: Put_spec.put c.may [])))) |
    Yields (take, l) -> 7Z :: Put_spec.mark (match take with Yield_spec.Top -> false | Yield_spec.Middle -> true) :: Yield_spec.how_many l ::
    Put_spec.put_texts l [])} = Put_spec.line_of_def q
let (is_whole_means @ total) (q : Question_spec.question) : {this : unit | Put_spec.is_whole q === (match q with | Too_many (why, l) -> (match l with
    | section :: _ :: a :: b :: c :: d -> (why = 21Z && section = 2Z && (match d with total :: _ -> 100_000_000Z < total | [] -> false)) || (why = 31Z &&
    section = 3Z && 0Z <= a && a <= 1Z && 0Z <= b && b <= 1Z && 100_000_000Z < c) | _ -> false) | Lengths (_, r, s) -> Region_spec.size_of_region r +
    Stream_spec.size_of_streams s <= 100_000_000Z | Map m -> Raster_spec.size_of_outlines m.Raster_spec.outlines <= 100_000_000Z | Class _ | Yields _ ->
    true)} = Put_spec.is_whole_def q
let (byte_at_means @ total) (b : Bytes_plain.file) (i : Bigint.t) : {this : unit | Bytes_plain.byte_at b i === (match Bigint.to_int_opt i with | None
    -> 0 | Some i -> (match Vox_iarray.at b i with None -> 0 | Some c -> let v = Maps_spec.code_of c in if Stdlib.( < ) v 0 || Stdlib.( > ) v 255 then 0
    else v))} = Bytes_plain.byte_at_def b i
let (worth_means @ total) (b : Bytes_plain.file) (i : Bigint.t) (n : Bigint.t) : {this : unit | Bytes_plain.worth b i n === (if n <= 0Z then 0Z else
    Bigint.of_int (Bytes_plain.byte_at b i) + 256Z * Bytes_plain.worth b (i + 1Z) (n - 1Z))} = Bytes_plain.worth_def b i n
let (signed_means @ total) (b : Bytes_plain.file) (i : Bigint.t) : {this : unit | Bytes_plain.signed b i === (let v = Bytes_plain.worth b i 8Z in if v
    <= 9_223_372_036_854_775_807Z then v else v - 18_446_744_073_709_551_616Z)} = Bytes_plain.signed_def b i
let (short_signed_means @ total) (b : Bytes_plain.file) (i : Bigint.t) : {this : unit | Bytes_plain.short_signed b i === (let v = Bytes_plain.worth b
    i 4Z in if v <= 2_147_483_647Z then v else v - 4_294_967_296Z)} = Bytes_plain.short_signed_def b i
let (bytes_length_means @ total) (b : Bytes_plain.file) : {this : unit | Bytes_plain.length b === (Bigint.of_int (Iarray.length b))} =
    Bytes_plain.length_def b
let (outside_means @ total) (low : Bigint.t) (v : Bigint.t) (high : Bigint.t) : {this : unit | Bytes_plain.outside low v high === (v < low || high <
    v)} = ()
let (gone_means @ total) (v : Bigint.t) : {this : unit | Bytes_plain.gone v === (v + 1_000_000_000_000_000_000Z = 0Z)} = ()
let (is_odd_means @ total) (n : Bigint.t) : {this : unit | Raster_plain.is_odd n === (n mod 2Z = 1Z)} = Raster_plain.is_odd_def n
let (passes_means @ total) (a : Region_spec.point) (b : Region_spec.point) (s : Region_spec.spot) : {this : unit | Raster_plain.passes a b s === (let
    k : Bigint.t = s.size in let ax = a.x * k - s.sx in let ay = a.y * k - s.sy in let bx = b.x * k - s.sx in let by = b.y * k - s.sy in let turn = ax *
    by - bx * ay in (ay <= 0Z && 0Z < by && 0Z < turn) || (by <= 0Z && 0Z < ay && turn < 0Z))} = Raster_plain.passes_def a b s
let (around_means @ total) (first : Region_spec.point) (from : Region_spec.point) (rest : Region_spec.path) (s : Region_spec.spot) : {this : unit |
    Raster_plain.around first from rest s === (match rest with [] -> if Raster_plain.passes from first s then 1Z else 0Z | next :: more -> (if
    Raster_plain.passes from next s then 1Z else 0Z) + Raster_plain.around first next more s)} = Raster_plain.around_def first from rest s
let (ring_has_means @ total) (p : Region_spec.path) (s : Region_spec.spot) : {this : unit | Raster_plain.ring_has p s === (match p with [] -> false |
    first :: rest -> Raster_plain.is_odd (Raster_plain.around first first rest s))} = Raster_plain.ring_has_def p s
let (rings_with_means @ total) (p : Region_spec.part) (s : Region_spec.spot) : {this : unit | Raster_plain.rings_with p s === (match p with [] -> 0Z |
    r :: rest -> Raster_plain.rings_with rest s + (if Raster_plain.ring_has r s then 1Z else 0Z))} = Raster_plain.rings_with_def p s
let (has_means @ total) (l : Region_spec.region) (s : Region_spec.spot) : {this : unit | Raster_plain.has l s === (match l with [] -> false | p ::
    rest -> Raster_plain.is_odd (Raster_plain.rings_with p s) || Raster_plain.has rest s)} = Raster_plain.has_def l s
let (heart_means @ total) (g : Raster_spec.grid) (r : Bigint.t) (c : Bigint.t) : {this : unit | let it = Raster_plain.heart g r c in let s : Bigint.t
    = g.side in let size : Bigint.t = it.size in it.sx = (g.left + c * s) + (g.left + (c + 1Z) * s) && it.sy = (g.top - (r + 1Z) * s) + (g.top - r * s) &&
    size = 2Z} = Raster_plain.heart_def g r c
let (is_for_means @ total) (t : Raster_spec.take) (g : Raster_spec.grid) (r : Bigint.t) (c : Bigint.t) (o : Raster_spec.outline) : {this : unit |
    Raster_plain.is_for t g r c o === (Raster_plain.has o.parts (Raster_plain.heart g r c) || (match t with Touched -> Raster_spec.region_enters g o.parts
    r c | Centre -> false))} = Raster_plain.is_for_def t g r c o
let (for_none_means @ total) (t : Raster_spec.take) (g : Raster_spec.grid) (r : Bigint.t) (c : Bigint.t) (l : Raster_spec.outline list) : {this : unit
    | Raster_plain.for_none t g r c l === (match l with [] -> true | o :: rest -> not (Raster_plain.is_for t g r c o) && Raster_plain.for_none t g r c
    rest)} = Raster_plain.for_none_def t g r c l
let (value_right_means @ total) (t : Raster_spec.take) (g : Raster_spec.grid) (r : Bigint.t) (c : Bigint.t) (l : Raster_spec.outline list) (v :
    Bigint.t) : {this : unit | Raster_plain.value_right t g r c l v === (match l with | [] -> v + 1_000_000_000_000_000_000Z = 0Z | o :: rest -> if
    Raster_plain.for_none t g r c rest && Raster_plain.is_for t g r c o then v = o.value else Raster_plain.value_right t g r c rest v)} =
    Raster_plain.value_right_def t g r c l v
let (values_from_means @ total) (t : Raster_spec.take) (g : Raster_spec.grid) (l : Raster_spec.outline list) (r : Bigint.t) (c : Bigint.t) (a :
    Bigint.t list) : {this : unit | Raster_plain.values_from t g l r c a === (match a with | [] -> r = g.rows && c = 0Z | v :: rest -> r < g.rows &&
    Raster_plain.value_right t g r c l v && (if c + 1Z = g.cols then Raster_plain.values_from t g l (r + 1Z) 0Z rest else Raster_plain.values_from t g l r
    (c + 1Z) rest))} = Raster_plain.values_from_def t g l r c a
let (map_right_means @ total) (m : Raster_spec.map) (a : Bigint.t list) : {this : unit | Raster_plain.map_right m a === (match Raster_spec.grid_of m,
    a with Grid g, rows :: cols :: rest -> rows = g.rows && cols = g.cols && Raster_plain.values_from m.take g m.outlines 0Z 0Z rest | _ -> false)} =
    Raster_plain.map_right_def m a
let (beyond_means @ total) (low : Bigint.t) (v : Bigint.t) (high : Bigint.t) : {this : unit | Raster_plain.beyond low v high === (v < low || high <
    v)} = Raster_plain.beyond_def low v high
let (stray_corner_means @ total) (p : Region_spec.path) : {this : unit | Raster_plain.stray_corner p === (match p with [] -> false | c :: rest ->
    Raster_plain.beyond (-180_000_000_000_000_000Z) c.x 180_000_000_000_000_000Z || Raster_plain.beyond (-60_000_000_000_000_000Z) c.y
    60_000_000_000_000_000Z || Raster_plain.stray_corner rest)} = Raster_plain.stray_corner_def p
let (stray_ring_means @ total) (p : Region_spec.part) : {this : unit | Raster_plain.stray_ring p === (match p with [] -> false | r :: rest ->
    Raster_plain.stray_corner r || Raster_plain.stray_ring rest)} = Raster_plain.stray_ring_def p
let (stray_part_means @ total) (l : Region_spec.region) : {this : unit | Raster_plain.stray_part l === (match l with [] -> false | p :: rest ->
    Raster_plain.stray_ring p || Raster_plain.stray_part rest)} = Raster_plain.stray_part_def l
let (stray_outline_means @ total) (l : Raster_spec.outline list) : {this : unit | Raster_plain.stray_outline l === (match l with [] -> false | o ::
    rest -> Raster_plain.stray_part o.parts || Raster_plain.stray_outline rest)} = Raster_plain.stray_outline_def l
let (stray_value_means @ total) (l : Raster_spec.outline list) : {this : unit | Raster_plain.stray_value l === (match l with [] -> false | o :: rest
    -> (o.value + 1_000_000_000_000_000_000Z <> 0Z && Raster_plain.beyond (-1_000_000_000_000_000Z) o.value 1_000_000_000_000_000Z) ||
    Raster_plain.stray_value rest)} = Raster_plain.stray_value_def l
let (no_ring_means @ total) (p : Region_spec.part) : {this : unit | Raster_plain.no_ring p === (match p with [] -> true | [] :: rest ->
    Raster_plain.no_ring rest | _ -> false)} = Raster_plain.no_ring_def p
let (no_part_means @ total) (l : Region_spec.region) : {this : unit | Raster_plain.no_part l === (match l with [] -> true | p :: rest ->
    Raster_plain.no_ring p && Raster_plain.no_part rest)} = Raster_plain.no_part_def l
let (no_outline_means @ total) (l : Raster_spec.outline list) : {this : unit | Raster_plain.no_outline l === (match l with [] -> true | o :: rest ->
    Raster_plain.no_part o.parts && Raster_plain.no_outline rest)} = Raster_plain.no_outline_def l
let (map_wrong_means @ total) (m : Raster_spec.map) (why : Bigint.t) : {this : unit | Raster_plain.map_wrong m why === (if why = 32Z then
    Raster_plain.beyond 1Z m.pixel_side 1_000_000_000_000_000Z else if why = 33Z then Raster_plain.stray_outline m.outlines else if why = 34Z then
    Raster_plain.stray_value m.outlines else if why = 35Z then Raster_plain.no_outline m.outlines else if why = 36Z then (match Raster_spec.grid_of m with
    Grid g -> g.rows <= 0Z || g.cols <= 0Z | _ -> false) else if why = 37Z then (match Raster_spec.grid_of m with Grid g -> 1_000_000_001Z <= g.cols *
    g.rows | _ -> false) else false)} = Raster_plain.map_wrong_def m why
let (real_means @ total) (n : Bigint.t) : {this : unit | Stream_plain.real n === (Vox_real.of_bigint n)} = ()
let (belongs_means @ total) (k : Bigint.t) (order : Bigint.t) : {this : unit | Stream_plain.belongs k order === (if k = 0Z then order <= 0Z || 12Z <=
    order else order = k)} = Stream_plain.belongs_def k order
let (weight_means @ total) (k : Bigint.t) : {this : unit | Stream_plain.weight k === (if k = 1Z then 60Z else if k = 2Z then 55Z else if k = 3Z then
    50Z else if k = 4Z then 45Z else if k = 5Z then 40Z else if k = 6Z then 35Z else if k = 7Z then 30Z else if k = 8Z then 25Z else if k = 9Z then 20Z
    else if k = 10Z then 15Z else if k = 11Z then 10Z else 0Z)} = Stream_plain.weight_def k
let (edge_in_means @ total) (g : Stream_spec.ground) (r : Region_spec.region) (p : Region_spec.point) (q : Region_spec.point) : {this : unit | let it
    = Stream_plain.edge_in g r p q in it === Vox_real.mul (Real_laws.value (Stream_spec.share (Region_spec.edges_of r) p q)) (Stream_plain.real
    (Stream_spec.length_of g.kx g.ky p q))} = Stream_plain.edge_in_def g r p q; Real_laws.value_def (Stream_spec.share (Region_spec.edges_of r) p q)
let (part_in_means @ total) (g : Stream_spec.ground) (r : Region_spec.region) (p : Region_spec.path) : {this : unit | Stream_plain.part_in g r p ===
    (match p with [] -> Stream_plain.real 0Z | a :: rest -> Vox_real.add (Stream_plain.part_in g r rest) (match rest with [] -> Stream_plain.real 0Z | b
    :: _ -> Stream_plain.edge_in g r a b))} = Stream_plain.part_in_def g r p
let (line_in_means @ total) (g : Stream_spec.ground) (r : Region_spec.region) (l : Region_spec.path list) : {this : unit | Stream_plain.line_in g r l
    === (match l with [] -> Stream_plain.real 0Z | p :: rest -> Vox_real.add (Stream_plain.line_in g r rest) (Stream_plain.part_in g r p))} =
    Stream_plain.line_in_def g r l
let (order_in_means @ total) (g : Stream_spec.ground) (r : Region_spec.region) (l : Stream_spec.stream list) (k : Bigint.t) : {this : unit |
    Stream_plain.order_in g r l k === (match l with [] -> Stream_plain.real 0Z | s :: rest -> if Stream_plain.belongs k s.order then Vox_real.add
    (Stream_plain.order_in g r rest k) (Stream_plain.line_in g r s.paths) else Stream_plain.order_in g r rest k)} = Stream_plain.order_in_def g r l k
let (rounded_means @ total) (v : Bigint.t) (x : Vox_real.t) (d : Bigint.t) : {this : unit | Stream_plain.rounded v x d === (Vox_real.le
    (Stream_plain.real ((2Z * v - 1Z) * d)) (Vox_real.mul (Stream_plain.real 2Z) x) && Vox_real.lt (Vox_real.mul (Stream_plain.real 2Z) x)
    (Stream_plain.real ((2Z * v + 1Z) * d)))} = Stream_plain.rounded_def v x d
let (dense_means @ total) (g : Stream_spec.ground) (v : Bigint.t) (x : Vox_real.t) (d : Bigint.t) : {this : unit | Stream_plain.dense g v x d === (if
    g.area = 0Z then v = -1Z else Stream_plain.rounded v (Vox_real.mul (Stream_plain.real 10_000_000Z) x) (d * g.area))} = Stream_plain.dense_def g v x d
let (lengths_right_means @ total) (g : Stream_spec.ground) (r : Region_spec.region) (l : Stream_spec.stream list) (k : Bigint.t) (a : Bigint.t list)
    (rest : Bigint.t list) : {this : unit | Stream_plain.lengths_right g r l k a rest === (if k = 12Z then a === rest else match a with [] -> false | v ::
    more -> k <= 11Z && Stream_plain.rounded v (Stream_plain.order_in g r l k) 1_000Z && Stream_plain.lengths_right g r l (k + 1Z) more rest)} =
    Stream_plain.lengths_right_def g r l k a rest
let (whole_in_means @ total) (g : Stream_spec.ground) (r : Region_spec.region) (l : Stream_spec.stream list) (weighed : bool) (k : Bigint.t) : {this :
    unit | Stream_plain.whole_in g r l weighed k === (if 1Z <= k then Vox_real.add (Stream_plain.whole_in g r l weighed (k - 1Z)) (Vox_real.mul
    (Stream_plain.real (if weighed then Stream_plain.weight k else 1Z)) (Stream_plain.order_in g r l k)) else Stream_plain.real 0Z)} =
    Stream_plain.whole_in_def g r l weighed k
let (densities_right_means @ total) (g : Stream_spec.ground) (r : Region_spec.region) (l : Stream_spec.stream list) (k : Bigint.t) (a : Bigint.t list)
    (rest : Bigint.t list) : {this : unit | Stream_plain.densities_right g r l k a rest === (if k = 12Z then a === rest else match a with [] -> false | v
    :: more -> k <= 11Z && Stream_plain.dense g v (Vox_real.mul (Stream_plain.real (g.times * Stream_plain.weight k)) (Stream_plain.order_in g r l k))
    385Z && Stream_plain.densities_right g r l (k + 1Z) more rest)} = Stream_plain.densities_right_def g r l k a rest
let (behind_means @ total) (n : Bigint.t) (a : Bigint.t list) : {this : unit | Stream_plain.behind n a === (if n <= 0Z then a else match a with [] ->
    [] | _ :: more -> Stream_plain.behind (n - 1Z) more)} = Stream_plain.behind_def n a
let (stream_right_means @ total) (g : Stream_spec.ground) (r : Region_spec.region) (l : Stream_spec.stream list) (a : Bigint.t list) : {this : unit |
    Stream_plain.stream_right g r l a === (match Stream_plain.behind 11Z a with | other :: plain :: more -> Stream_plain.lengths_right g r l 1Z a (other
    :: plain :: more) && Stream_plain.rounded other (Stream_plain.order_in g r l 0Z) 1_000Z && Stream_plain.dense g plain (Stream_plain.whole_in g r l
    false 11Z) 1Z && (match Stream_plain.behind 11Z more with | [ weighted ] -> Stream_plain.densities_right g r l 1Z more [ weighted ] &&
    Stream_plain.dense g weighted (Vox_real.mul (Stream_plain.real g.times) (Stream_plain.whole_in g r l true 11Z)) 385Z | _ -> false) | _ -> false)} =
    Stream_plain.stream_right_def g r l a
let (stray_line_means @ total) (l : Stream_spec.stream list) : {this : unit | Stream_plain.stray_line l === (match l with [] -> false | s :: rest ->
    Raster_plain.stray_ring s.paths || Stream_plain.stray_line rest)} = Stream_plain.stray_line_def l
let (stray_order_means @ total) (l : Stream_spec.stream list) : {this : unit | Stream_plain.stray_order l === (match l with [] -> false | s :: rest ->
    Raster_plain.beyond (-1_000_000Z) s.order 1_000_000Z || Stream_plain.stray_order rest)} = Stream_plain.stray_order_def l
let (stream_wrong_means @ total) (g : Stream_spec.ground) (r : Region_spec.region) (l : Stream_spec.stream list) (why : Bigint.t) : {this : unit |
    Stream_plain.stream_wrong g r l why === (if why = 22Z then Raster_plain.beyond 1Z g.kx 120_000_000Z || Raster_plain.beyond 1Z g.ky 120_000_000Z else
    if why = 23Z then Raster_plain.beyond 0Z g.area 100_000_000_000_000_000Z else if why = 24Z then Raster_plain.stray_part r || Stream_plain.stray_line l
    else if why = 25Z then not (g.times = 1Z || g.times = 100Z) else if why = 26Z then Stream_plain.stray_order l else false)} =
    Stream_plain.stream_wrong_def g r l why
let (spelled_means @ total) (s : Yield_plain.sign) : {this : unit | Yield_plain.spelled s === (match s with | Digit d -> [ 48Z + d ] | Point -> [ 46Z
    ] | Blank -> [ 32Z ] | Minus -> [ 45Z ] | Percent -> [ 37Z ] | Upto -> [ 85Z; 112Z; 116Z; 111Z ] | Up -> [ 85Z; 112Z ] | To -> [ 116Z; 111Z ] | Not ->
    [ 78Z; 111Z; 116Z ] | Explored -> [ 69Z; 120Z; 112Z; 108Z; 111Z; 114Z; 101Z; 100Z ])} = Yield_plain.spelled_def s
let (without_means @ total) (more : Yield_plain.entry list) : {this : unit | Yield_plain.without more === ({ text = []; low = -1Z; high = -1Z } :: {
    text = [ Minus ]; low = -1Z; high = -1Z } :: { text = [ Not; Blank; Explored ]; low = -1Z; high = -1Z } :: more)} = Yield_plain.without_def more
let (up_to_1_5_means @ total) (more : Yield_plain.entry list) : {this : unit | Yield_plain.up_to_1_5 more === ({ text = [ Upto; Blank; Digit 1Z;
    Percent ]; low = 100Z; high = 100Z } :: { text = [ Upto; Blank; Digit 1Z; Point; Digit 2Z; Percent ]; low = 120Z; high = 120Z } :: { text = [ Upto;
    Blank; Digit 1Z; Point; Digit 5Z; Percent ]; low = 150Z; high = 150Z } :: { text = [ Up; Blank; To; Blank; Digit 1Z; Point; Digit 5Z; Percent ]; low =
    150Z; high = 150Z } :: more)} = Yield_plain.up_to_1_5_def more
let (up_to_3_means @ total) (more : Yield_plain.entry list) : {this : unit | Yield_plain.up_to_3 more === ({ text = [ Upto; Blank; Digit 2Z; Percent
    ]; low = 200Z; high = 200Z } :: { text = [ Upto; Blank; Digit 2Z; Point; Digit 5Z; Percent ]; low = 250Z; high = 250Z } :: { text = [ Upto; Blank;
    Digit 3Z; Percent ]; low = 300Z; high = 300Z } :: { text = [ Upto; Blank; Digit 3Z; Blank; Percent ]; low = 300Z; high = 300Z } :: more)} =
    Yield_plain.up_to_3_def more
let (up_to_5_means @ total) (more : Yield_plain.entry list) : {this : unit | Yield_plain.up_to_5 more === ({ text = [ Upto; Blank; Digit 3Z; Point;
    Digit 5Z; Percent ]; low = 350Z; high = 350Z } :: { text = [ Upto; Blank; Minus; Digit 3Z; Point; Digit 5Z; Percent ]; low = 350Z; high = 350Z } :: {
    text = [ Upto; Blank; Digit 4Z; Percent ]; low = 400Z; high = 400Z } :: { text = [ Upto; Blank; Digit 5Z; Percent ]; low = 500Z; high = 500Z } :: {
    text = [ Upto; Blank; Digit 5Z; Minus; Digit 2Z; Percent ]; low = 500Z; high = 500Z } :: more)} = Yield_plain.up_to_5_def more
let (up_to_15_means @ total) (more : Yield_plain.entry list) : {this : unit | Yield_plain.up_to_15 more === ({ text = [ Upto; Blank; Digit 6Z; Percent
    ]; low = 600Z; high = 600Z } :: { text = [ Upto; Blank; Digit 8Z; Percent ]; low = 800Z; high = 800Z } :: { text = [ Digit 0Z; Point; Digit 0Z; Digit
    8Z ]; low = 800Z; high = 800Z } :: { text = [ Upto; Blank; Digit 9Z; Percent ]; low = 900Z; high = 900Z } :: { text = [ Upto; Blank; Digit 1Z; Digit
    5Z; Percent ]; low = 1_500Z; high = 1_500Z } :: more)} = Yield_plain.up_to_15_def more
let (from_1_means @ total) (more : Yield_plain.entry list) : {this : unit | Yield_plain.from_1 more === ({ text = [ Digit 1Z; Minus; Digit 1Z; Point;
    Digit 5Z; Percent ]; low = 100Z; high = 150Z } :: { text = [ Digit 1Z; Minus; Digit 2Z; Percent ]; low = 100Z; high = 200Z } :: { text = [ Digit 1Z;
    Minus; Digit 2Z; Point; Digit 5Z ]; low = 100Z; high = 250Z } :: { text = [ Digit 1Z; Point; Digit 5Z; Minus; Digit 2Z; Percent ]; low = 150Z; high =
    200Z } :: { text = [ Digit 2Z; Minus; Digit 3Z; Percent ]; low = 200Z; high = 300Z } :: more)} = Yield_plain.from_1_def more
let (from_6_means @ total) (more : Yield_plain.entry list) : {this : unit | Yield_plain.from_6 more === ({ text = [ Digit 6Z; Blank; Minus; Blank;
    Digit 8Z; Percent ]; low = 600Z; high = 800Z } :: { text = [ Digit 6Z; Blank; Minus; Blank; Digit 1Z; Digit 0Z; Percent ]; low = 600Z; high = 1_000Z }
    :: { text = [ Digit 6Z; Blank; Minus; Blank; Digit 1Z; Digit 2Z; Percent ]; low = 600Z; high = 1_200Z } :: { text = [ Digit 6Z; Blank; Minus; Blank;
    Digit 1Z; Digit 5Z; Percent ]; low = 600Z; high = 1_500Z } :: { text = [ Digit 6Z; Blank; Minus; Blank; Digit 1Z; Digit 6Z; Percent ]; low = 600Z;
    high = 1_600Z } :: more)} = Yield_plain.from_6_def more
let (from_8_means @ total) (more : Yield_plain.entry list) : {this : unit | Yield_plain.from_8 more === ({ text = [ Digit 8Z; Blank; Minus; Blank;
    Digit 1Z; Digit 0Z; Percent ]; low = 800Z; high = 1_000Z } :: { text = [ Digit 8Z; Blank; Minus; Blank; Digit 1Z; Digit 2Z; Percent ]; low = 800Z;
    high = 1_200Z } :: { text = [ Digit 8Z; Blank; Minus; Blank; Digit 1Z; Digit 5Z; Percent ]; low = 800Z; high = 1_500Z } :: { text = [ Digit 8Z; Blank;
    Minus; Blank; Digit 1Z; Digit 6Z; Percent ]; low = 800Z; high = 1_600Z } :: { text = [ Digit 8Z; Blank; Minus; Blank; Digit 1Z; Digit 8Z; Percent ];
    low = 800Z; high = 1_800Z } :: { text = [ Digit 8Z; Blank; Minus; Blank; Digit 2Z; Digit 0Z; Percent ]; low = 800Z; high = 2_000Z } :: more)} =
    Yield_plain.from_8_def more
let (entries_means @ total) (u : unit) : {this : unit | Yield_plain.entries u === (Yield_plain.without (Yield_plain.up_to_1_5 (Yield_plain.up_to_3
    (Yield_plain.up_to_5 (Yield_plain.up_to_15 (Yield_plain.from_1 (Yield_plain.from_6 (Yield_plain.from_8 []))))))))} = Yield_plain.entries_def u
let (yield_behind_means @ total) (w : Letters_spec.letters) (l : Letters_spec.letters) : {this : unit | Yield_plain.behind w l === (match w with [] ->
    Text l | c :: w -> (match l with [] -> Gone | d :: l -> if c = d then Yield_plain.behind w l else Gone))} = Yield_plain.behind_def w l
let (behind_all_means @ total) (s : Yield_plain.sign list) (l : Letters_spec.letters) : {this : unit | Yield_plain.behind_all s l === (match s with []
    -> Text l | g :: rest -> (match Yield_plain.behind (Yield_plain.spelled g) l with Gone -> Gone | Text l -> Yield_plain.behind_all rest l))} =
    Yield_plain.behind_all_def s l
let (only_blanks_means @ total) (l : Letters_spec.letters) : {this : unit | Yield_plain.only_blanks l === (match l with [] -> true | c :: rest -> c =
    32Z && Yield_plain.only_blanks rest)} = Yield_plain.only_blanks_def l
let (reads_means @ total) (s : Yield_plain.sign list) (l : Letters_spec.letters) : {this : unit | Yield_plain.reads s l === ((match
    Yield_plain.behind_all s l with Gone -> false | Text rest -> Yield_plain.only_blanks rest) || (match l with [] -> false | c :: rest -> c = 32Z &&
    Yield_plain.reads s rest))} = Yield_plain.reads_def s l
let (fits_means @ total) (e : Yield_plain.entry) (w : Letters_spec.words) : {this : unit | Yield_plain.fits e w === (match w with Gone ->
    Yield_plain.reads e.text [] | Text l -> Yield_plain.reads e.text l)} = Yield_plain.fits_def e w
let (fits_none_means @ total) (l : Yield_plain.entry list) (w : Letters_spec.words) : {this : unit | Yield_plain.fits_none l w === (match l with [] ->
    true | e :: rest -> not (Yield_plain.fits e w) && Yield_plain.fits_none rest w)} = Yield_plain.fits_none_def l w
let (is_yield_means @ total) (take : Yield_spec.take) (e : Yield_plain.entry) (v : Bigint.t) : {this : unit | Yield_plain.is_yield take e v === (match
    take with Yield_spec.Top -> v = e.high | Yield_spec.Middle -> v - e.low = e.high - v)} = Yield_plain.is_yield_def take e v
let (some_says_means @ total) (take : Yield_spec.take) (l : Yield_plain.entry list) (w : Letters_spec.words) (v : Bigint.t) : {this : unit |
    Yield_plain.some_says take l w v === (match l with [] -> false | e :: rest -> if Yield_plain.fits e w then Yield_plain.is_yield take e v else
    Yield_plain.some_says take rest w v)} = Yield_plain.some_says_def take l w v
let (yields_right_means @ total) (take : Yield_spec.take) (l : Letters_spec.words list) (a : Bigint.t list) : {this : unit | Yield_plain.yields_right
    take l a === (match l, a with [], [] -> true | w :: l, v :: a -> Yield_plain.some_says take (Yield_plain.entries ()) w v && Yield_plain.yields_right
    take l a | _ -> false)} = Yield_plain.yields_right_def take l a
let (is_long_means @ total) (l : Letters_spec.letters) (left : Bigint.t) : {this : unit | Yield_plain.is_long l left === (match l with [] -> left < 0Z
    | _ :: rest -> Yield_plain.is_long rest (left - 1Z))} = Yield_plain.is_long_def l left
let (too_long_means @ total) (w : Letters_spec.words) : {this : unit | Yield_plain.too_long w === (match w with Gone -> false | Text l ->
    Yield_plain.is_long l 10_000Z)} = Yield_plain.too_long_def w
let (some_long_means @ total) (l : Letters_spec.words list) : {this : unit | Yield_plain.some_long l === (match l with [] -> false | w :: rest ->
    Yield_plain.too_long w || Yield_plain.some_long rest)} = Yield_plain.some_long_def l
let (many_texts_means @ total) (l : Letters_spec.words list) (left : Bigint.t) : {this : unit | Yield_plain.many_texts l left === (match l with [] ->
    left < 0Z | _ :: rest -> Yield_plain.many_texts rest (left - 1Z))} = Yield_plain.many_texts_def l left
let (is_first_unknown_means @ total) (l : Letters_spec.words list) (place : Bigint.t) : {this : unit | Yield_plain.is_first_unknown l place === (match
    l with [] -> false | w :: rest -> if place = 1Z then Yield_plain.fits_none (Yield_plain.entries ()) w else not (Yield_plain.fits_none
    (Yield_plain.entries ()) w) && Yield_plain.is_first_unknown rest (place - 1Z))} = Yield_plain.is_first_unknown_def l place
let (none_unknown_means @ total) (l : Letters_spec.words list) : {this : unit | Yield_plain.none_unknown l === (match l with [] -> true | w :: rest ->
    not (Yield_plain.fits_none (Yield_plain.entries ()) w) && Yield_plain.none_unknown rest)} = Yield_plain.none_unknown_def l
let (is_too_long_means @ total) (l : Letters_spec.words list) : {this : unit | Yield_plain.is_too_long l === (Yield_plain.many_texts l 1_000_000Z ||
    Yield_plain.some_long l)} = Yield_plain.is_too_long_def l
let (same_letter_means @ total) (c : Bigint.t) (d : Bigint.t) : {this : unit | Rock_plain.same_letter c d === (c = d || (65Z <= c && c <= 90Z && d - c
    = 32Z) || (65Z <= d && d <= 90Z && c - d = 32Z))} = Rock_plain.same_letter_def c d
let (is_gap_means @ total) (c : Bigint.t) : {this : unit | Rock_plain.is_gap c === ((40Z <= c && c <= 45Z && c <> 43Z) || c = 47Z || c = 92Z || c =
    32Z || c = 38Z)} = Rock_plain.is_gap_def c
let (over_means @ total) (l : Letters_spec.letters) : {this : unit | Rock_plain.over l === (match l with [] -> true | c :: _ -> Rock_plain.is_gap c)}
    = Rock_plain.over_def l
let (same_word_means @ total) (a : Letters_spec.letters) (b : Letters_spec.letters) : {this : unit | Rock_plain.same_word a b === (match a, b with c
    :: a', d :: b' -> if Rock_plain.over a || Rock_plain.over b then Rock_plain.over a && Rock_plain.over b else Rock_plain.same_letter c d &&
    Rock_plain.same_word a' b' | _ -> Rock_plain.over a && Rock_plain.over b)} = Rock_plain.same_word_def a b
let (along_means @ total) (a : Letters_spec.letters) (b : Letters_spec.letters) : {this : unit | Rock_plain.along a b === (Rock_plain.over a || (match
    a, b with c :: a, d :: b -> Rock_plain.same_letter c d && Rock_plain.along a b | _ -> false))} = Rock_plain.along_def a b
let (has_word_means @ total) (a : Letters_spec.letters) (b : Letters_spec.letters) (fresh : bool) : {this : unit | Rock_plain.has_word a b fresh ===
    ((fresh && Rock_plain.same_word a b) || (match b with [] -> false | d :: rest -> Rock_plain.has_word a rest (Rock_plain.is_gap d)))} =
    Rock_plain.has_word_def a b fresh
let (has_part_means @ total) (a : Letters_spec.letters) (b : Letters_spec.letters) : {this : unit | Rock_plain.has_part a b === (Rock_plain.along a b
    || (match b with [] -> false | _ :: rest -> Rock_plain.has_part a rest))} = Rock_plain.has_part_def a b
let (is_little_means @ total) (a : Letters_spec.letters) : {this : unit | Rock_plain.is_little a === (Rock_plain.same_word a [ 119Z; 105Z; 116Z; 104Z
    ] || Rock_plain.same_word a [ 111Z; 114Z ] || Rock_plain.same_word a [ 111Z; 102Z ] || Rock_plain.same_word a [ 116Z; 111Z ] || Rock_plain.same_word a
    [ 105Z; 110Z ] || Rock_plain.same_word a [ 97Z; 110Z; 100Z ])} = Rock_plain.is_little_def a
let (counts_means @ total) (k : Rock_spec.choices) (l : Letters_spec.letters) (b : Letters_spec.letters) : {this : unit | Rock_plain.counts k l b ===
    (not (k.skip && Rock_plain.is_little l) && not (k.once && (match l with [] -> false | _ :: rest -> Rock_plain.has_word l rest false)) && (match k.how
    with Word -> Rock_plain.has_word l b true | Part -> Rock_plain.has_part l b))} = Rock_plain.counts_def k l b
let (tally_means @ total) (k : Rock_spec.choices) (l : Letters_spec.letters) (fresh : bool) (b : Letters_spec.letters) : {this : unit |
    Rock_plain.tally k l fresh b === (match l with [] -> 0Z | c :: rest -> Rock_plain.tally k rest (Rock_plain.is_gap c) b + (if fresh && not
    (Rock_plain.is_gap c) && Rock_plain.counts k l b then 1Z else 0Z))} = Rock_plain.tally_def k l fresh b
let (shared_means @ total) (k : Rock_spec.choices) (w : Letters_spec.words) (v : Letters_spec.words) : {this : unit | Rock_plain.shared k w v ===
    (match w, v with Text l, Text b -> Rock_plain.tally k l true b | _ -> 0Z)} = Rock_plain.shared_def k w v
let (allowed_means @ total) (may : Bigint.t list) (n : Bigint.t) : {this : unit | Rock_plain.allowed may n === (match may with [] -> false | v :: rest
    -> v - n = 0Z || Rock_plain.allowed rest n)} = Rock_plain.allowed_def may n
let (match_means @ total) (k : Rock_spec.choices) (r : Rock_plain.texts) (a : Rock_spec.aquifer) : {this : unit | Rock_plain.match_ k r a ===
    (Rock_plain.shared k r.of_group a.principal + Rock_plain.shared k r.of_group a.major + Rock_plain.shared k r.of_name a.principal + Rock_plain.shared k
    r.of_name a.major)} = Rock_plain.match__def k r a
let (points_means @ total) (k : Rock_spec.choices) (r : Rock_plain.texts) (may : Bigint.t list) (n : Bigint.t) (a : Rock_spec.aquifer) : {this : unit
    | Rock_plain.points k r may n a === (if 1Z <= Rock_plain.match_ k r a && Rock_plain.allowed may n then Rock_plain.match_ k r a + Rock_plain.shared k
    r.of_age a.age else 0Z)} = Rock_plain.points_def k r may n a
let (is_class_means @ total) (factor : Bigint.t) (cls : Bigint.t) : {this : unit | Rock_plain.is_class factor cls === (if factor = -1Z then cls = -1Z
    else (cls = 1Z && 1_501Z <= factor) || (cls = 2Z && 1_000Z <= factor && factor <= 1_500Z) || (cls = 3Z && factor <= 999Z))} = Rock_plain.is_class_def
    factor cls
let (none_better_means @ total) (k : Rock_spec.choices) (r : Rock_plain.texts) (may : Bigint.t list) (l : Rock_spec.aquifer list) (i : Bigint.t) (n :
    Bigint.t) (best : Bigint.t) (cls : Bigint.t) : {this : unit | Rock_plain.none_better k r may l i n best cls === (match l with | [] -> true | a :: rest
    -> let p = Rock_plain.points k r may i a in p <= best && (n <= i || p < best) && (i <> n || (p = best && Rock_plain.is_class a.factor cls)) &&
    Rock_plain.none_better k r may rest (i + 1Z) n best cls)} = Rock_plain.none_better_def k r may l i n best cls
let (another_means @ total) (k : Rock_spec.choices) (r : Rock_plain.texts) (may : Bigint.t list) (l : Rock_spec.aquifer list) (i : Bigint.t) (best :
    Bigint.t) (cls : Bigint.t) : {this : unit | Rock_plain.another k r may l i best cls === (match l with [] -> false | a :: rest -> (Rock_plain.points k
    r may i a = best && not (Rock_plain.is_class a.factor cls)) || Rock_plain.another k r may rest (i + 1Z) best cls)} = Rock_plain.another_def k r may l
    i best cls
let (reaches_means @ total) (l : Rock_spec.aquifer list) (n : Bigint.t) : {this : unit | Rock_plain.reaches l n === (match l with [] -> false | _ ::
    rest -> n = 1Z || (1Z < n && Rock_plain.reaches rest (n - 1Z)))} = Rock_plain.reaches_def l n
let (rock_right_means @ total) (k : Rock_spec.choices) (r : Rock_plain.texts) (may : Bigint.t list) (l : Rock_spec.aquifer list) (a : Bigint.t list) :
    {this : unit | Rock_plain.rock_right k r may l a === (match a with | [ n; best; cls; open_ ] -> Rock_plain.none_better k r may l 1Z n best cls && (if
    n = 0Z then best = 0Z && cls = -1Z else Rock_plain.reaches l n && 1Z <= best) && (if open_ = 1Z then n <> 0Z && Rock_plain.another k r may l 1Z best
    cls else open_ = 0Z && (n = 0Z || not (Rock_plain.another k r may l 1Z best cls))) | _ -> false)} = Rock_plain.rock_right_def k r may l a
let (some_out_means @ total) (low : Bigint.t) (high : Bigint.t) (l : Bigint.t list) : {this : unit | Rock_plain.some_out low high l === (match l with
    [] -> false | v :: rest -> v < low || high < v || Rock_plain.some_out low high rest)} = Rock_plain.some_out_def low high l
let (some_factor_means @ total) (l : Rock_spec.aquifer list) : {this : unit | Rock_plain.some_factor l === (match l with [] -> false | a :: rest ->
    a.factor <= -2Z || 10_001Z <= a.factor || Rock_plain.some_factor rest)} = Rock_plain.some_factor_def l
let (some_text_means @ total) (l : Rock_spec.aquifer list) : {this : unit | Rock_plain.some_text l === (match l with [] -> false | a :: rest ->
    Yield_plain.some_long [ a.principal; a.major; a.age ] || Rock_plain.some_text rest)} = Rock_plain.some_text_def l
let (many_aquifers_means @ total) (l : Rock_spec.aquifer list) (left : Bigint.t) : {this : unit | Rock_plain.many_aquifers l left === (match l with []
    -> left < 0Z | _ :: rest -> Rock_plain.many_aquifers rest (left - 1Z))} = Rock_plain.many_aquifers_def l left
let (rock_long_means @ total) (r : Rock_plain.texts) (l : Rock_spec.aquifer list) (may : Bigint.t list) : {this : unit | Rock_plain.rock_long r l may
    === (Rock_plain.many_aquifers l 1_000_000Z || Yield_plain.is_long may 1_000_000Z || Yield_plain.some_long [ r.of_group; r.of_name; r.of_age ] ||
    Rock_plain.some_text l)} = Rock_plain.rock_long_def r l may
let (pixels_means @ total) (b : Bytes_plain.file) : {this : unit | Potential_plain.pixels b === (Bytes_plain.signed b 24Z)} =
    Potential_plain.pixels_def b
let (density_means @ total) (b : Bytes_plain.file) (p : Bigint.t) : {this : unit | Potential_plain.density b p === (Bytes_plain.signed b (32Z + 11Z *
    p))} = Potential_plain.density_def b p
let (potential_mark_means @ total) (b : Bytes_plain.file) (p : Bigint.t) (k : Bigint.t) : {this : unit | Potential_plain.mark b p k ===
    (Bytes_plain.byte_at b (32Z + 11Z * p + 7Z + k))} = Potential_plain.mark_def b p k
let (region_means @ total) (b : Bytes_plain.file) (p : Bigint.t) : {this : unit | Potential_plain.region b p === (Potential_plain.mark b p 1Z)} =
    Potential_plain.region_def b p
let (fracture_means @ total) (b : Bytes_plain.file) (p : Bigint.t) : {this : unit | Potential_plain.fracture b p === (Potential_plain.mark b p 2Z)} =
    Potential_plain.fracture_def b p
let (rock_means @ total) (b : Bytes_plain.file) (p : Bigint.t) : {this : unit | Potential_plain.rock b p === (Potential_plain.mark b p 3Z)} =
    Potential_plain.rock_def b p
let (far_means @ total) (v : Bigint.t) : {this : unit | Potential_plain.far v === (Bytes_plain.outside (-1_000_000_000_000_000Z) v
    1_000_000_000_000_000Z)} = ()
let (some_mark_means @ total) (b : Bytes_plain.file) (p : Bigint.t) : {this : unit | Potential_plain.some_mark b p === (p < Potential_plain.pixels b
    && ((not (Stdlib.( = ) (Potential_plain.region b p) 0 || Stdlib.( = ) (Potential_plain.region b p) 1) || Stdlib.( < ) 2 (Potential_plain.fracture b p)
    || Stdlib.( < ) 3 (Potential_plain.rock b p)) || Potential_plain.some_mark b (p + 1Z)))} = Potential_plain.some_mark_def b p
let (some_far_means @ total) (b : Bytes_plain.file) (p : Bigint.t) : {this : unit | Potential_plain.some_far b p === (p < Potential_plain.pixels b &&
    ((not (Bytes_plain.gone (Potential_plain.density b p)) && Potential_plain.far (Potential_plain.density b p)) || Potential_plain.some_far b (p + 1Z)))}
    = Potential_plain.some_far_def b p
let (is_given_means @ total) (b : Bytes_plain.file) : {this : unit | Potential_plain.is_given b === (Bytes_plain.signed b 0Z = 1Z)} =
    Potential_plain.is_given_def b
let (wrong_means @ total) (b : Bytes_plain.file) (why : Bigint.t) : {this : unit | Potential_plain.wrong b why === (if why = 1Z then
    Bytes_plain.length b <= 31Z || Bytes_plain.outside 0Z (Bytes_plain.signed b 0Z) 1Z || Potential_plain.pixels b <= -1Z else if why = 51Z then
    1_000_000_001Z <= Potential_plain.pixels b else if why = 2Z then Bytes_plain.length b <> 32Z + 11Z * Potential_plain.pixels b ||
    Potential_plain.some_mark b 0Z else if why = 52Z then Potential_plain.is_given b && (Potential_plain.far (Bytes_plain.signed b 8Z) ||
    Potential_plain.far (Bytes_plain.signed b 16Z)) else if why = 53Z then Potential_plain.is_given b && Bytes_plain.signed b 16Z - Bytes_plain.signed b
    8Z <= -1Z else if why = 54Z then Potential_plain.some_far b 0Z else false)} = Potential_plain.wrong_def b why
let (before_means @ total) (why : Bigint.t) : {this : unit | Potential_plain.before why === (if why = 51Z then 1Z else if why = 2Z then 51Z else if
    why = 52Z then 2Z else if why = 53Z then 52Z else if why = 54Z then 53Z else 0Z)} = Potential_plain.before_def why
let (none_to_means @ total) (b : Bytes_plain.file) (last : Bigint.t) : {this : unit | Potential_plain.none_to b last === (last = 0Z || (not
    (Potential_plain.wrong b 1Z) && (last = 1Z || (not (Potential_plain.wrong b 51Z) && (last = 51Z || (not (Potential_plain.wrong b 2Z) && (last = 2Z ||
    (not (Potential_plain.wrong b 52Z) && (last = 52Z || (not (Potential_plain.wrong b 53Z) && (last = 53Z || not (Potential_plain.wrong b
    54Z))))))))))))} = Potential_plain.none_to_def b last
let (is_refused_means @ total) (b : Bytes_plain.file) (why : Bigint.t) : {this : unit | Potential_plain.is_refused b why === (Potential_plain.wrong b
    why && Potential_plain.none_to b (Potential_plain.before why))} = Potential_plain.is_refused_def b why
let (is_accepted_means @ total) (b : Bytes_plain.file) : {this : unit | Potential_plain.is_accepted b === (Potential_plain.none_to b 54Z)} =
    Potential_plain.is_accepted_def b
let (potential_counts_means @ total) (b : Bytes_plain.file) (p : Bigint.t) : {this : unit | Potential_plain.counts b p === (Stdlib.( = )
    (Potential_plain.region b p) 1 && not (Bytes_plain.gone (Potential_plain.density b p)))} = Potential_plain.counts_def b p
let (all_in_means @ total) (b : Bytes_plain.file) (p : Bigint.t) (lo : Bigint.t) (hi : Bigint.t) : {this : unit | Potential_plain.all_in b p lo hi ===
    (Potential_plain.pixels b <= p || ((not (Potential_plain.counts b p) || (lo <= Potential_plain.density b p && Potential_plain.density b p <= hi)) &&
    Potential_plain.all_in b (p + 1Z) lo hi))} = Potential_plain.all_in_def b p lo hi
let (some_is_means @ total) (b : Bytes_plain.file) (p : Bigint.t) (v : Bigint.t) : {this : unit | Potential_plain.some_is b p v === (p <
    Potential_plain.pixels b && ((Potential_plain.counts b p && Potential_plain.density b p = v) || Potential_plain.some_is b (p + 1Z) v))} =
    Potential_plain.some_is_def b p v
let (none_counts_means @ total) (b : Bytes_plain.file) (p : Bigint.t) : {this : unit | Potential_plain.none_counts b p === (Potential_plain.pixels b
    <= p || (not (Potential_plain.counts b p) && Potential_plain.none_counts b (p + 1Z)))} = Potential_plain.none_counts_def b p
let (limits_right_means @ total) (b : Bytes_plain.file) (r : Potential_plain.range) : {this : unit | Potential_plain.limits_right b r === (match r
    with | Without -> not (Potential_plain.is_given b) && Potential_plain.none_counts b 0Z | Between (lo, hi) -> if Potential_plain.is_given b then lo =
    Bytes_plain.signed b 8Z && hi = Bytes_plain.signed b 16Z else Potential_plain.all_in b 0Z lo hi && Potential_plain.some_is b 0Z lo &&
    Potential_plain.some_is b 0Z hi)} = Potential_plain.limits_right_def b r
let (has_score_means @ total) (lo : Bigint.t) (hi : Bigint.t) (d : Bigint.t) (score : int) : {this : unit | Potential_plain.has_score lo hi d score
    === (match score with 1 -> 1_000Z * d <= (1_000Z * lo + 334Z * (hi - lo)) | 2 -> (1_000Z * lo + 334Z * (hi - lo)) < 1_000Z * d && 1_000Z * d <=
    (1_000Z * lo + 667Z * (hi - lo)) | 3 -> (1_000Z * lo + 334Z * (hi - lo)) < 1_000Z * d && (1_000Z * lo + 667Z * (hi - lo)) < 1_000Z * d | _ -> false)}
    = Potential_plain.has_score_def lo hi d score
let (level_means @ total) (score : int) (rock : int) : {this : unit | Potential_plain.level score rock === (match score, rock with (1 | 2), 1 | 1, 2
    -> 1 | 3, 1 | 1, 3 | 2, 2 -> 2 | _ -> 3)} = Potential_plain.level_def score rock
let (pixel_right_means @ total) (b : Bytes_plain.file) (r : Potential_plain.range) (p : Bigint.t) (v : int) : {this : unit |
    Potential_plain.pixel_right b r p v === (if Stdlib.( <> ) (Potential_plain.region b p) 1 || Bytes_plain.gone (Potential_plain.density b p) || Stdlib.(
    = ) (Potential_plain.fracture b p) 2 || Stdlib.( = ) (Potential_plain.rock b p) 0 then Stdlib.( = ) v 0 else if Stdlib.( = ) (Potential_plain.fracture
    b p) 1 then Stdlib.( = ) v 1 else match r with | Without -> false | Between (lo, hi) -> (Potential_plain.has_score lo hi (Potential_plain.density b p)
    1 && Stdlib.( = ) v (Potential_plain.level 1 (Potential_plain.rock b p))) || (Potential_plain.has_score lo hi (Potential_plain.density b p) 2 &&
    Stdlib.( = ) v (Potential_plain.level 2 (Potential_plain.rock b p))) || (Potential_plain.has_score lo hi (Potential_plain.density b p) 3 && Stdlib.( =
    ) v (Potential_plain.level 3 (Potential_plain.rock b p))))} = Potential_plain.pixel_right_def b r p v
let (potential_all_right_means @ total) (b : Bytes_plain.file) (r : Potential_plain.range) (p : Bigint.t) (out : int list) : {this : unit |
    Potential_plain.all_right b r p out === (match out with [] -> p = Potential_plain.pixels b | v :: rest -> p < Potential_plain.pixels b &&
    Potential_plain.pixel_right b r p v && Potential_plain.all_right b r (p + 1Z) rest)} = Potential_plain.all_right_def b r p out
let (right_means @ total) (b : Bytes_plain.file) (r : Potential_plain.told) : {this : unit | Potential_plain.right b r === (match r with No why ->
    Potential_plain.is_refused b (Bigint.of_int why) | Yes (l, out) -> Potential_plain.is_accepted b && Potential_plain.limits_right b l &&
    Potential_plain.all_right b l 0Z out)} = Potential_plain.right_def b r
let (clart_pixels_means @ total) (b : Bytes_plain.file) : {this : unit | Clart_plain.pixels b === (Bytes_plain.signed b 24Z)} = Clart_plain.pixels_def
    b
let (clart_at_means @ total) (p : Bigint.t) (k : Bigint.t) : {this : unit | Clart_plain.at p k === (32Z + 34Z * p + k)} = ()
let (clart_region_means @ total) (b : Bytes_plain.file) (p : Bigint.t) : {this : unit | Clart_plain.region b p === (Bytes_plain.byte_at b
    (Clart_plain.at p 0Z))} = Clart_plain.region_def b p
let (clart_potential_means @ total) (b : Bytes_plain.file) (p : Bigint.t) : {this : unit | Clart_plain.potential b p === (Bytes_plain.byte_at b
    (Clart_plain.at p 1Z))} = Clart_plain.potential_def b p
let (clart_over_means @ total) (b : Bytes_plain.file) (p : Bigint.t) : {this : unit | Clart_plain.over b p === (Bytes_plain.worth b (Clart_plain.at p
    2Z) 16Z)} = Clart_plain.over_def b p
let (under_means @ total) (b : Bytes_plain.file) (p : Bigint.t) : {this : unit | Clart_plain.under b p === (Bytes_plain.worth b (Clart_plain.at p 18Z)
    16Z)} = Clart_plain.under_def b p
let (clart_some_mark_means @ total) (b : Bytes_plain.file) (p : Bigint.t) : {this : unit | Clart_plain.some_mark b p === (p < Clart_plain.pixels b &&
    (not (Stdlib.( = ) (Clart_plain.region b p) 0 || Stdlib.( = ) (Clart_plain.region b p) 1) || Stdlib.( < ) 3 (Clart_plain.potential b p) ||
    Clart_plain.some_mark b (p + 1Z)))} = Clart_plain.some_mark_def b p
let (some_slope_means @ total) (b : Bytes_plain.file) (p : Bigint.t) : {this : unit | Clart_plain.some_slope b p === (p < Clart_plain.pixels b &&
    ((Clart_plain.under b p <> 0Z && (242_000_000Z * Clart_plain.under b p < Clart_plain.over b p || not (Clart_spec.is_plain (Clart_plain.over b p)
    (Clart_plain.under b p)))) || Clart_plain.some_slope b (p + 1Z)))} = Clart_plain.some_slope_def b p
let (clart_is_given_means @ total) (b : Bytes_plain.file) : {this : unit | Clart_plain.is_given b === (Bytes_plain.signed b 8Z = 1Z)} =
    Clart_plain.is_given_def b
let (clart_wrong_means @ total) (b : Bytes_plain.file) (why : Bigint.t) : {this : unit | Clart_plain.wrong b why === (if why = 1Z then
    Bytes_plain.length b <= 31Z || Bytes_plain.outside 0Z (Bytes_plain.signed b 0Z) 1Z || Bytes_plain.outside 0Z (Bytes_plain.signed b 8Z) 1Z ||
    Clart_plain.pixels b <= -1Z else if why = 61Z then 1_000_000_001Z <= Clart_plain.pixels b else if why = 2Z then Bytes_plain.length b <> 32Z + 34Z *
    Clart_plain.pixels b || Clart_plain.some_mark b 0Z else if why = 62Z then Clart_plain.is_given b && Bytes_plain.outside 0Z (Bytes_plain.signed b 16Z)
    1_000_000Z else if why = 63Z then Clart_plain.some_slope b 0Z else false)} = Clart_plain.wrong_def b why
let (clart_is_refused_means @ total) (b : Bytes_plain.file) (why : Bigint.t) : {this : unit | Clart_plain.is_refused b why === (Clart_plain.wrong b
    why && (why = 1Z || (not (Clart_plain.wrong b 1Z) && (why = 61Z || (not (Clart_plain.wrong b 61Z) && (why = 2Z || (not (Clart_plain.wrong b 2Z) &&
    (why = 62Z || not (Clart_plain.wrong b 62Z)))))))))} = Clart_plain.is_refused_def b why
let (clart_is_accepted_means @ total) (b : Bytes_plain.file) : {this : unit | Clart_plain.is_accepted b === (not (Clart_plain.wrong b 1Z) && not
    (Clart_plain.wrong b 61Z) && not (Clart_plain.wrong b 2Z) && not (Clart_plain.wrong b 62Z) && not (Clart_plain.wrong b 63Z))} =
    Clart_plain.is_accepted_def b
let (clart_counts_means @ total) (b : Bytes_plain.file) (p : Bigint.t) : {this : unit | Clart_plain.counts b p === (Stdlib.( = ) (Clart_plain.region b
    p) 1 && 1Z <= Clart_plain.under b p)} = Clart_plain.counts_def b p
let (none_above_means @ total) (b : Bytes_plain.file) (p : Bigint.t) (m : Clart_plain.slope) : {this : unit | Clart_plain.none_above b p m ===
    (Clart_plain.pixels b <= p || ((not (Clart_plain.counts b p) || Clart_plain.over b p * m.d <= m.n * Clart_plain.under b p) && Clart_plain.none_above b
    (p + 1Z) m))} = Clart_plain.none_above_def b p m
let (clart_some_is_means @ total) (b : Bytes_plain.file) (p : Bigint.t) (m : Clart_plain.slope) : {this : unit | Clart_plain.some_is b p m === (p <
    Clart_plain.pixels b && ((Clart_plain.counts b p && Clart_plain.over b p * m.d = m.n * Clart_plain.under b p) || Clart_plain.some_is b (p + 1Z) m))} =
    Clart_plain.some_is_def b p m
let (steepest_right_means @ total) (b : Bytes_plain.file) (m : Clart_plain.slope) : {this : unit | Clart_plain.steepest_right b m === (1Z <= m.d &&
    (if Clart_plain.is_given b then 100_000_000Z * m.n = Bytes_plain.signed b 16Z * Bytes_plain.signed b 16Z * m.d else Clart_plain.none_above b 0Z m &&
    (m.n = 0Z || Clart_plain.some_is b 0Z m)))} = Clart_plain.steepest_right_def b m
let (class_right_means @ total) (fill : bool) (pot : int) (n : Bigint.t) (d : Bigint.t) (m : Clart_plain.slope) (v : int) : {this : unit |
    Clart_plain.class_right fill pot n d m v === (let t = n * m.d in let u = m.n * d in let low = 100Z * t <= 9Z * u in let gentle = t <= 0Z || 16Z * t <
    u in (Stdlib.( = ) v 5 && not low) || (Stdlib.( = ) v 4 && low && not gentle) || (Stdlib.( = ) v pot && low && gentle && (25Z * t <= u || fill ||
    Stdlib.( = ) pot 2)) || (Stdlib.( = ) v 0 && low && gentle && u < 25Z * t && not fill && Stdlib.( <> ) pot 2))} = Clart_plain.class_right_def fill pot
    n d m v
let (clart_pixel_right_means @ total) (b : Bytes_plain.file) (m : Clart_plain.slope) (p : Bigint.t) (v : int) : {this : unit | Clart_plain.pixel_right
    b m p v === (if Stdlib.( = ) (Clart_plain.region b p) 1 && Stdlib.( <> ) (Clart_plain.potential b p) 0 && Clart_plain.under b p <> 0Z then
    Clart_plain.class_right (Bytes_plain.signed b 0Z = 1Z) (Clart_plain.potential b p) (Clart_plain.over b p) (Clart_plain.under b p) m v else Stdlib.( =
    ) v 255)} = Clart_plain.pixel_right_def b m p v
let (clart_all_right_means @ total) (b : Bytes_plain.file) (m : Clart_plain.slope) (p : Bigint.t) (out : int list) : {this : unit |
    Clart_plain.all_right b m p out === (match out with [] -> p = Clart_plain.pixels b | v :: rest -> p < Clart_plain.pixels b && Clart_plain.pixel_right
    b m p v && Clart_plain.all_right b m (p + 1Z) rest)} = Clart_plain.all_right_def b m p out
let (clart_right_means @ total) (b : Bytes_plain.file) (r : Clart_plain.told) : {this : unit | Clart_plain.right b r === (match r with No why ->
    Clart_plain.is_refused b (Bigint.of_int why) | Yes (m, out) -> Clart_plain.is_accepted b && Clart_plain.steepest_right b m && Clart_plain.all_right b
    m 0Z out)} = Clart_plain.right_def b r
let (number_means @ total) (b : Bytes_plain.file) (n : Bigint.t) : {this : unit | Heights_plain.number b n === (Bytes_plain.signed b (8Z * n))} =
    Heights_plain.number_def b n
let (rows_means @ total) (b : Bytes_plain.file) : {this : unit | Heights_plain.rows b === (Heights_plain.number b 0Z)} = Heights_plain.rows_def b
let (cols_means @ total) (b : Bytes_plain.file) : {this : unit | Heights_plain.cols b === (Heights_plain.number b 1Z)} = Heights_plain.cols_def b
let (east_means @ total) (b : Bytes_plain.file) (r : Bigint.t) : {this : unit | Heights_plain.east b r === (Heights_plain.number b (6Z + r))} =
    Heights_plain.east_def b r
let (south_means @ total) (b : Bytes_plain.file) (r : Bigint.t) : {this : unit | Heights_plain.south b r === (Heights_plain.number b (6Z +
    Heights_plain.rows b + r))} = Heights_plain.south_def b r
let (height_means @ total) (b : Bytes_plain.file) (r : Bigint.t) (c : Bigint.t) : {this : unit | Heights_plain.height b r c ===
    (Bytes_plain.short_signed b (48Z + 16Z * Heights_plain.rows b + 4Z * (Heights_plain.cols b * r + c)))} = Heights_plain.height_def b r c
let (none_means @ total) (v : Bigint.t) : {this : unit | Heights_plain.none v === (v + 1_000_000Z = 0Z)} = ()
let (some_size_means @ total) (b : Bytes_plain.file) (r : Bigint.t) : {this : unit | Heights_plain.some_size b r === (r < Heights_plain.rows b &&
    (Bytes_plain.outside 1_000Z (Heights_plain.east b r) 1_000_000Z || Bytes_plain.outside 1_000Z (Heights_plain.south b r) 1_000_000Z ||
    Heights_plain.some_size b (r + 1Z)))} = Heights_plain.some_size_def b r
let (heights_is_odd_means @ total) (v : Bigint.t) : {this : unit | Heights_plain.is_odd v === (not (Heights_plain.none v) && Bytes_plain.outside
    (-100_000Z) v 1_000_000Z)} = Heights_plain.is_odd_def v
let (some_height_means @ total) (b : Bytes_plain.file) (r : Bigint.t) (c : Bigint.t) (n : Bigint.t) : {this : unit | Heights_plain.some_height b r c n
    === (1Z <= n && (Heights_plain.is_odd (Heights_plain.height b r c) || (if c + 1Z = Heights_plain.cols b then Heights_plain.some_height b (r + 1Z) 0Z
    (n - 1Z) else Heights_plain.some_height b r (c + 1Z) (n - 1Z))))} = Heights_plain.some_height_def b r c n
let (heights_wrong_means @ total) (b : Bytes_plain.file) (why : Bigint.t) : {this : unit | Heights_plain.wrong b why === (if why = 1Z then
    Bytes_plain.length b <= 47Z || Heights_plain.number b 2Z <= -1Z || Heights_plain.number b 3Z <= -1Z || Heights_plain.number b 4Z <= -1Z ||
    Heights_plain.number b 5Z <= -1Z || Bytes_plain.length b <> 48Z + 8Z * Heights_plain.number b 2Z + 8Z * Heights_plain.number b 3Z + 4Z *
    (Heights_plain.number b 5Z * Heights_plain.number b 4Z) else if why = 81Z then Bytes_plain.outside 1Z (Heights_plain.rows b) 40_000Z ||
    Bytes_plain.outside 1Z (Heights_plain.cols b) 40_000Z else if why = 82Z then Heights_plain.number b 2Z <> Heights_plain.rows b || Heights_plain.number
    b 3Z <> Heights_plain.rows b else if why = 83Z then Heights_plain.some_size b 0Z else if why = 84Z then Heights_plain.number b 4Z <>
    Heights_plain.rows b || Heights_plain.number b 5Z <> Heights_plain.cols b else if why = 85Z then Heights_plain.some_height b 0Z 0Z (Heights_plain.cols
    b * Heights_plain.rows b) else false)} = Heights_plain.wrong_def b why
let (heights_is_refused_means @ total) (b : Bytes_plain.file) (why : Bigint.t) : {this : unit | Heights_plain.is_refused b why ===
    (Heights_plain.wrong b why && (why = 1Z || (not (Heights_plain.wrong b 1Z) && (why = 81Z || (not (Heights_plain.wrong b 81Z) && (why = 82Z || (not
    (Heights_plain.wrong b 82Z) && (why = 83Z || (not (Heights_plain.wrong b 83Z) && (why = 84Z || not (Heights_plain.wrong b 84Z)))))))))))} =
    Heights_plain.is_refused_def b why
let (heights_is_accepted_means @ total) (b : Bytes_plain.file) : {this : unit | Heights_plain.is_accepted b === (not (Heights_plain.wrong b 1Z) && not
    (Heights_plain.wrong b 81Z) && not (Heights_plain.wrong b 82Z) && not (Heights_plain.wrong b 83Z) && not (Heights_plain.wrong b 84Z) && not
    (Heights_plain.wrong b 85Z))} = Heights_plain.is_accepted_def b
let (heights_has_means @ total) (b : Bytes_plain.file) (r : Bigint.t) (c : Bigint.t) : {this : unit | Heights_plain.has b r c === (0Z <= r && r <
    Heights_plain.rows b && 0Z <= c && c < Heights_plain.cols b && not (Heights_plain.none (Heights_plain.height b r c)))} = Heights_plain.has_def b r c
let (gradient_means @ total) (first : bool) (before : Bigint.t) (own : Bigint.t) (last : bool) (after : Bigint.t) (length : Bigint.t) : {this : unit |
    Heights_plain.gradient first before own last after length === (match first, last with | true, true -> Over (10Z * (after - before), 2Z * length) |
    false, true -> Over (10Z * (after - own), length) | true, false -> Over (10Z * (own - before), length) | false, false -> Unknown)} =
    Heights_plain.gradient_def first before own last after length
let (to_east_means @ total) (b : Bytes_plain.file) (r : Bigint.t) (c : Bigint.t) : {this : unit | Heights_plain.to_east b r c ===
    (Heights_plain.gradient (Heights_plain.has b r (c - 1Z)) (Heights_plain.height b r (c - 1Z)) (Heights_plain.height b r c) (Heights_plain.has b r (c +
    1Z)) (Heights_plain.height b r (c + 1Z)) (Heights_plain.east b r))} = Heights_plain.to_east_def b r c
let (to_south_means @ total) (b : Bytes_plain.file) (r : Bigint.t) (c : Bigint.t) : {this : unit | Heights_plain.to_south b r c ===
    (Heights_plain.gradient (Heights_plain.has b (r - 1Z) c) (Heights_plain.height b (r - 1Z) c) (Heights_plain.height b r c) (Heights_plain.has b (r +
    1Z) c) (Heights_plain.height b (r + 1Z) c) (Heights_plain.south b r))} = Heights_plain.to_south_def b r c
let (t_right_means @ total) (b : Bytes_plain.file) (r : Bigint.t) (c : Bigint.t) (n : Bigint.t) (d : Bigint.t) : {this : unit | Heights_plain.t_right
    b r c n d === (match Heights_plain.has b r c, Heights_plain.to_east b r c, Heights_plain.to_south b r c with | true, Over (x, e), Over (y, s) -> d =
    Heights_plain.east b r * Heights_plain.south b r * (Heights_plain.east b r * Heights_plain.south b r) && n * (e * e * (s * s)) = (x * x * (s * s) + y
    * y * (e * e)) * d | _ -> n = 0Z && d = 0Z)} = Heights_plain.t_right_def b r c n d
let (heights_value_means @ total) (l : int list) (n : Bigint.t) : {this : unit | Heights_plain.value l n === (if n <= 0Z then 0Z else match l with []
    -> 0Z | v :: rest -> Bigint.of_int v + 256Z * Heights_plain.value rest (n - 1Z))} = Heights_plain.value_def l n
let (heights_behind_means @ total) (l : int list) (n : Bigint.t) : {this : unit | Heights_plain.behind l n === (if n <= 0Z then l else match l with []
    -> [] | _ :: rest -> Heights_plain.behind rest (n - 1Z))} = Heights_plain.behind_def l n
let (are_bytes_means @ total) (l : int list) (n : Bigint.t) : {this : unit | Heights_plain.are_bytes l n === (match l with [] -> n = 0Z | v :: rest ->
    1Z <= n && Stdlib.( <= ) 0 v && Stdlib.( <= ) v 255 && Heights_plain.are_bytes rest (n - 1Z))} = Heights_plain.are_bytes_def l n
let (record_right_means @ total) (b : Bytes_plain.file) (r : Bigint.t) (c : Bigint.t) (l : int list) : {this : unit | Heights_plain.record_right b r c
    l === (Heights_plain.are_bytes l 32Z && Heights_plain.t_right b r c (Heights_plain.value l 16Z) (Heights_plain.value (Heights_plain.behind l 16Z)
    16Z))} = Heights_plain.record_right_def b r c l
let (heights_all_right_means @ total) (b : Bytes_plain.file) (r : Bigint.t) (c : Bigint.t) (out : int list list) : {this : unit |
    Heights_plain.all_right b r c out === (match out with | [] -> r = Heights_plain.rows b && c = 0Z | l :: rest -> r < Heights_plain.rows b &&
    Heights_plain.record_right b r c l && (if c + 1Z = Heights_plain.cols b then Heights_plain.all_right b (r + 1Z) 0Z rest else Heights_plain.all_right b
    r (c + 1Z) rest))} = Heights_plain.all_right_def b r c out
let (heights_right_means @ total) (b : Bytes_plain.file) (r : Heights_plain.told) : {this : unit | Heights_plain.right b r === (match r with No why ->
    Heights_plain.is_refused b (Bigint.of_int why) | Yes out -> Heights_plain.is_accepted b && Heights_plain.all_right b 0Z 0Z out)} =
    Heights_plain.right_def b r
let (choices_of_means @ total) (c : Question_spec.asked_rock) : {this : unit | Plain.choices_of c === ({ Rock_spec.how = c.how_; skip = c.skip_; once
    = c.once_ })} = Plain.choices_of_def c
let (texts_of_means @ total) (c : Question_spec.asked_rock) : {this : unit | Plain.texts_of c === ({ Rock_plain.of_group = c.group; of_name = c.name;
    of_age = c.age_ })} = Plain.texts_of_def c
let (is_wrong_means @ total) (q : Question_spec.question) (why : Bigint.t) : {this : unit | Plain.is_wrong q why === (match q with | Too_many (reason,
    _) -> why = reason | Lengths (g, r, s) -> Stream_plain.stream_wrong g r s why | Map m -> Raster_plain.map_wrong m why | Class c -> if why = 41Z then
    Rock_plain.rock_long (Plain.texts_of c) c.list c.may else if why = 42Z then Rock_plain.some_out (-1_000_000Z) 1_000_000Z c.may else if why = 43Z then
    Rock_plain.some_factor c.list else false | Yields (_, l) -> if why = 71Z then Yield_plain.is_too_long l else if why = 72Z then not
    (Yield_plain.none_unknown l) else false)} = Plain.is_wrong_def q why
let (first_reason_means @ total) (q : Question_spec.question) : {this : unit | Plain.first_reason q === (match q with Too_many (reason, _) -> reason |
    Lengths _ -> 22Z | Map _ -> 32Z | Class _ -> 41Z | Yields _ -> 71Z)} = Plain.first_reason_def q
let (none_before_means @ total) (q : Question_spec.question) (why : Bigint.t) (left : Bigint.t) : {this : unit | Plain.none_before q why left ===
    (left <= 0Z || (not (Plain.is_wrong q (why - 1Z)) && Plain.none_before q (why - 1Z) (left - 1Z)))} = Plain.none_before_def q why left
let (plain_is_refused_means @ total) (q : Question_spec.question) (why : Bigint.t) : {this : unit | Plain.is_refused q why === (Plain.is_wrong q why
    && Plain.none_before q why (why - Plain.first_reason q))} = Plain.is_refused_def q why
let (plain_is_accepted_means @ total) (q : Question_spec.question) : {this : unit | Plain.is_accepted q === (let k = Plain.first_reason q in
    Plain.none_before q (k + 6Z) 6Z)} = Plain.is_accepted_def q
let (is_answer_means @ total) (q : Question_spec.question) (a : Bigint.t list) : {this : unit | Plain.is_answer q a === (match q with | Too_many _ ->
    false | Lengths (g, r, s) -> Stream_plain.stream_right g r s a | Map m -> Raster_plain.map_right m a | Class c -> Rock_plain.rock_right
    (Plain.choices_of c) (Plain.texts_of c) c.may c.list a | Yields (take, l) -> Yield_plain.yields_right take l a)} = Plain.is_answer_def q a
let (says_means @ total) (q : Question_spec.question) (a : Bigint.t list) : {this : unit | Plain.says q a === (match a with | [] -> false | why ::
    rest -> if why = 0Z then Plain.is_accepted q && Plain.is_answer q rest else Plain.is_refused q why && (match q, rest with | Yields (_, l), [ place ]
    -> why = 72Z && 1Z <= place && Yield_plain.is_first_unknown l place | _, [] -> why <> 72Z | _ -> false))} = Plain.says_def q a
let (real_real_means @ total) (n : Bigint.t) : {this : unit | Real_laws.real n === (Vox_real.of_bigint n)} = ()
let (real_value_means @ total) (f : Fraction_spec.fraction) : {this : unit | let it = Real_laws.value f in let d : Bigint.t = f.d in Vox_real.mul it
    (Real_laws.real d) === Real_laws.real f.n} @ ghost = ghost_ (Real_laws.value_is f)
let (square_means @ total) (kx : Bigint.t) (ky : Bigint.t) (p : Region_spec.point) (q : Region_spec.point) : {this : unit | Stream_laws.square kx ky p
    q === (let e = (q.x - p.x) * kx in let n = (q.y - p.y) * ky in e * e + n * n)} = Stream_laws.square_def kx ky p q
let (is_length_means @ total) (q : Bigint.t) (d : Bigint.t) : {this : unit | Stream_laws.is_length q d === (0Z <= d && (d = 0Z || (2Z * d - 1Z) * (2Z
    * d - 1Z) * 1_000_000_000_000_000_000_000_000Z <= 4Z * q) && 4Z * q < (2Z * d + 1Z) * (2Z * d + 1Z) * 1_000_000_000_000_000_000_000_000Z)} =
    Stream_laws.is_length_def q d
let (is_inner_means @ total) (u : Fraction_spec.fraction) (s : Fraction_spec.fraction) (v : Fraction_spec.fraction) : {this : unit |
    Share_laws.is_inner u s v === (Fraction_spec.less u s && Fraction_spec.less s v)} = ()
let (total_means @ total) (l : Share_laws.piece list) (from : Vox_real.t) : {this : unit | Share_laws.total l from === (match l with [] ->
    Real_laws.real 0Z | k :: rest -> Vox_real.add (if k.is_in then Vox_real.sub (Real_laws.value k.upto) from else Real_laws.real 0Z) (Share_laws.total
    rest (Real_laws.value k.upto)))} = Share_laws.total_def l from
let (follow_means @ total) (l : Share_laws.piece list) (from : Vox_real.t) (stop : Vox_real.t) : {this : unit | Share_laws.follow l from stop ===
    (match l with [] -> from === stop | k :: rest -> Vox_real.lt from (Real_laws.value k.upto) && Share_laws.follow rest (Real_laws.value k.upto) stop)} =
    Share_laws.follow_def l from stop
let (said_at_means @ total) (l : Share_laws.piece list) (s : Fraction_spec.fraction) : {this : unit | Share_laws.said_at l s === (match l with [] ->
    Nothing | k :: rest -> if Fraction_spec.less s k.upto then Says k.is_in else if Fraction_spec.less k.upto s then Share_laws.said_at rest s else
    Nothing)} = Share_laws.said_at_def l s
let (agrees_means @ total) (w : Share_laws.said) (b : bool) : {this : unit | Share_laws.agrees w b === (match w with Nothing -> true | Says c -> not
    (Region_spec.differ c b))} = ()
let (zero_means @ total) (u : unit) : {this : unit | Share_laws.zero u === (Fraction_spec.whole 0Z)} = Share_laws.zero_def u
let (one_means @ total) (u : unit) : {this : unit | Share_laws.one u === (Fraction_spec.whole 1Z)} = Share_laws.one_def u
let (is_cutting_means @ total) (l : Share_laws.piece list) : {this : unit | Share_laws.is_cutting l === (Share_laws.follow l (Real_laws.real 0Z)
    (Real_laws.real 1Z))} = Share_laws.is_cutting_def l
let (on_face_means @ total) (f : Raster_laws.face) (b : Raster_spec.sides) (c : Region_spec.point) : {this : unit | Raster_laws.on_face f b c ===
    (match f with West -> c.x = b.west | South -> c.y = b.south | East -> c.x = b.east | North -> c.y = b.north)} = Raster_laws.on_face_def f b c
let (in_box_means @ total) (b : Raster_spec.sides) (c : Region_spec.point) : {this : unit | Raster_laws.in_box b c === (b.west <= c.x && c.x <= b.east
    && b.south <= c.y && c.y <= b.north)} = Raster_laws.in_box_def b c
let (corner_is_means @ total) (k : Raster_laws.ask) (b : Raster_spec.sides) (c : Region_spec.point) : {this : unit | Raster_laws.corner_is k b c ===
    (match k with All -> Raster_laws.in_box b c | On f -> Raster_laws.on_face f b c)} = Raster_laws.corner_is_def k b c
let (both_means @ total) (k : Raster_laws.ask) (a : bool) (b : bool) : {this : unit | Raster_laws.both k a b === (match k with All -> a && b | On _ ->
    a || b)} = ()
let (nothing_means @ total) (k : Raster_laws.ask) : {this : unit | Raster_laws.nothing k === (match k with All -> true | On _ -> false)} = ()
let (path_is_means @ total) (k : Raster_laws.ask) (b : Raster_spec.sides) (p : Region_spec.path) : {this : unit | Raster_laws.path_is k b p === (match
    p with [] -> Raster_laws.nothing k | c :: rest -> Raster_laws.both k (Raster_laws.corner_is k b c) (Raster_laws.path_is k b rest))} =
    Raster_laws.path_is_def k b p
let (part_is_means @ total) (k : Raster_laws.ask) (b : Raster_spec.sides) (p : Region_spec.part) : {this : unit | Raster_laws.part_is k b p === (match
    p with [] -> Raster_laws.nothing k | r :: rest -> Raster_laws.both k (Raster_laws.path_is k b r) (Raster_laws.part_is k b rest))} =
    Raster_laws.part_is_def k b p
let (region_is_means @ total) (k : Raster_laws.ask) (b : Raster_spec.sides) (l : Region_spec.region) : {this : unit | Raster_laws.region_is k b l ===
    (match l with [] -> Raster_laws.nothing k | p :: rest -> Raster_laws.both k (Raster_laws.part_is k b p) (Raster_laws.region_is k b rest))} =
    Raster_laws.region_is_def k b l
let (outlines_are_means @ total) (k : Raster_laws.ask) (b : Raster_spec.sides) (l : Raster_spec.outline list) : {this : unit |
    Raster_laws.outlines_are k b l === (match l with [] -> Raster_laws.nothing k | o :: rest -> Raster_laws.both k (Raster_laws.region_is k b o.parts)
    (Raster_laws.outlines_are k b rest))} = Raster_laws.outlines_are_def k b l
let (is_count_means @ total) (e : Raster_spec.ends) (length : Bigint.t) (s : Bigint.t) (n : Bigint.t) : {this : unit | Raster_laws.is_count e length s
    n === (match e with Cut -> n * s <= length && length < (n + 1Z) * s | Whole -> (n - 1Z) * s < length && length <= n * s)} = Raster_laws.is_count_def e
    length s n
let (is_laid_means @ total) (m : Raster_spec.map) (b : Raster_spec.sides) (g : Raster_spec.grid) : {this : unit | Raster_laws.is_laid m b g ===
    (Raster_laws.outlines_are All b m.outlines && Raster_laws.outlines_are (On West) b m.outlines && Raster_laws.outlines_are (On South) b m.outlines &&
    Raster_laws.outlines_are (On East) b m.outlines && Raster_laws.outlines_are (On North) b m.outlines && g.left = b.west && g.top = b.north && (let s :
    Bigint.t = g.side in s = m.pixel_side && Raster_laws.is_count m.ends (b.north - b.south) s g.rows && Raster_laws.is_count m.ends (b.east - b.west) s
    g.cols))} = Raster_laws.is_laid_def m b g
let (square_of_means @ total) (g : Raster_spec.grid) (r : Bigint.t) (c : Bigint.t) : {this : unit | Touch_laws.square_of g r c === (let k : Bigint.t =
    g.side in { w = g.left + c * k; e = g.left + (c + 1Z) * k; s = g.top - (r + 1Z) * k; n = g.top - r * k })} = Touch_laws.square_of_def g r c
let (is_within_means @ total) (q : Touch_laws.square) (z : Region_spec.spot) : {this : unit | Touch_laws.is_within q z === (let k : Bigint.t = z.size
    in q.w * k < z.sx && z.sx < q.e * k && q.s * k < z.sy && z.sy < q.n * k)} = Touch_laws.is_within_def q z
let (is_share_means @ total) (f : Fraction_spec.fraction) : {this : unit | Touch_laws.is_share f === (let d : Bigint.t = f.d in 0Z <= f.n && f.n <=
    d)} = Touch_laws.is_share_def f
let (point_at_means @ total) (e : Region_spec.edge) (f : Fraction_spec.fraction) : {this : unit | Touch_laws.point_at e f === (Stream_spec.at_share
    e.a e.b f)} = Touch_laws.point_at_def e f
let (none_fits_means @ total) (k : Rock_spec.choices) (r : Rock_plain.texts) (may : Bigint.t list) (l : Rock_spec.aquifer list) (i : Bigint.t) : {this
    : unit | Rock_laws.none_fits k r may l i === (match l with [] -> true | a :: rest -> (Rock_plain.match_ k r a <= 0Z || not (Rock_plain.allowed may i))
    && Rock_laws.none_fits k r may rest (i + 1Z))} = Rock_laws.none_fits_def k r may l i
let (goes_means @ total) (g : Bigint.t) (a : Bigint.t) : {this : unit | Clart_laws.goes g a === (1Z <= g && a mod g = 0Z)} = Clart_laws.goes_def g a
let (same_means @ total) (m : Clart_plain.slope) (k : Clart_plain.slope) : {this : unit | Clart_laws.same m k === (m.Clart_plain.n * k.Clart_plain.d =
    k.Clart_plain.n * m.Clart_plain.d)} = ()
