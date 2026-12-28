(* The numbers that a question is written with: the other way round than question_spec.ml, which reads them. put_laws.ml proves that a line is
   read as a question exactly when it is the line that this question is written with. *)
open Bigint
open Letters_spec
open Region_spec
open Question_spec

let[@def] rec put (l : t list) (onto : t list) : t list = match l with [] -> onto | v :: rest -> v :: put rest onto
let[@def] put_words (w : words) (onto : t list) : t list = match w with Gone -> -1Z :: onto | Text l -> length l :: put l onto
let[@def] rec put_texts (l : words list) (onto : t list) : t list = match l with [] -> onto | w :: rest -> put_words w (put_texts rest onto)
let[@def] rec put_aquifers (l : Rock_spec.aquifer list) (onto : t list) : t list =
  match l with
  | [] -> onto
  | a :: rest -> put_words a.Rock_spec.principal (put_words a.Rock_spec.major (put_words a.Rock_spec.age (a.Rock_spec.factor :: put_aquifers rest onto)))

let[@def] rec put_corners (p : path) (onto : t list) : t list = match p with [] -> onto | c :: rest -> c.x :: c.y :: put_corners rest onto
let[@def] rec paths (l : part) : t = match l with [] -> 0Z | _ :: rest -> 1Z + paths rest
let[@def] rec put_paths (l : part) (onto : t list) : t list = match l with [] -> onto | p :: rest -> corners p :: put_corners p (put_paths rest onto)
let[@def] rec parts (l : region) : t = match l with [] -> 0Z | _ :: rest -> 1Z + parts rest
let[@def] rec put_parts (l : region) (onto : t list) : t list = match l with [] -> onto | p :: rest -> paths p :: put_paths p (put_parts rest onto)
let[@def] rec outlines (l : Raster_spec.outline list) : t = match l with [] -> 0Z | _ :: rest -> 1Z + outlines rest
let[@def] rec put_outlines (l : Raster_spec.outline list) (onto : t list) : t list =
  match l with [] -> onto | o :: rest -> o.Raster_spec.value :: parts o.Raster_spec.parts :: put_parts o.Raster_spec.parts (put_outlines rest onto)
let[@def] rec streams (l : Stream_spec.stream list) : t = match l with [] -> 0Z | _ :: rest -> 1Z + streams rest
let[@def] rec put_streams (l : Stream_spec.stream list) (onto : t list) : t list =
  match l with [] -> onto | s :: rest -> s.Stream_spec.order :: paths s.Stream_spec.paths :: put_paths s.Stream_spec.paths (put_streams rest onto)

let[@def] mark (b : bool) : t = if b then 1Z else 0Z
let[@def] line_of (q : question) : t list =
  match q with
  | Too_many (_, l) -> l
  | Lengths (g, r, s) ->
    2Z :: g.Stream_spec.kx :: g.Stream_spec.ky :: g.Stream_spec.area :: g.Stream_spec.times :: (size_of_region r + Stream_spec.size_of_streams s)
    :: parts r :: put_parts r (streams s :: put_streams s [])
  | Map m ->
    3Z :: m.Raster_spec.pixel_side :: mark (match m.Raster_spec.ends with Raster_spec.Cut -> false | Raster_spec.Whole -> true)
    :: mark (match m.Raster_spec.take with Raster_spec.Centre -> false | Raster_spec.Touched -> true) :: Raster_spec.size_of_outlines m.Raster_spec.outlines
    :: outlines m.Raster_spec.outlines :: put_outlines m.Raster_spec.outlines []
  | Class c ->
    4Z :: mark (match c.how_ with Rock_spec.Word -> false | Rock_spec.Part -> true) :: mark c.skip_ :: mark c.once_
    :: put_words c.group (put_words c.name (put_words c.age_ (Rock_spec.aquifers c.list :: put_aquifers c.list (length c.may :: put c.may []))))
  | Yields (take, l) -> 7Z :: mark (match take with Yield_spec.Top -> false | Yield_spec.Middle -> true) :: Yield_spec.how_many l :: put_texts l []

(* A question that says of itself that it has too many lines, outlines, parts, rings and corners is not read further. All others are read to
   their end. *)
let[@def] is_whole (q : question) : bool =
  match q with
  | Too_many (why, l) ->
    (match l with
     | section :: _ :: a :: b :: c :: d ->
       (why = 21Z && section = 2Z && (match d with total :: _ -> 100_000_000Z < total | [] -> false))
       || (why = 31Z && section = 3Z && 0Z <= a && a <= 1Z && 0Z <= b && b <= 1Z && 100_000_000Z < c)
     | _ -> false)
  | Lengths (_, r, s) -> size_of_region r + Stream_spec.size_of_streams s <= 100_000_000Z
  | Map m -> Raster_spec.size_of_outlines m.Raster_spec.outlines <= 100_000_000Z
  | Class _ | Yields _ -> true
