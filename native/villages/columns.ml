(* The columns of the tables as arrays, for the passes of [Keyed]. *)
open Values
open Tables

type name =
  | Row_village | Row_count of int | Row_gap of int | Row_known of int
  | Overlap_watershed | Overlap_village | Overlap_area
  | Work_villages_one | Work_villages_two | Near_one | Near_two
  | Body_watersheds_one | Body_villages_one | Place | One

let[@def] read : tables @ immutable total -> (name -> (int -> int) @ total stateless) @ total stateless = fun t n i ->
  match n with
  | Row_village -> row_village t i
  | Row_count c -> ((row_count t) c) i
  | Row_gap c -> ((row_gap t) c) i
  | Row_known c -> ((row_known t) c) i
  | Overlap_watershed -> overlap_watershed t i
  | Overlap_village -> overlap_village t i
  | Overlap_area -> overlap_area t i
  | Work_villages_one -> pair_one t.work_villages i
  | Work_villages_two -> pair_two t.work_villages i
  | Near_one -> pair_one t.near i
  | Near_two -> pair_two t.near i
  | Body_watersheds_one -> pair_one t.body_watersheds i
  | Body_villages_one -> pair_one t.body_villages i
  | Place -> Figures.place i
  | One -> By_key.one i

let[@def] is_column : tables @ immutable total -> (name -> (int -> int -> bool) @ total stateless) @ total stateless = fun t c i v -> v = ((read t) c) i

(* An array that is long enough to begin each array of the code with. *)
let[@def transparent] has_room (t : tables) (p : int iarray) =
  Iarray.length t.rows <= Iarray.length p && Iarray.length t.overlaps <= Iarray.length p
  && Iarray.length t.works < Iarray.length p && Iarray.length t.work_villages <= Iarray.length p
  && Iarray.length t.bodies < Iarray.length p && Iarray.length t.body_watersheds <= Iarray.length p && Iarray.length t.body_villages <= Iarray.length p
  && Iarray.length t.points < Iarray.length p && Iarray.length t.near <= Iarray.length p
  && Iarray.length t.villages < Iarray.length p && Iarray.length t.watersheds < Iarray.length p && 8 <= Iarray.length p
  && (10_000 < Iarray.length t.villages || 800 * Iarray.length t.villages + 800 <= Iarray.length p)
  && (10_000 < Iarray.length t.watersheds || 800 * Iarray.length t.watersheds + 800 <= Iarray.length p)

(* [n] places of a column. *)
let (column @ total) (room : int iarray) (t : tables) (c : name) (n : {n : int | 0 <= n && n <= Iarray.length room}) : {a : int iarray | Iarray.length a = n && Fill.every ((is_column t) c) a 0 n} =
  Fill.tabulate ((is_column t) c) n (fun i -> let v = ((read t) c) i in ghost_ (is_column_def t c i v); v) (Keyed.space room n)

let (at @ total) (t : tables) (c : name) (a : int iarray) (i : {i : int | 0 <= i && i < Iarray.length a && Fill.every ((is_column t) c) a 0 (Iarray.length a)}) :
    {u : unit | match c with
      | Row_village -> item a i = row_village t i
      | Row_count c -> item a i = ((row_count t) c) i
      | Row_gap c -> item a i = ((row_gap t) c) i
      | Row_known c -> item a i = ((row_known t) c) i
      | Overlap_watershed -> item a i = overlap_watershed t i
      | Overlap_village -> item a i = overlap_village t i
      | Overlap_area -> item a i = overlap_area t i
      | Work_villages_one -> item a i = pair_one t.work_villages i
      | Work_villages_two -> item a i = pair_two t.work_villages i
      | Near_one -> item a i = pair_one t.near i
      | Near_two -> item a i = pair_two t.near i
      | Body_watersheds_one -> item a i = pair_one t.body_watersheds i
      | Body_villages_one -> item a i = pair_one t.body_villages i
      | Place -> item a i = Figures.place i
      | One -> item a i = By_key.one i} =
  Fill.every_at ((is_column t) c) a i 0 (Iarray.length a); is_column_def t c i (Iarray.Refined.get a i); item_def a i; read_def t c i
