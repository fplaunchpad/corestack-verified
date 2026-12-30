(* Laws of the answers of section 6 on rivers of any number of lines, parts and edges. The length of each river in the answer is the whole number of mm nearest to the sum over one list, in which every edge
   of every line with its name stands once: from a corner of a part to the next one, with its length and its share in the outline. So nothing is left out and nothing counts twice, whatever the
   number of lines, parts or edges, and whether two of them are equal. The outline that native/recharge gets has every part, ring and corner of the question. And the scales in the answer are
   those at the latitude in the answer. *)
open Bigint
open Land_spec
open Plain
open Body_plain
open Villages_plain
open Rivers_spec
open Rivers_plain

(* {1 The list of all edges of a river} *)

type side = { from_ : Area_spec.corner; to_ : Area_spec.corner }
let[@def] rec way_sides (r : ring) (rest : side list) : side list = match r with [] -> rest | a :: s -> (match s with [] -> rest | b :: _ -> { from_ = a; to_ = b } :: way_sides s rest)
let[@def] rec ways_sides (p : ring list) (rest : side list) : side list = match p with [] -> rest | r :: s -> way_sides r (ways_sides s rest)
let[@def] rec name_sides (name : In_texts.Cell_spec.bag) (l : line list) : side list =
  match l with [] -> [] | x :: r -> if compared x.name name = 0Z then ways_sides x.ways (name_sides name r) else name_sides name r
let[@def] rec summed (o : outline) (kx : t) (ky : t) (l : side list) : exact = match l with [] -> none () | e :: r -> together (edge_length o kx ky e.from_ e.to_) (summed o kx ky r)

let rec (way_summed @ total) (o : outline) (kx : t) (ky : t) (r : ring) (rest : side list) :
    {u : unit | summed o kx ky (way_sides r rest) === together (way_length o kx ky r) (summed o kx ky rest)} =
  way_sides_def r rest; way_length_def o kx ky r; let x = summed o kx ky rest in Rivers_laws.none_first x;
  match r with
  | [] -> ()
  | a :: s ->
    (match s with
     | [] -> way_length_def o kx ky []
     | b :: _ -> way_summed o kx ky s rest; let e = edge_length o kx ky a b in summed_def o kx ky ({ from_ = a; to_ = b } :: way_sides s rest); Rivers_laws.regrouped e (way_length o kx ky s) x)
let rec (ways_summed @ total) (o : outline) (kx : t) (ky : t) (p : ring list) (rest : side list) :
    {u : unit | summed o kx ky (ways_sides p rest) === together (ways_length o kx ky p) (summed o kx ky rest)} =
  ways_sides_def p rest; ways_length_def o kx ky p; let x = summed o kx ky rest in Rivers_laws.none_first x;
  match p with [] -> () | r :: s -> ways_summed o kx ky s rest; way_summed o kx ky r (ways_sides s rest); Rivers_laws.regrouped (way_length o kx ky r) (ways_length o kx ky s) x
let rec (name_summed @ total) (o : outline) (kx : t) (ky : t) (name : In_texts.Cell_spec.bag) (l : line list) : {u : unit | summed o kx ky (name_sides name l) === named_length o kx ky name l} =
  name_sides_def name l; named_length_def o kx ky name l; summed_def o kx ky [];
  match l with [] -> () | x :: r -> name_summed o kx ky name r; ways_summed o kx ky x.ways (name_sides name r); Rivers_laws.both_ways (ways_length o kx ky x.ways) (named_length o kx ky name r)

(* {1 Each river of an answer} *)

(* [a] begins with the first line and the length of a river; those of river [i] say what the list of its edges gives. *)
let[@def] rec river_said (b : basin) (kx : t) (ky : t) (i : t) (a : t option list) : bool =
  match a with
  | Some first :: Some v :: r ->
    if i <= 0Z then (match line_at first b.lines with None -> false | Some x -> let f = summed b.rim kx ky (name_sides x.name b.lines) in is_nearest f.up (f.down * 1_000Z) v)
    else river_said b kx ky (i - 1Z) r
  | _ -> false
[@@decreases if i <= 0Z then 0Z else i]
let rec (told_said @ total) (b : basin) (kx : t) (ky : t) (c : t) (before : line option) (a : {a : t option list | rivers_told b kx ky c before a}) (i : {i : t | 0Z <= i && i < c}) : {u : unit | river_said b kx ky i a} =
  rivers_told_def b kx ky c before a; river_said_def b kx ky i a;
  match a with
  | Some first :: Some _ :: r -> (match line_at first b.lines with None -> () | Some x -> if i = 0Z then name_summed b.rim kx ky x.name b.lines else told_said b kx ky (c - 1Z) (Some x) r (i - 1Z))
  | _ -> ()
[@@decreases i]
(* River [i] of the answer, counted from 0, and the scales. *)
let (every_edge_counts @ total) (b : {b : basin | Asked_form.is_said (Asked_form.Rivers b)}) (i : {i : t | 0Z <= i}) :
    {u : unit | match Question_spec.reply (Asked_form.asked (Asked_form.Rivers b)) with
      | Some z :: a -> z <> 0Z || (match a with
        | Some c :: r -> (match from_place (2Z * c + lakes_in b.lakes) r with
          | _ :: Some north :: Some kx :: Some ky :: [] -> are_scales north (Some kx) (Some ky) && (c <= i || river_said b kx ky i r)
          | _ -> false)
        | _ -> false)
      | _ -> false} =
  Reply_laws.basin_reply b;
  if basin_refusal b = 0Z then begin
    Rivers_laws.basin_refusal_is b; Asked_form.is_said_def (Asked_form.Rivers b); Rule_laws.names_said b.lines; let m = basin_answer b in Rivers_laws.basin_is b m; basin_told_def b m; without_scales_def b;
    match m with
    | Some c :: r ->
      (match from_place (2Z * c + lakes_in b.lakes) r with
       | _ :: north :: Some kx :: Some ky :: [] -> let o = Handed.land_of b.rim in has_scales_def o; near_to_def o 2Z north; Body_laws.middle_is o 2Z north; if i < c then told_said b kx ky c None r i else ()
       | _ -> ())
    | _ -> () end
  else ()

(* {1 The outline on its way to native/recharge} *)

let[@def] rec ring_back (p : In_streams.Region_spec.path) : ring = match p with [] -> [] | c :: s -> { Area_spec.x = c.In_streams.Region_spec.x; y = c.In_streams.Region_spec.y } :: ring_back s
let[@def] rec part_back (l : In_streams.Region_spec.path list) : part = match l with [] -> [] | p :: s -> ring_back p :: part_back s
let[@def] rec outline_back (r : In_streams.Region_spec.region) : outline = match r with [] -> [] | p :: s -> part_back p :: outline_back s
let rec (ring_kept @ total) (r : ring) : {u : unit | ring_back (way_points r) === r} = way_points_def r; ring_back_def (way_points r); match r with [] -> () | _ :: s -> ring_kept s
let rec (part_kept @ total) (p : part) : {u : unit | part_back (way_paths p) === p} = way_paths_def p; part_back_def (way_paths p); match p with [] -> () | r :: s -> ring_kept r; part_kept s
let rec (outline_kept @ total) (o : outline) : {u : unit | outline_back (land_region o) === o} = land_region_def o; outline_back_def (land_region o); match o with [] -> () | p :: s -> part_kept p; outline_kept s

(* {1 What is refused}  A question of section 6 is answered just when none of these holds, and there is no other reason. The limits stand here a further time. *)

let[@def] rec name_too_long (l : line list) : bool = match l with [] -> false | x :: r -> (match x.name with In_texts.Cell_spec.Blank -> false | In_texts.Cell_spec.Full s -> 1_000Z < many s) || name_too_long r
let[@def] rec called_too_long (l : lake list) : bool = match l with [] -> false | x :: r -> (match x.called with In_texts.Cell_spec.Blank -> false | In_texts.Cell_spec.Full s -> 1_000Z < many s) || called_too_long r
let rec (lines_named @ total) (l : line list) : {u : unit | name_too_long l === some_line_long l} = name_too_long_def l; some_line_long_def l; match l with [] -> () | x :: r -> name_long_def x.name; lines_named r
let rec (lakes_called @ total) (l : lake list) : {u : unit | called_too_long l === some_lake_long l} = called_too_long_def l; some_lake_long_def l; match l with [] -> () | x :: r -> name_long_def x.called; lakes_called r
let (refused_when @ total) (b : {b : basin | Asked_form.is_said (Asked_form.Rivers b)}) :
    {u : unit | match Question_spec.reply (Asked_form.asked (Asked_form.Rivers b)) with
      | Some z :: a ->
        let size = 1_000_000Z < many b.lines || 1_000_000Z < many b.lakes || 100_000_000Z < Land_plain.things_of b.rim + things_of_lines b.lines + things_of_lakes b.lakes || name_too_long b.lines || called_too_long b.lakes in
        z = (if size then 12Z else if some_line_far b.lines || some_lake_far b.lakes || Land_plain.some_far b.rim then 13Z else if has_scales (Handed.land_of b.rim) then 0Z else 14Z) && (z = 0Z || a === [])
      | _ -> false} =
  Reply_laws.basin_reply b; Rivers_laws.basin_refusal_is b; basin_too_much_def b; basin_out_of_range_def b; without_scales_def b; lines_named b.lines; lakes_called b.lakes; Rivers_laws.lines_are b.lines; Rivers_laws.lakes_all b.lakes; Land_laws.land_things b.rim
