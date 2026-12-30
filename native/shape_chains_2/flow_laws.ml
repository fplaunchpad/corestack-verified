(* Three laws of the answers of section 6; a reviewer of this folder wrote and proved the first two. A part that is cut in two at one of its corners gives the same answer: so no count of parts or corners, no closed part and no edge that was there
   before has an effect. And the river of a single edge has the length and the share of native/recharge, in whole mm: so nothing stands between that step and the answer.
   And the area of a polygon, wherever it stands in the list, is the whole number nearest to what native/overlaps gives for all of it and all of the outline. *)
open Bigint
open Land_spec
open Plain
open Rivers_spec
open Rivers_plain

(* {1 A part that is cut}  The corners [r] and then [s], and [first], a part and [later]. *)

let[@def] rec corners_then (r : ring) (s : ring) : ring = match r with [] -> s | c :: m -> c :: corners_then m s
let[@def] rec parts_then (p : ring list) (q : ring list) : ring list = match p with [] -> q | r :: m -> r :: parts_then m q
let[@def] rec lines_then (l : line list) (m : line list) : line list = match l with [] -> m | x :: r -> x :: lines_then r m
type place_of_cut = { front : line list; name_ : In_texts.Cell_spec.bag; first : ring list; r : ring; c : Area_spec.corner; s : ring; later : ring list; behind : line list }
let[@def] in_one (w : place_of_cut) : line list = lines_then w.front ({ name = w.name_; ways = parts_then w.first (corners_then w.r (w.c :: w.s) :: w.later) } :: w.behind)
let[@def] in_two (w : place_of_cut) : line list = lines_then w.front ({ name = w.name_; ways = parts_then w.first (corners_then w.r [ w.c ] :: (w.c :: w.s) :: w.later) } :: w.behind)

let rec (path_cut @ total) (g : In_streams.Stream_spec.ground) (e : In_streams.Region_spec.edge list list) (from : In_streams.Region_spec.point) (r : ring) (c : Area_spec.corner) (s : ring) (f : In_streams.Fraction_spec.fraction) :
    {u : unit | In_streams.Stream_spec.path_sum g e from (way_points (corners_then r (c :: s))) f
      === In_streams.Stream_spec.path_sum g e from (way_points (corners_then r [ c ])) (In_streams.Stream_spec.path_sum g e (point_of c) (way_points s) f)} =
  corners_then_def r (c :: s); corners_then_def r [ c ]; way_points_def (corners_then r (c :: s)); way_points_def (corners_then r [ c ]); way_points_def []; point_of_def c;
  let rest = In_streams.Stream_spec.path_sum g e (point_of c) (way_points s) f in
  In_streams.Stream_spec.path_sum_def g e from (way_points (corners_then r (c :: s))) f; In_streams.Stream_spec.path_sum_def g e from (way_points (corners_then r [ c ])) rest;
  match r with [] -> In_streams.Stream_spec.path_sum_def g e (point_of c) [] rest | d :: m -> point_of_def d; path_cut g e (point_of d) m c s f
let (part_cut @ total) (g : In_streams.Stream_spec.ground) (e : In_streams.Region_spec.edge list list) (r : ring) (c : Area_spec.corner) (s : ring) (later : ring list) (f : In_streams.Fraction_spec.fraction) :
    {u : unit | In_streams.Stream_spec.paths_sum g e (way_paths (corners_then r (c :: s) :: later)) f === In_streams.Stream_spec.paths_sum g e (way_paths (corners_then r [ c ] :: (c :: s) :: later)) f} =
  let one = corners_then r (c :: s) in let two = corners_then r [ c ] in let l = later in let m = (c :: s) :: l in
  way_paths_def (one :: l); way_paths_def (two :: m); way_paths_def m; way_points_def one; way_points_def two; way_points_def (c :: s); corners_then_def r (c :: s); corners_then_def r [ c ]; way_points_def []; point_of_def c;
  In_streams.Stream_spec.paths_sum_def g e (way_paths (one :: l)) f; In_streams.Stream_spec.paths_sum_def g e (way_paths (two :: m)) f; In_streams.Stream_spec.paths_sum_def g e (way_paths m) f;
  let rest = In_streams.Stream_spec.paths_sum g e (way_paths l) f in
  match r with [] -> In_streams.Stream_spec.path_sum_def g e (point_of c) [] (In_streams.Stream_spec.path_sum g e (point_of c) (way_points s) rest) | d :: k -> point_of_def d; path_cut g e (point_of d) k c s rest
let rec (parts_cut @ total) (g : In_streams.Stream_spec.ground) (e : In_streams.Region_spec.edge list list) (first : ring list) (r : ring) (c : Area_spec.corner) (s : ring) (later : ring list) (f : In_streams.Fraction_spec.fraction) :
    {u : unit | In_streams.Stream_spec.paths_sum g e (way_paths (parts_then first (corners_then r (c :: s) :: later))) f
      === In_streams.Stream_spec.paths_sum g e (way_paths (parts_then first (corners_then r [ c ] :: (c :: s) :: later))) f} =
  let one = corners_then r (c :: s) :: later in let two = corners_then r [ c ] :: (c :: s) :: later in parts_then_def first one; parts_then_def first two;
  match first with
  | [] -> part_cut g e r c s later f
  | p :: m -> parts_cut g e m r c s later f; way_paths_def (p :: parts_then m one); way_paths_def (p :: parts_then m two);
    In_streams.Stream_spec.paths_sum_def g e (way_paths (p :: parts_then m one)) f; In_streams.Stream_spec.paths_sum_def g e (way_paths (p :: parts_then m two)) f
let[@def] with_front (w : place_of_cut) (l : line list) : place_of_cut = { front = l; name_ = w.name_; first = w.first; r = w.r; c = w.c; s = w.s; later = w.later; behind = w.behind }
let rec (river_cut @ total) (g : In_streams.Stream_spec.ground) (e : In_streams.Region_spec.edge list list) (key : t list) (w : place_of_cut) (l : line list) :
    {u : unit | let v = with_front w l in river_length g e key (in_one v) === river_length g e key (in_two v) && line_keys (in_one v) === line_keys (in_two v)} =
  let v = with_front w l in with_front_def w l; in_one_def v; in_two_def v;
  let one = { name = w.name_; ways = parts_then w.first (corners_then w.r (w.c :: w.s) :: w.later) } in let two = { name = w.name_; ways = parts_then w.first (corners_then w.r [ w.c ] :: (w.c :: w.s) :: w.later) } in
  lines_then_def l (one :: w.behind); lines_then_def l (two :: w.behind); river_length_def g e key (in_one v); river_length_def g e key (in_two v); line_keys_def (in_one v); line_keys_def (in_two v);
  match l with [] -> parts_cut g e w.first w.r w.c w.s w.later (river_length g e key w.behind) | x :: m -> river_cut g e key w m; with_front_def w m; in_one_def (with_front w m); in_two_def (with_front w m)
let rec (rivers_cut @ total) (g : In_streams.Stream_spec.ground) (e : In_streams.Region_spec.edge list list) (keys : t list list) (w : place_of_cut) (names : t list list) (rest : t option list) :
    {u : unit | rivers_out g e keys (in_one w) names rest === rivers_out g e keys (in_two w) names rest} =
  rivers_out_def g e keys (in_one w) names rest; rivers_out_def g e keys (in_two w) names rest;
  match names with [] -> () | k :: m -> rivers_cut g e keys w m rest; river_cut g e k w w.front; with_front_def w w.front
let (answer_cut @ total) (rim : outline) (lakes : lake list) (w : place_of_cut) : {u : unit | basin_answer { rim; lines = in_one w; lakes } === basin_answer { rim; lines = in_two w; lakes }} =
  let a = { rim; lines = in_one w; lakes } in let b = { rim; lines = in_two w; lakes } in basin_answer_def a; basin_answer_def b;
  match Body_spec.scales_of rim with
  | None -> ()
  | Some k -> let g = scale_of k in let e = In_streams.Region_spec.edges_of (land_region rim) in river_cut g e [] w w.front; with_front_def w w.front; let keys = line_keys (in_one w) in
    rivers_cut g e keys w (In_texts.Rule_spec.sorted keys) (lakes_out rim lakes [ Some k.Body_spec.east; Some k.Body_spec.north; Some k.Body_spec.kx; Some k.Body_spec.ky ])

(* {1 The same of what is given for a question} *)

let (basin_reply @ total) (q : {q : basin | Asked_form.is_said (Asked_form.Rivers q)}) :
    {u : unit | let r = Question_spec.reply (Asked_form.asked (Asked_form.Rivers q)) in if basin_refusal q = 0Z then r === Some 0Z :: basin_answer q else r === [ Some (basin_refusal q) ]} =
  let a = Asked_form.Rivers q in Reading.question_back a; Question_spec.reply_def (Asked_form.asked a); Question_spec.answered_def a; Question_spec.answer_def a; Question_spec.refusal_def a; Cell_spec.refuse_def (basin_refusal q)
let (cut_said @ total) (rim : outline) (lakes : lake list) (w : {w : place_of_cut | Asked_form.is_said (Asked_form.Rivers { rim; lines = in_one w; lakes }) && Asked_form.is_said (Asked_form.Rivers { rim; lines = in_two w; lakes })}) :
    {u : unit | match Question_spec.reply (Asked_form.asked (Asked_form.Rivers { rim; lines = in_one w; lakes })), Question_spec.reply (Asked_form.asked (Asked_form.Rivers { rim; lines = in_two w; lakes })) with
      | Some x :: a, Some y :: b -> x <> 0Z || y <> 0Z || a === b | _ -> false} =
  basin_reply { rim; lines = in_one w; lakes }; basin_reply { rim; lines = in_two w; lakes }; answer_cut rim lakes w

(* {1 One edge} *)

let (one_edge @ total) (rim : outline) (lakes : lake list) (name : In_texts.Cell_spec.bag) (p : Area_spec.corner) (q : {q : Area_spec.corner | Asked_form.is_said (Asked_form.Rivers { rim; lines = [ { name; ways = [ [ p; q ] ] } ]; lakes })}) :
    {u : unit | match Question_spec.reply (Asked_form.asked (Asked_form.Rivers { rim; lines = [ { name; ways = [ [ p; q ] ] } ]; lakes })) with
      | Some z :: a -> z <> 0Z || (match a with
        | Some c :: Some i :: Some v :: _ -> 1Z <= c && i = 1Z && (match from_place (2Z * c + lakes_in lakes + 1Z) a with
          | _ :: _ :: Some kx :: Some ky :: [] ->
            let s = In_streams.Stream_spec.share (In_streams.Region_spec.edges_of (land_region rim)) (point_of p) (point_of q) in let d : t = s.In_streams.Fraction_spec.d in
            is_nearest (In_streams.Stream_spec.length_of kx ky (point_of p) (point_of q) * s.In_streams.Fraction_spec.n) (d * 1_000Z) v
          | _ -> false)
        | _ -> false)
      | _ -> false} =
  let x = { name; ways = [ [ p; q ] ] } in let l = [ x ] in let b = { rim; lines = l; lakes } in basin_reply b; 
  if basin_refusal b = 0Z then begin
    Rivers_laws.basin_refusal_is b; Asked_form.is_said_def (Asked_form.Rivers b); Rule_laws.names_said l; Rivers_laws.all_said_def l; Rivers_laws.compared_is name name; In_texts.Sort.one_of (In_texts.Words_spec.name_key name) (In_texts.Words_spec.name_key name); let m = basin_answer b in Rivers_laws.basin_is b m; basin_told_def b m; all_have_rivers_def b (match m with Some c :: _ -> c | _ -> 0Z) (match m with _ :: r -> r | [] -> []) l;
    match m with
    | Some c :: r ->
      Rivers_laws.lakes_are rim lakes [] [ None ]; has_river_def b c r name; from_place_def (2Z * c + lakes_in lakes + 1Z) m;
      (match from_place (2Z * c + lakes_in lakes) r with
       | _ :: _ :: Some kx :: Some ky :: [] ->
         rivers_told_def b kx ky c None r;
         (match r with
          | Some i :: _ ->
            line_at_def i l; line_at_def (i - 1Z) []; named_length_def rim kx ky name l; named_length_def rim kx ky name []; none_def ();
            let e = edge_length rim kx ky p q in edge_length_def rim kx ky p q; let w = [ p; q ] in ways_length_def rim kx ky [ w ]; ways_length_def rim kx ky []; way_length_def rim kx ky w; way_length_def rim kx ky [ q ]; way_length_def rim kx ky [];
            Rivers_laws.none_first e; Rivers_laws.none_first (none ())
          | _ -> ())
       | _ -> ())
    | _ -> () end
  else ()

(* {1 One polygon} *)

(* The polygon behind the first [i]. *)
let[@def] rec lake_at (i : t) (l : lake list) : lake option = match l with [] -> None | x :: r -> if i = 0Z then Some x else lake_at (i - 1Z) r
let rec (lake_told @ total) (o : outline) (l : lake list) (a : {a : t option list | lakes_told o l a}) (i : {i : t | 0Z <= i}) :
    {u : unit | match lake_at i l with None -> true | Some x -> (match Answer_plain.value_at i a with
      | Some v -> let f = Area_spec.shared Area_spec.Steps (Areas_plain.hundredth ()) x.shore o in is_nearest f.Area_spec.n f.Area_spec.d v | None -> false)} =
  lakes_told_def o l a; lake_at_def i l; Answer_plain.value_at_def i a; Answer_plain.behind_def i a;
  match l with [] -> () | _ :: r -> (match a with [] -> () | _ :: b -> if i = 0Z then () else begin lake_told o r b (i - 1Z); Answer_plain.value_at_def (i - 1Z) b end)
let (one_polygon @ total) (b : {b : basin | Asked_form.is_said (Asked_form.Rivers b)}) (i : {i : t | 0Z <= i}) :
    {u : unit | match Question_spec.reply (Asked_form.asked (Asked_form.Rivers b)) with
      | Some z :: a -> z <> 0Z || (match a, lake_at i b.lakes with
        | _, None -> true
        | Some c :: a, Some x -> (match Answer_plain.value_at i (from_place (2Z * c) a) with
          | Some v -> let f = Area_spec.shared Area_spec.Steps (Areas_plain.hundredth ()) x.shore b.rim in is_nearest f.Area_spec.n f.Area_spec.d v | None -> false)
        | _ -> false)
      | _ -> false} =
  basin_reply b;
  if basin_refusal b = 0Z then begin
    Rivers_laws.basin_refusal_is b; Asked_form.is_said_def (Asked_form.Rivers b); Rule_laws.names_said b.lines; let m = basin_answer b in Rivers_laws.basin_is b m; basin_told_def b m;
    match m with Some c :: a -> lake_told b.rim b.lakes (from_place (2Z * c) a) i | _ -> () end
  else ()
