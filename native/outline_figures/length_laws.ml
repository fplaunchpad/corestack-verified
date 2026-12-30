(* Laws of section 3 for a reader: about outlines with any number of parts, holes and corners. build.sh says those of the answer once more for the line that is given out. *)
open Bigint
open Land_spec
open Plain
open Round_spec
open Round_plain
open Answer_plain

(* {1 What is added to the length} *)

let (some_length @ total) (kx : t) (ky : t) (a : Area_spec.corner) (b : Area_spec.corner) : {u : unit | 0Z <= length_between kx ky a b && (not (a === b) || length_between kx ky a b = 0Z)} =
  length_between_def kx ky a b; let p = { In_streams.Region_spec.x = a.Area_spec.x; y = a.Area_spec.y } in let q = { In_streams.Region_spec.x = b.Area_spec.x; y = b.Area_spec.y } in
  let s = In_streams.Stream_laws.square kx ky p q in In_streams.Stream_laws.length_is kx ky p q; In_streams.Stream_laws.is_length_def s (In_streams.Stream_spec.length_of kx ky p q); In_streams.Stream_laws.square_def kx ky p q;
  let d = In_streams.Stream_spec.length_of kx ky p q in if d = 0Z then () else (let _ : {u : unit | 1Z <= (2Z * d - 1Z) * (2Z * d - 1Z)} = () in ())
let rec (some_lengths @ total) (kx : t) (ky : t) (from : ring) (upto : ring) : {u : unit | 0Z <= lengths_between kx ky from upto} =
  lengths_between_def kx ky from upto; match from with [] -> () | a :: f -> (match upto with [] -> () | b :: u -> some_length kx ky a b; some_lengths kx ky f u)
let (some_way @ total) (kx : t) (ky : t) (r : ring) : {u : unit | 0Z <= length_around kx ky r} = length_around_def kx ky r; match r with [] -> () | a :: _ -> some_lengths kx ky r (following a r)
let rec (ring_length_adds @ total) (kx : t) (ky : t) (i : t) (h : ring) (p : part) : {u : unit | match with_ring i h p with None -> true | Some m -> length_of_rings kx ky m = length_of_rings kx ky p + length_around kx ky h} =
  with_ring_def i h p; length_of_rings_def kx ky p; if i = 1Z then length_of_rings_def kx ky (h :: p)
  else match p with [] -> () | r :: s -> ring_length_adds kx ky (i - 1Z) h s; (match with_ring (i - 1Z) h s with None -> () | Some m -> length_of_rings_def kx ky (r :: m))
let rec (part_length_adds @ total) (kx : t) (ky : t) (i : t) (p : part) (o : outline) : {u : unit | match with_part i p o with None -> true | Some m -> length_of_parts kx ky m = length_of_parts kx ky o + length_of_rings kx ky p} =
  with_part_def i p o; length_of_parts_def kx ky o; if i = 1Z then length_of_parts_def kx ky (p :: o)
  else match o with [] -> () | q :: r -> part_length_adds kx ky (i - 1Z) p r; (match with_part (i - 1Z) p r with None -> () | Some m -> length_of_parts_def kx ky (q :: m))
let rec (hole_length_adds @ total) (kx : t) (ky : t) (j : t) (i : t) (h : ring) (o : outline) : {u : unit | match with_hole j i h o with None -> true | Some m -> length_of_parts kx ky m = length_of_parts kx ky o + length_around kx ky h} =
  with_hole_def j i h o; length_of_parts_def kx ky o;
  match o with
  | [] -> ()
  | p :: s ->
    if j = 1Z then (if i <= 1Z then () else begin ring_length_adds kx ky i h p; match with_ring i h p with None -> () | Some q -> length_of_parts_def kx ky (q :: s) end)
    else begin hole_length_adds kx ky (j - 1Z) i h s; match with_hole (j - 1Z) i h s with None -> () | Some m -> length_of_parts_def kx ky (p :: m) end
let rec (corner_changes @ total) (kx : t) (ky : t) (first : Area_spec.corner) (i : t) (c : Area_spec.corner) (r : ring) :
    {u : unit | match with_corner i c r, corner_at i r with
      | Some m, Some a -> let b = corner_behind first i r in lengths_between kx ky m (following first m) + length_between kx ky a b = lengths_between kx ky r (following first r) + length_between kx ky a c + length_between kx ky c b
      | None, None -> true | _ -> false} =
  with_corner_def i c r; corner_at_def i r; corner_behind_def first i r; following_def first r; lengths_between_def kx ky r (following first r);
  match r with
  | [] -> ()
  | a :: s ->
    if i = 1Z then begin
      let m = a :: c :: s in following_def first m; lengths_between_def kx ky m (following first m); following_def first (c :: s); lengths_between_def kx ky (c :: s) (following first (c :: s)) end
    else begin
      corner_changes kx ky first (i - 1Z) c s;
      match with_corner (i - 1Z) c s with
      | None -> ()
      | Some n -> let m = a :: n in following_def first m; lengths_between_def kx ky m (following first m); with_corner_def (i - 1Z) c s; (match s, n with b :: _, d :: _ -> ignore (b : Area_spec.corner); ignore (d : Area_spec.corner) | _ -> ()) end
(* Behind corner [i] of a ring a new corner takes the edge from there to the next corner away, and adds the two from there to the new one and on to the next. *)
let (corner_told @ total) (kx : t) (ky : t) (i : t) (c : Area_spec.corner) (r : ring) :
    {u : unit | match r with [] -> true | first :: _ ->
      (match with_corner i c r, corner_at i r with
       | Some m, Some a -> let b = corner_behind first i r in length_around kx ky m + length_between kx ky a b = length_around kx ky r + length_between kx ky a c + length_between kx ky c b
           && (not (a === c) || length_around kx ky m = length_around kx ky r)
       | None, None -> true | _ -> false)} =
  length_around_def kx ky r; with_corner_def i c r;
  match r with
  | [] -> ()
  | first :: _ -> corner_changes kx ky first i c r; (match with_corner i c r, corner_at i r with Some m, Some a -> length_around_def kx ky m; some_length kx ky a c | _ -> ())

(* {1 The compactness} *)

(* The number is the one for which this holds, whatever number for pi between the two bounds is taken. [p] is the length and [a] the area. *)
let (larger_area @ total) (p : {p : t | Round_laws.length_ p}) (a : {a : t | 1Z <= a}) (b : {b : t | a <= b}) (j : {j : t | is_compactness p a j}) (k : {k : t | is_compactness p b k}) : {u : unit | k <= j} =
  is_compactness_def p a j; is_compactness_def p b k; if j < k then begin
    surely_fits_def p b k; surely_not_def p a (j + 1Z); pi_below_def (); let x = 2Z * (j + 1Z) - 1Z in let y = 2Z * k - 1Z in squared_def x; squared_def y; squared_def p; Round_laws.squares x y; let s = x * x in let r = y * y in
    Round_laws.times s r a; let _ : {u : unit | r * a <= r * b} = () in let v = s * a in let w = r * b in let _ : {u : unit | v <= w && 0Z <= v} = () in let _ : {u : unit | v * 1_000_000Z * pi_below () <= w * 1_000_000Z * (pi_below () + 1Z)} = () in () end else ()
let (longer_way @ total) (p : {p : t | 0Z <= p}) (q : {q : t | p <= q}) (a : {a : t | 1Z <= a}) (j : {j : t | is_compactness p a j}) (k : {k : t | is_compactness q a k}) : {u : unit | j <= k} =
  is_compactness_def p a j; is_compactness_def q a k; if k < j then begin
    surely_fits_def p a j; surely_not_def q a (k + 1Z); pi_below_def (); ten85_def (); let x = 2Z * (k + 1Z) - 1Z in let y = 2Z * j - 1Z in squared_def x; squared_def y; squared_def p; squared_def q; Round_laws.squares x y; Round_laws.squares p q;
    let s = x * x in let r = y * y in Round_laws.times s r a; let v = s * a in let w = r * a in let _ : {u : unit | v <= w && 0Z <= v} = () in let _ : {u : unit | v * 1_000_000Z * pi_below () <= w * 1_000_000Z * (pi_below () + 1Z)} = () in () end else ()

(* {1 The answer} *)

let[@def transparent] fine (q : basin) : bool = basin_refusal q = 0Z
let (told @ total) (q : {q : basin | fine q}) :
    {u : unit | match basin_answer q with
      | k :: Some reason :: Some mm :: area :: east :: north :: Some kx :: Some ky :: [] ->
        let p = length_of_parts kx ky q.rim in Round_laws.length_ p && is_nearest p 1_000Z mm && is_area_of q area && is_compact p area k reason
        && (match Body_spec.scales_of q.rim with None -> false | Some s -> kx = s.Body_spec.kx && ky = s.Body_spec.ky && east === Some s.Body_spec.east && north === Some s.Body_spec.north)
      | _ -> false} =
  let a = basin_answer q in Round_laws.basin_refusal_is q; Round_laws.basin_is q a; basin_told_def q a; basin_answer_def q; Round_laws.length_small q.rim;
  match Body_spec.scales_of q.rim with
  | None -> ()
  | Some s -> let p = land_length s.Body_spec.kx s.Body_spec.ky q.rim in Round_laws.parts_are s.Body_spec.kx s.Body_spec.ky q.rim; Cell_spec.put_def (compact_cell p (area_used q)) [ Some (Cell_spec.nearest p 1_000Z); area_used q; Some s.Body_spec.east; Some s.Body_spec.north; Some s.Body_spec.kx; Some s.Body_spec.ky ]
(* Only the outline, the way the area is chosen and the area that is chosen matter: with `drawn` the stored one changes nothing, and a stored one that is the drawn one gives the same answer. *)
let (stored_plays_no_part @ total) (q : basin) (v : t option) (w : t option) : {u : unit | basin_answer (with_stored 1Z v q) === basin_answer (with_stored 1Z w q)} =
  let a = with_stored 1Z v q in let b = with_stored 1Z w q in with_stored_def 1Z v q; with_stored_def 1Z w q; basin_answer_def a; basin_answer_def b; area_used_def a; area_used_def b
let (stored_is_drawn @ total) (q : {q : basin | q.area = 1Z}) (v : t option) :
    {u : unit | match basin_answer q with _ :: _ :: _ :: area :: _ -> not (v === area) || basin_answer (with_stored 0Z v q) === basin_answer q | _ -> true} =
  let b = with_stored 0Z v q in with_stored_def 0Z v q; basin_answer_def q; basin_answer_def b; area_used_def q; area_used_def b;
  match Body_spec.scales_of q.rim with
  | None -> ()
  | Some s -> let p = land_length s.Body_spec.kx s.Body_spec.ky q.rim in Cell_spec.put_def (compact_cell p (area_used q)) [ Some (Cell_spec.nearest p 1_000Z); area_used q; Some s.Body_spec.east; Some s.Body_spec.north; Some s.Body_spec.kx; Some s.Body_spec.ky ]
(* A larger stored area never gives a larger number. *)
let (stored_larger @ total) (q : basin) (v : {v : t | 1Z <= v}) (w : {w : t | v <= w && fine (with_stored 0Z (Some w) q) && fine (with_stored 0Z (Some v) q)}) :
    {u : unit | match basin_answer (with_stored 0Z (Some v) q), basin_answer (with_stored 0Z (Some w) q) with Some j :: _, Some k :: _ -> k <= j | _ -> false} =
  let a = with_stored 0Z (Some v) q in let b = with_stored 0Z (Some w) q in with_stored_def 0Z (Some v) q; with_stored_def 0Z (Some w) q; told a; told b;
  match basin_answer a, basin_answer b with
  | k :: Some r :: _ :: area :: _ :: _ :: Some kx :: Some ky :: [], k' :: Some r' :: _ :: area' :: _ ->
    is_area_of_def a area; is_area_of_def b area'; let p = length_of_parts kx ky q.rim in is_compact_def p area k r; is_compact_def p area' k' r'; Villages_plain.no_value_def k; Villages_plain.no_value_def k';
    (match k, k' with Some k, Some k' -> larger_area p v w k k' | _ -> ())
  | _ -> ()

(* {1 The reply to the line of a question} *)

let (reply_is @ total) (q : basin) :
    {u : unit | let a = Question_spec.reply (Asked_form.asked (Asked_form.Round q)) in basin_refusal q = Question_spec.refusal (Asked_form.Round q) && (if fine q then a === Some 0Z :: basin_answer q else a === [ Some (basin_refusal q) ] && not (out a 0Z === Some 0Z))} =
  let s = Asked_form.Round q in Reading.question_back s; Question_spec.reply_def (Asked_form.asked s); Question_spec.answered_def s; Question_spec.refusal_def s; Question_spec.answer_def s; Cell_spec.refuse_def (basin_refusal q);
  out_def (Question_spec.reply (Asked_form.asked s)) 0Z
let (area_of_fine @ total) (q : {q : basin | fine q}) : {u : unit | 0Z <= q.area && q.area <= 1Z} = basin_refusal_def q; in__def 0Z q.area 1Z
