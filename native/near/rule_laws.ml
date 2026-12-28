(* Sections 3 to 6 of the rule: the definition says what plain_rules.ml says. *)
open Bigint
open Shape_spec
open Rule_spec
open Plain_shapes
open Plain_bodies
open Plain_rules
open Shape_laws
open Body_laws

(* What shows a figure to be right. *)
type shown = { i : t; v : place; why : common }
let (shown @ total) (i : t) (v : place) : {s : shown | s.i = i && s.v === v} = { i; v; why = Of_sides (0Z, 0Z) }

(* {1 Refused lines and features} *)

let rec (lines_told @ total) (u : t) (lines : runs list) (any : any @ ghost) : {s : shown | line_refused u lines (lines_fault u lines) s.i s.v any} @ real =
  let f = ghost_ (lines_fault u lines) in
  ghost_ (lines_fault_def u lines);
  match lines with
  | [] -> let s = shown 0Z nowhere in ghost_ (line_refused_def u lines f s.i s.v any; item_def lines any.n'); s
  | l :: rest ->
    let v = shape_told u (Line l) (ghost_ any.v') in
    if shape_fault u (Line l) <> 0Z then begin
      let s = shown 0Z v in ghost_ (line_refused_def u lines f s.i s.v any; item_def lines 0Z; item_def lines any.n'); s end
    else begin
      let any' = ghost_ { any with n' = any.n' - 1Z } in let z = lines_told u rest any' in let s = shown (z.i + 1Z) z.v in
      ghost_ (line_refused_def u lines f s.i s.v any; line_refused_def u rest (lines_fault u rest) z.i z.v any'; item_def lines s.i; item_def lines any.n'; item_def rest z.i;
        shape_refused_def u (Line l) 0Z v any.v'; shape_refused_def u (Line l) 0Z s.v any.v'); s
    end
let rec (features_told @ total) (u : t) (l : feature list) (any : any @ ghost) : {s : shown | feature_refused u l (features_fault u l) s.i s.v any} @ real =
  let f = ghost_ (features_fault u l) in
  ghost_ (features_fault_def u l);
  match l with
  | [] -> let s = shown 0Z nowhere in ghost_ (feature_refused_def u l f s.i s.v any; item_def l any.n'); s
  | g :: rest ->
    let v = shape_told u g.shape (ghost_ any.v') in
    if shape_fault u g.shape <> 0Z then begin
      let s = shown 0Z v in ghost_ (feature_refused_def u l f s.i s.v any; item_def l 0Z; item_def l any.n'); s end
    else begin
      let any' = ghost_ { any with n' = any.n' - 1Z } in let z = features_told u rest any' in let s = shown (z.i + 1Z) z.v in
      ghost_ (feature_refused_def u l f s.i s.v any; feature_refused_def u rest (features_fault u rest) z.i z.v any'; item_def l s.i; item_def l any.n'; item_def rest z.i;
        shape_refused_def u g.shape 0Z v any.v'; shape_refused_def u g.shape 0Z s.v any.v'); s
    end

(* {1 Section 3} *)

let rec (lines_touch @ total) (body : outline) (lines : runs list) (any : any @ ghost) : {s : shown | touches_says body lines (flag (on_lines body lines)) s.i s.why any} @ real =
  let b = ghost_ (on_lines body lines) in let f = ghost_ (flag b) in
  ghost_ (on_lines_def body lines; flag_def b);
  match lines with
  | [] -> let s = shown 0Z nowhere in ghost_ (touches_says_def body lines f s.i s.why any; item_def lines any.n'); s
  | l :: rest ->
    if touches body (Line l) then begin
      let s = { i = 0Z; v = nowhere; why = touches_told body (Line l) } in ghost_ (touches_says_def body lines f s.i s.why any; item_def lines 0Z); s end
    else begin
      let any' = ghost_ { any with n' = any.n' - 1Z } in let z = lines_touch body rest any' in let s = { z with i = z.i + 1Z } in
      ghost_ (flag_def (on_lines body rest); touches_says_def body lines f s.i s.why any; touches_says_def body rest (flag (on_lines body rest)) z.i z.why any'; item_def lines s.i; item_def lines any.n'; item_def rest z.i;
        no_touch_told body (Line l) any.v' any.in' any.i' any.j'); s
    end

(* {1 Section 4} *)

(* The square of the distance of feature [i], when it counts and is near. *)
let[@def] near_square (k : scales) (u : t) (limit : t) (unnamed : unnamed) (body : outline) (l : feature list) (i : t) : square option =
  match item l i with
  | None -> None
  | Some f ->
    if (match unnamed with Skip -> f.f1 = -1Z && f.f2 = -1Z | Accept -> false) then None
    else (match distance k body f.shape with Some d -> if in_metres limit u d then Some d else None | None -> None)
(* What [match_says] says, with the distance as the definition finds it. *)
let[@def] match_fits (k : scales) (u : t) (limit : t) (pick : pick) (unnamed : unnamed) (body : outline) (l : feature list) (m : match_ option) (j : t) : bool @ ghost = ghost_ (
  let other = near_square k u limit unnamed body l j in
  match m with
  | None -> other === None
  | Some m ->
    item l m.index === Some m.feature && near_square k u limit unnamed body l m.index === Some m.far
    && (match other with
        | None -> true
        | Some e -> (match pick with First -> m.index <= j | Nearest -> at_least e m.far && (m.index <= j || not (at_least m.far e)))))

let (metres_are @ total) (limit : t) (u : t) (d : square) : {v : unit | Stdlib.( = ) (within limit u d) (in_metres limit u d)} =
  within_def limit u d; Number_spec.within_def limit u d.above d.below; in_metres_def limit u d;
  let _ : {v : unit | limit * 1000Z * u = 1000Z * limit * u} = () in ()
(* The square of a feature that counts and is near, as the definition finds it. *)
let[@def] seen_square (k : scales) (u : t) (limit : t) (unnamed : unnamed) (body : outline) (f : feature) : square option =
  if not (counts unnamed f) then None else (match distance k body f.shape with None -> None | Some d -> if within limit u d then Some d else None)
let (square_is @ total) (k : scales) (u : t) (limit : t) (unnamed : unnamed) (body : outline) (l : feature list) (i : t) :
    {v : unit | near_square k u limit unnamed body l i === (match item l i with Some f -> seen_square k u limit unnamed body f | None -> None)
      && (match near_square k u limit unnamed body l i with Some d -> is_square d | None -> true)} =
  near_square_def k u limit unnamed body l i;
  match item l i with
  | None -> ()
  | Some f -> seen_square_def k u limit unnamed body f; counts_def unnamed f; let _ = distance_told k body f.shape in good_def (distance k body f.shape);
    (match distance k body f.shape with Some d -> metres_are limit u d | None -> ())

(* [m] is the match among the first [n] features of the whole list [l]. *)
let[@def] so_far (k : scales) (u : t) (limit : t) (pick : pick) (unnamed : unnamed) (body : outline) (l : feature list) (n : t) (m : match_ option) (j : t) : bool @ ghost = ghost_ (
  let other = if j < n then near_square k u limit unnamed body l j else None in
  match m with
  | None -> other === None
  | Some m ->
    0Z <= m.index && m.index < n && item l m.index === Some m.feature && near_square k u limit unnamed body l m.index === Some m.far
    && (match other with None -> true | Some e -> (match pick with First -> m.index <= j | Nearest -> at_least e m.far && (m.index <= j || not (at_least m.far e)))))

(* What is left of [l] after its first [n] items. *)
let[@def] rec from (l : 'a list) (n : t) : 'a list = if n <= 0Z then l else match l with [] -> [] | _ :: rest -> from rest (n - 1Z)
let rec (from_next @ total) (l : feature list) (n : {n : t | 0Z <= n}) (j : t) :
    {u : unit | match from l n with [] -> j < n || item l j === None | f :: rest -> item l n === Some f && from l (n + 1Z) === rest} =
  from_def l n; from_def l (n + 1Z); item_def l n; item_def l j; 
  match l with [] -> () | _ :: rest -> if n = 0Z then from_def rest 0Z else from_next rest (n - 1Z) (j - 1Z)
let (strictly @ total) (a : {a : square | is_square a}) (b : {b : square | is_square b && at_least a b}) (c : {c : square | is_square c && at_least b c && not (at_least c b)}) : {u : unit | at_least a c && not (at_least c a)} =
  through a b c; if at_least c a then through c a b else ()

let (one_more @ total) (k : scales) (u : t) (limit : t) (pick : pick) (unnamed : unnamed) (body : outline) (l : feature list) (n : {n : t | 0Z <= n}) (f : {f : feature | item l n === Some f}) (j : t)
    (best : {b : match_ option | so_far k u limit pick unnamed body l n b j}) :
    {v : unit | so_far k u limit pick unnamed body l (n + 1Z)
        (if not (counts unnamed f) then best else match distance k body f.shape with None -> best | Some d -> if within limit u d && better pick best d then Some { index = n; feature = f; far = d } else best) j} =
  let next = (if not (counts unnamed f) then best else match distance k body f.shape with None -> best | Some d -> if within limit u d && better pick best d then Some { index = n; feature = f; far = d } else best) in
  so_far_def k u limit pick unnamed body l n best j; so_far_def k u limit pick unnamed body l (n + 1Z) next j;
  square_is k u limit unnamed body l n; seen_square_def k u limit unnamed body f; square_is k u limit unnamed body l j;
  (match best with Some b -> square_is k u limit unnamed body l b.index | None -> ());
  match near_square k u limit unnamed body l n with
  | None -> ()
  | Some d ->
    better_def pick best d; itself d;
    (match best with
     | None -> ()
     | Some b -> closer_is d b.far; at_least_def d b.far; at_least_def b.far d;
       (match near_square k u limit unnamed body l j with Some e -> if closer d b.far then (if at_least e b.far then strictly e b.far d else ()) else () | None -> ()))
let rec (matches_are @ total) (k : scales) (u : t) (limit : t) (pick : pick) (unnamed : unnamed) (body : outline) (l : feature list) (n : {n : t | 0Z <= n}) (rest : {r : feature list | r === from l n}) (j : t)
    (best : {b : match_ option | so_far k u limit pick unnamed body l n b j}) : {v : unit | match_fits k u limit pick unnamed body l (match_from k u limit pick unnamed body n rest best) j} =
  match_from_def k u limit pick unnamed body n rest best; from_next l n j;
  match rest with
  | [] -> so_far_def k u limit pick unnamed body l n best j; match_fits_def k u limit pick unnamed body l best j; near_square_def k u limit unnamed body l j
  | f :: later ->
    one_more k u limit pick unnamed body l n f j best;
    let next = (if not (counts unnamed f) then best else match distance k body f.shape with None -> best | Some d -> if within limit u d && better pick best d then Some { index = n; feature = f; far = d } else best) in
    matches_are k u limit pick unnamed body l (n + 1Z) later j next
let (match_told @ total) (k : scales) (u : t) (limit : t) (pick : pick) (unnamed : unnamed) (body : outline) (l : feature list) (j : t) :
    {v : unit | match_fits k u limit pick unnamed body l (match_from k u limit pick unnamed body 0Z l None) j} =
  from_def l 0Z; so_far_def k u limit pick unnamed body l 0Z None j; near_square_def k u limit unnamed body l j; item_def l j;
  (match l with [] -> () | _ -> ()); matches_are k u limit pick unnamed body l 0Z l j None
(* A list that is not there gives no match. *)
let (absent_gives_none @ total) (k : scales) (u : t) (limit : t) (pick : pick) (unnamed : unnamed) (body : outline) : {v : unit | match_from k u limit pick unnamed body 0Z [] None === None} = match_from_def k u limit pick unnamed body 0Z [] None
let (kind_told @ total) (partial : partial) (rivers : features) (canals : features) (river : {m : match_ option | not (is_absent rivers) || m === None}) (canal : {m : match_ option | not (is_absent canals) || m === None}) :
    {v : unit | kind_says partial (not (is_absent rivers)) (not (is_absent canals)) river canal (kind_of partial rivers canals river canal)} =
  kind_of_def partial rivers canals river canal; is_plain_def partial; kind_says_def partial (not (is_absent rivers)) (not (is_absent canals)) river canal (kind_of partial rivers canals river canal)

(* The distance of feature [j] and what shows it. *)
let (gap_of @ total) (k : scales) (body : outline) (l : feature list) (j : t) (x : any @ ghost) :
    {g : gap | match item l j with Some f -> g.apart_by === distance k body f.shape && gap_says k body f.shape g x | None -> true} @ real =
  match item l j with
  | Some f -> let g = { apart_by = distance k body f.shape; how = distance_is k body f.shape (ghost_ x.v') (ghost_ x.in') (ghost_ x.i') (ghost_ x.j') } in ghost_ (gap_says_def k body f.shape g x); g
  | None -> { apart_by = None; how = Of_sides (0Z, 0Z) }
let (match_shown @ total) (k : scales) (u : t) (limit : t) (pick : pick) (unnamed : unnamed) (body : outline) (l : feature list) (j : t) (x : any)
    (g : {g : gap | match item l j with Some f -> g.apart_by === distance k body f.shape && gap_says k body f.shape g x | None -> true}) :
    {v : unit | match_says k u limit pick unnamed body l (match_from k u limit pick unnamed body 0Z l None) j g x} =
  let m = match_from k u limit pick unnamed body 0Z l None in
  match_told k u limit pick unnamed body l j; match_fits_def k u limit pick unnamed body l m j; match_says_def k u limit pick unnamed body l m j g x;
  near_square_def k u limit unnamed body l j; when_near_def limit u g; (match item l j with Some f -> is_skipped_def unnamed f | None -> ());
  match m with Some m -> near_square_def k u limit unnamed body l m.index; is_skipped_def unnamed m.feature | None -> ()
