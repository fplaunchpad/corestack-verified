(* What is refused of a shape, its centre and the flat map: the definition says what plain_bodies.ml says. *)
open Bigint
open Shape_spec
open Plain_shapes
open Plain_bodies
open Shape_laws

(* {1 Whole numbers near a fraction} *)

let (divided @ total) (a : t) (b : {b : t | 0Z < b}) : {u : unit | b * (a / b) <= a && a < b * (a / b) + b} = ()
let (nearest_is @ total) (n : t) (d : {d : t | 0Z < d}) : {u : unit | rounds n d (Number_spec.nearest n d)} =
  Number_spec.nearest_def n d; let r = Number_spec.nearest n d in rounds_def n d r; divided (2Z * n + d) (2Z * d);
  let _ : {u : unit | 2Z * d * r = 2Z * r * d} = () in ()

let rec (between_is @ total) (n : t) (low : {l : t | 0Z <= l && l * l <= n}) (high : {h : t | low < h && n < h * h}) : {u : unit | let r = root_between n low high in 0Z <= r && r * r <= n && n < (r + 1Z) * (r + 1Z)} =
  root_between_def n low high;
  if high <= low + 1Z then () else begin let middle = (low + high) / 2Z in if middle * middle <= n then between_is n middle high else between_is n low middle end
[@@decreases high - low]
let (root_is @ total) (n : {n : t | 0Z <= n}) : {u : unit | Number_spec.is_root n (root n)} =
  root_def n; Number_spec.is_root_def n (root n); let _ : {u : unit | n < (n + 1Z) * (n + 1Z)} = () in between_is n 0Z (n + 1Z)

let (times_up @ total) (a : t) (b : {b : t | a <= b}) (d : {d : t | 0Z <= d}) : {u : unit | a * d <= b * d} = ()
let (squares_order @ total) (a : {a : t | 0Z <= a}) (b : {b : t | a <= b}) : {u : unit | a * a <= b * b} = times_up a b a; times_up a b b
let (nearest_root_is @ total) (n : {n : t | 0Z <= n}) (d : {d : t | 0Z < d}) : {u : unit | rounds_root n d (nearest_root n d) && Number_spec.is_nearest_root n d (nearest_root n d)} =
  let s = 4Z * n / d in let k = root s in let r = nearest_root n d in
  nearest_root_def n d; rounds_root_def n d r; Number_spec.is_nearest_root_def n d r; divided (4Z * n) d;
  root_is s; Number_spec.is_root_def s k;
  let h = 2Z * r + 1Z in let g = 2Z * r - 1Z in
  squares_order (k + 1Z) h; times_up (s + 1Z) (h * h) d;
  if 1Z <= r then begin squares_order g k; times_up (g * g) s d end else ()

(* {1 What is refused} *)

let nowhere : place = { p = 0Z; q = 0Z; j = 0Z }

let rec (no_ring_at @ total) (o : outline) : {p : t | parts_have_rings o || (match item o p with Some l -> is_empty l | None -> false)} =
  ghost_ (parts_have_rings_def o; item_def o 0Z);
  match o with
  | [] -> 0Z
  | l :: rest -> ghost_ (is_empty_def l); (match l with [] -> 0Z | _ -> let p = no_ring_at rest in ghost_ (item_def o (p + 1Z); item_def rest p); p + 1Z)
let rec (all_rings @ total) (o : {o : outline | parts_have_rings o}) (p : t) : {u : unit | match item o p with Some l -> not (is_empty l) | None -> true} =
  parts_have_rings_def o; item_def o p; match o with [] -> () | l :: rest -> is_empty_def l; all_rings rest (p - 1Z)
let (lacks_told @ total) (o : outline) : {w : place | Stdlib.( = ) (no_part o) (lacks_ring o w)} =
  let w = { nowhere with p = no_ring_at o } in
  ghost_ (no_part_def o; lacks_ring_def o w; is_empty_def o; if parts_have_rings o then all_rings o w.p else ()); w
let (lacks_never @ total) (o : {o : outline | not (no_part o)}) (w : place) : {u : unit | not (lacks_ring o w)} =
  no_part_def o; lacks_ring_def o w; is_empty_def o; match o with [] -> () | _ -> all_rings o w.p

let (third @ total) (r : run) : {u : unit | match r with _ :: _ :: _ :: _ -> (match item r 2Z with Some _ -> true | None -> false) | _ -> item r 2Z === None} =
  item_def r 2Z; match r with [] -> () | _ :: r1 -> item_def r1 1Z; (match r1 with [] -> () | _ :: r2 -> item_def r2 0Z)
let rec (short_in @ total) (l : runs) : {q : t | three_corners l || (match item l q with Some r -> item r 2Z === None | None -> false)} =
  ghost_ (three_corners_def l; item_def l 0Z);
  match l with
  | [] -> 0Z
  | r :: rest -> ghost_ (third r); (match r with _ :: _ :: _ :: _ -> let q = short_in rest in ghost_ (item_def l (q + 1Z); item_def rest q); q + 1Z | _ -> 0Z)
let rec (none_short @ total) (l : {l : runs | three_corners l}) (q : t) : {u : unit | match item l q with Some r -> (match item r 2Z with Some _ -> true | None -> false) | None -> true} =
  three_corners_def l; item_def l q; match l with [] -> () | r :: rest -> third r; none_short rest (q - 1Z)
let rec (short_told @ total) (o : outline) : {w : place | Stdlib.( = ) (not (rings_have_three o)) (lacks_corner o w)} =
  ghost_ (rings_have_three_def o);
  match o with
  | [] -> ghost_ (lacks_corner_def o nowhere; ring_at_def o nowhere; item_def o 0Z); nowhere
  | l :: rest ->
    let q = short_in l in
    if three_corners l then begin
      let v = short_told rest in let w = { v with p = v.p + 1Z } in
      ghost_ (lacks_corner_def o w; ring_at_def o w; item_def o w.p; lacks_corner_def rest v; ring_at_def rest v; item_def rest v.p; none_short l w.q); w end
    else begin let w = { nowhere with q } in ghost_ (lacks_corner_def o w; ring_at_def o w; item_def o 0Z); w end
let rec (short_never @ total) (o : {o : outline | rings_have_three o}) (w : place) : {u : unit | not (lacks_corner o w)} =
  rings_have_three_def o; lacks_corner_def o w; ring_at_def o w; item_def o w.p;
  match o with [] -> () | l :: rest -> none_short l w.q; let v = { w with p = w.p - 1Z } in short_never rest v; lacks_corner_def rest v; ring_at_def rest v

(* {2 Out of range} *)

let (beyond_is @ total) (u : t) (c : corner) : {v : unit | Stdlib.( = ) (in_range u c) (not (beyond u c))} = in_range_def u c; beyond_def u c
let rec (run_strays @ total) (u : t) (r : run) : {j : t | run_in_range u r || (match item r j with Some c -> beyond u c | None -> false)} =
  ghost_ (run_in_range_def u r; item_def r 0Z);
  match r with [] -> 0Z | c :: rest -> ghost_ (beyond_is u c); if in_range u c then begin let j = run_strays u rest in ghost_ (item_def r (j + 1Z); item_def rest j); j + 1Z end else 0Z
let rec (run_stays @ total) (u : t) (r : {r : run | run_in_range u r}) (j : t) : {v : unit | match item r j with Some c -> not (beyond u c) | None -> true} =
  run_in_range_def u r; item_def r j; match r with [] -> () | c :: rest -> beyond_is u c; run_stays u rest (j - 1Z)
let rec (runs_stray @ total) (u : t) (l : runs) : {s : spot | runs_in_range u l || (match item l s.q' with Some r -> (match item r s.j' with Some c -> beyond u c | None -> false) | None -> false)} =
  ghost_ (runs_in_range_def u l; item_def l 0Z);
  match l with
  | [] -> { q' = 0Z; j' = 0Z }
  | r :: rest -> if run_in_range u r then begin let s = runs_stray u rest in ghost_ (item_def l (s.q' + 1Z); item_def rest s.q'); { q' = s.q' + 1Z; j' = s.j' } end else { q' = 0Z; j' = run_strays u r }
let rec (runs_stay @ total) (u : t) (l : {l : runs | runs_in_range u l}) (q : t) (j : t) : {v : unit | match item l q with Some r -> (match item r j with Some c -> not (beyond u c) | None -> true) | None -> true} =
  runs_in_range_def u l; item_def l q; match l with [] -> () | r :: rest -> run_stays u r j; runs_stay u rest (q - 1Z) j
let rec (strays_told @ total) (u : t) (o : outline) : {w : place | outline_in_range u o || strays u (Outline o) w} =
  ghost_ (outline_in_range_def u o);
  match o with
  | [] -> nowhere
  | l :: rest ->
    if runs_in_range u l then begin
      let v = strays_told u rest in let w = { v with p = v.p + 1Z } in
      ghost_ (strays_def u (Outline o) w; corner_at_def (Outline o) w; item_def o w.p; strays_def u (Outline rest) v; corner_at_def (Outline rest) v; item_def rest v.p); w end
    else begin let s = runs_stray u l in let w = { p = 0Z; q = s.q'; j = s.j' } in ghost_ (strays_def u (Outline o) w; corner_at_def (Outline o) w; item_def o 0Z); w end
let rec (strays_never @ total) (u : t) (o : {o : outline | outline_in_range u o}) (w : place) : {v : unit | not (strays u (Outline o) w)} =
  outline_in_range_def u o; strays_def u (Outline o) w; corner_at_def (Outline o) w; item_def o w.p;
  match o with [] -> () | l :: rest -> runs_stay u l w.q w.j; let v = { w with p = w.p - 1Z } in strays_never u rest v; strays_def u (Outline rest) v; corner_at_def (Outline rest) v

(* {2 Too wide}  [e] is a corner of the box, held by a corner of the shape in each of the four directions. *)

let[@def] holds (l : corner) (h : corner) (c : corner) = l.x <= c.x && c.x <= h.x && l.y <= c.y && c.y <= h.y
let[@def] box_has (b : box) (c : corner) = match b with Nothing -> false | Box (l, h) -> holds l h c
(* What was in the box stays in it. *)
let[@def] keeps (b : box) (b' : box) = match b, b' with Nothing, _ -> true | Box _, Nothing -> false | Box (l, h), Box (l', h') -> l'.x <= l.x && l'.y <= l.y && h.x <= h'.x && h.y <= h'.y
let (kept @ total) (b : box) (b' : {b' : box | keeps b b'}) (c : corner) : {u : unit | not (box_has b c) || box_has b' c} =
  keeps_def b b'; box_has_def b c; box_has_def b' c; match b, b' with Box (l, h), Box (l', h') -> holds_def l h c; holds_def l' h' c | _ -> ()
let (keeps_on @ total) (a : box) (b : {b : box | keeps a b}) (c : {c : box | keeps b c}) : {u : unit | keeps a c} = keeps_def a b; keeps_def b c; keeps_def a c
let (keeps_all @ total) (a : box) : {u : unit | keeps a a} = keeps_def a a
let (wider_keeps @ total) (b : box) (p : corner) : {u : unit | keeps b (wider b p) && box_has (wider b p) p} =
  wider_def b p; keeps_def b (wider b p); box_has_def (wider b p) p; match b, wider b p with _, Box (l', h') -> holds_def l' h' p | _ -> ()
let rec (run_keeps @ total) (b : box) (r : run) (j : t) : {u : unit | keeps b (run_box b r) && (match item r j with Some c -> box_has (run_box b r) c | None -> true)} =
  run_box_def b r; item_def r j; keeps_all b;
  match r with [] -> () | p :: rest -> let b' = wider b p in wider_keeps b p; run_keeps b' rest (j - 1Z); keeps_on b b' (run_box b' rest); kept b' (run_box b' rest) p
let rec (runs_keep @ total) (b : box) (l : runs) (q : t) (j : t) : {u : unit | keeps b (runs_box b l) && (match item l q with Some r -> (match item r j with Some c -> box_has (runs_box b l) c | None -> true) | None -> true)} =
  runs_box_def b l; item_def l q; keeps_all b;
  match l with [] -> () | r :: rest -> let b' = run_box b r in run_keeps b r j; runs_keep b' rest (q - 1Z) j; keeps_on b b' (runs_box b' rest); (match item r j with Some c -> kept b' (runs_box b' rest) c | None -> ())
let rec (outline_keeps @ total) (b : box) (o : outline) (w : place) : {u : unit | keeps b (outline_box b o) && (match corner_at (Outline o) w with Some c -> box_has (outline_box b o) c | None -> true)} =
  outline_box_def b o; corner_at_def (Outline o) w; item_def o w.p; keeps_all b;
  match o with
  | [] -> ()
  | l :: rest ->
    let b' = runs_box b l in let v = { w with p = w.p - 1Z } in
    runs_keep b l w.q w.j; outline_keeps b' rest v; corner_at_def (Outline rest) v; keeps_on b b' (outline_box b' rest);
    (match item l w.q with Some r -> (match item r w.j with Some c -> kept b' (outline_box b' rest) c | None -> ()) | None -> ())
let (wide_never @ total) (u : t) (o : {o : outline | narrow u (outline_box Nothing o)}) (v : place) (w : place) : {x : unit | not (too_wide u (Outline o) v w)} =
  let b = outline_box Nothing o in
  too_wide_def u (Outline o) v w; narrow_def u b; outline_keeps Nothing o v; outline_keeps Nothing o w;
  match corner_at (Outline o) v, corner_at (Outline o) w, b with
  | Some a, Some c, Box (l, h) -> box_has_def b a; box_has_def b c; holds_def l h a; holds_def l h c
  | Some a, Some c, Nothing -> box_has_def b a
  | _ -> ()

(* The west, east, south and north side of the box, as numbers that are smallest where the box ends. *)
type way = West | East | South | North
let[@def] far_to (d : way) (c : corner) = match d with West -> c.x | East -> -1Z * c.x | South -> c.y | North -> -1Z * c.y
let[@def] ends_at (d : way) (b : box) : t option = match b with Nothing -> None | Box (l, h) -> Some (match d with West -> l.x | East -> -1Z * h.x | South -> l.y | North -> -1Z * h.y)
let[@def] shows (d : way) (c : corner option) (b : box) = match c, ends_at d b with Some c, Some v -> far_to d c = v | _ -> false
let[@def] same_end (d : way) (b : box) (b' : box) = match ends_at d b, ends_at d b' with None, None -> true | Some v, Some w -> v = w | _ -> false
let (wider_ends @ total) (d : way) (b : box) (p : corner) : {u : unit | same_end d b (wider b p) || shows d (Some p) (wider b p)} =
  wider_def b p; same_end_def d b (wider b p); shows_def d (Some p) (wider b p); ends_at_def d b; ends_at_def d (wider b p); far_to_def d p
let (ends_on @ total) (d : way) (c : corner option) (a : box) (b : box) (e : box) :
    {u : unit | (not (same_end d a b && same_end d b e) || same_end d a e) && (not (shows d c b && same_end d b e) || shows d c e) && same_end d a a} =
  same_end_def d a b; same_end_def d b e; same_end_def d a e; same_end_def d a a; shows_def d c b; shows_def d c e

let rec (run_end @ total) (d : way) (b : box) (r : run) : {j : t | same_end d b (run_box b r) || shows d (item r j) (run_box b r)} =
  ghost_ (run_box_def b r; item_def r 0Z; ends_on d None b b b);
  match r with
  | [] -> 0Z
  | p :: rest ->
    let b' = wider b p in let j = run_end d b' rest in
    ghost_ (wider_ends d b p; ends_on d (Some p) b b' (run_box b' rest); item_def r (j + 1Z); item_def rest j);
    if (match item rest j with Some c -> shows d (Some c) (run_box b' rest) | None -> false) then j + 1Z else begin ghost_ (shows_def d None (run_box b' rest)); 0Z end
let[@def] corner_in (l : runs) (s : spot) : corner option = match item l s.q' with Some r -> item r s.j' | None -> None
let rec (runs_end @ total) (d : way) (b : box) (l : runs) : {s : spot | same_end d b (runs_box b l) || shows d (corner_in l s) (runs_box b l)} =
  ghost_ (runs_box_def b l; item_def l 0Z; ends_on d None b b b);
  match l with
  | [] -> { q' = 0Z; j' = 0Z }
  | r :: rest ->
    let b' = run_box b r in let s = runs_end d b' rest in let s' = { q' = s.q' + 1Z; j' = s.j' } in
    ghost_ (corner_in_def l s'; corner_in_def rest s; item_def l s'.q'; item_def rest s.q');
    if (match corner_in rest s with Some c -> shows d (Some c) (runs_box b' rest) | None -> false) then s'
    else begin let j = run_end d b r in let z = { q' = 0Z; j' = j } in ghost_ (shows_def d None (runs_box b' rest); corner_in_def l z; ends_on d (item r j) b b' (runs_box b' rest)); z end
let rec (outline_end @ total) (d : way) (b : box) (o : outline) : {w : place | same_end d b (outline_box b o) || shows d (corner_at (Outline o) w) (outline_box b o)} =
  ghost_ (outline_box_def b o; item_def o 0Z; ends_on d None b b b);
  match o with
  | [] -> nowhere
  | l :: rest ->
    let b' = runs_box b l in let v = outline_end d b' rest in let w = { v with p = v.p + 1Z } in
    ghost_ (corner_at_def (Outline o) w; corner_at_def (Outline rest) v; item_def o w.p; item_def rest v.p);
    if (match corner_at (Outline rest) v with Some c -> shows d (Some c) (outline_box b' rest) | None -> false) then w
    else begin
      let s = runs_end d b l in let z = { p = 0Z; q = s.q'; j = s.j' } in
      ghost_ (shows_def d None (outline_box b' rest); corner_at_def (Outline o) z; corner_in_def l s; ends_on d (corner_in l s) b b' (outline_box b' rest)); z end
let (box_end @ total) (d : way) (o : outline) : {w : place | match outline_box Nothing o with Nothing -> true | b -> shows d (corner_at (Outline o) w) b} =
  ghost_ (same_end_def d Nothing (outline_box Nothing o); ends_at_def d Nothing; ends_at_def d (outline_box Nothing o)); outline_end d Nothing o

type two_places = { v1 : place; v2 : place }
let (wide_told @ total) (u : t) (o : outline) : {w : two_places | narrow u (outline_box Nothing o) || too_wide u (Outline o) w.v1 w.v2} =
  let b = outline_box Nothing o in
  ghost_ (narrow_def u b);
  let west = box_end West o in let east = box_end East o in let south = box_end South o in let north = box_end North o in
  let show (d : way) (w : place) : {v : unit | match corner_at (Outline o) w, b with Some c, Box (l, h) -> not (shows d (corner_at (Outline o) w) b) || (match d with West -> c.x = l.x | East -> c.x = h.x | South -> c.y = l.y | North -> c.y = h.y) | None, _ -> not (shows d (corner_at (Outline o) w) b) | _ -> true} =
    shows_def d (corner_at (Outline o) w) b; ends_at_def d b; match corner_at (Outline o) w with Some c -> far_to_def d c | None -> () in
  ghost_ (show West west; show East east; show South south; show North north; too_wide_def u (Outline o) west east; too_wide_def u (Outline o) south north);
  if (match b with Box (l, h) -> 2Z * u < h.x - l.x | Nothing -> false) then { v1 = west; v2 = east } else { v1 = south; v2 = north }

(* {2 The reasons in their order} *)

let (body_told @ total) (u : t) (o : outline) (v' : place @ ghost) (w' : place @ ghost) : {w : two_places | body_refused u o (body_fault u o) w.v1 w.v2 v' w'} @ real =
  let one (w : place) : {r : two_places | r.v1 === w} = { v1 = w; v2 = nowhere } in
  let r = (if no_part o then one (lacks_told o) else if not (rings_have_three o) then one (short_told o) else if not (outline_in_range u o) then one (strays_told u o) else wide_told u o) in
  ghost_ (body_fault_def u o; body_refused_def u o (body_fault u o) r.v1 r.v2 v' w';
    if no_part o then () else begin lacks_never o v'; if not (rings_have_three o) then () else begin short_never o v'; if not (outline_in_range u o) then () else begin strays_never u o v'; if narrow u (outline_box Nothing o) then wide_never u o v' w' else () end end end);
  r

let rec (no_corner_at @ total) (l : runs) : {q : t | runs_have_corners l || (match item l q with Some r -> is_empty r | None -> false)} =
  ghost_ (runs_have_corners_def l; item_def l 0Z);
  match l with [] -> 0Z | r :: rest -> ghost_ (is_empty_def r); (match r with [] -> 0Z | _ -> let q = no_corner_at rest in ghost_ (item_def l (q + 1Z); item_def rest q); q + 1Z)
let rec (all_corners @ total) (l : {l : runs | runs_have_corners l}) (q : t) : {u : unit | match item l q with Some r -> not (is_empty r) | None -> true} =
  runs_have_corners_def l; item_def l q; match l with [] -> () | r :: rest -> is_empty_def r; all_corners rest (q - 1Z)
let (shape_told @ total) (u : t) (s : shape) (v' : place @ ghost) : {v : place | shape_refused u s (shape_fault u s) v v'} @ real =
  ghost_ (shape_fault_def u s);
  match s with
  | Line l ->
    ghost_ (no_corner_def l; is_empty_def l; lacks_part_or_corner_def l v');
    if no_corner l then begin let v = { nowhere with q = no_corner_at l } in ghost_ (lacks_part_or_corner_def l v; shape_refused_def u s (shape_fault u s) v v'); v end
    else begin
      let z = runs_stray u l in let v = { p = 0Z; q = z.q'; j = z.j' } in
      ghost_ (all_corners l v'.q; shape_refused_def u s (shape_fault u s) v v'; strays_def u s v; strays_def u s v'; corner_at_def s v; corner_at_def s v';
        if runs_in_range u l then runs_stay u l v'.q v'.j else ()); v
    end
  | Outline o ->
    let v = (if no_part o then lacks_told o else if not (rings_have_three o) then short_told o else strays_told u o) in
    ghost_ (shape_refused_def u s (shape_fault u s) v v';
      if no_part o then () else begin lacks_never o v'; if not (rings_have_three o) then () else begin short_never o v'; if outline_in_range u o then strays_never u o v' else () end end); v

(* {1 The centre} *)

let[@def] same (m : moments) (s : sums) = m.area2 = s.sa && m.mx = s.sx && m.my = s.sy
(* The way from [a] to [b] and back adds nothing. *)
let (back_and_forth @ total) (a : corner) (b : corner) : {u : unit | let s = of_side { a; b } in let r = of_side { a = b; b = a } in s.sa = -1Z * r.sa && s.sx = -1Z * r.sx && s.sy = -1Z * r.sy} =
  ghost_ (of_side_def { a; b }; of_side_def { a = b; b = a };
  let s = a.x * b.y - b.x * a.y in let r = b.x * a.y - a.x * b.y in
  let _ : {u : unit | r = -1Z * s} = () in
  let _ : {u : unit | (b.x + a.x) * r = -1Z * ((a.x + b.x) * s)} = () in let _ : {u : unit | (b.y + a.y) * r = -1Z * ((a.y + b.y) * s)} = () in ())
let (triangle @ total) (a : corner) (b : corner) (c : corner) :
    {u : unit | let p = of_side { a; b } in let q = of_side { a = b; b = c } in let r = of_side { a = c; b = a } in let s = (b.x - a.x) * (c.y - a.y) - (c.x - a.x) * (b.y - a.y) in
      p.sa + q.sa + r.sa = s && p.sx + q.sx + r.sx = (a.x + b.x + c.x) * s && p.sy + q.sy + r.sy = (a.y + b.y + c.y) * s} =
  ghost_ (of_side_def { a; b }; of_side_def { a = b; b = c }; of_side_def { a = c; b = a };
  let p = a.x * b.y - b.x * a.y in let q = b.x * c.y - c.x * b.y in let r = c.x * a.y - a.x * c.y in
  Algebra.twice_area a.x b.x c.x a.y b.y c.y;
  Algebra.cancel a.x b.x c.x a.y b.y c.y; Algebra.swapped_cancel a.y b.y c.y a.x b.x c.x;
  Algebra.three a.x b.x c.x p q r;
  Algebra.three a.y b.y c.y p q r)

let rec (fan_is @ total) (a : corner) (b : corner) (rest : run) :
    {u : unit | let s = of_sides (around a b rest) in let m = fan a b rest in let r = of_side { a = b; b = a } in s.sa = m.area2 + r.sa && s.sx = m.mx + r.sx && s.sy = m.my + r.sy} =
  around_def a b rest; fan_def a b rest; of_sides_def (around a b rest); of_sides_def [];
  let r = of_side { a = b; b = a } in plus_def r (zero ()); zero_def ();
  match rest with
  | [] -> ()
  | c :: later -> fan_is a c later; ghost_ (triangle a b c; back_and_forth a b); plus_def (of_side { a = b; b = c }) (of_sides (around a c later))
let (ring_fan_is @ total) (r : run) : {u : unit | same (ring_fan r) (of_sides (ring_sides r))} =
  ring_fan_def r; ring_sides_def r; same_def (ring_fan r) (of_sides (ring_sides r)); of_sides_def []; zero_def ();
  match r with
  | [] -> ()
  | a :: rest -> fan_is a a rest; ghost_ (back_and_forth a a); around_def a a rest; fan_def a a rest;
    (match rest with
     | [] -> of_sides_def (around a a rest)
     | b :: later -> let _ : {u : unit | (b.x - a.x) * 0Z = 0Z} = () in ())
let (signed @ total) (r : run) (outer : bool) :
    {u : unit | let m = ring_fan r in let k = sign m outer in let s = of_ring r in let e = if outer then 1Z else -1Z in k * m.area2 = e * s.sa && k * m.mx = e * s.sx && k * m.my = e * s.sy} =
  let m = ring_fan r in let s = of_sides (ring_sides r) in
  ring_fan_is r; same_def m s; of_ring_def r; turned_def s; zero_def (); minus_def (zero ()) s; sign_def m outer
let rec (holes_are @ total) (l : runs) : {u : unit | let m = rings_sum l false in let s = holes l in m.area2 = -1Z * s.sa && m.mx = -1Z * s.sx && m.my = -1Z * s.sy} =
  rings_sum_def l false; holes_def l; zero_def (); match l with [] -> () | r :: rest -> signed r false; holes_are rest; plus_def (of_ring r) (holes rest)
let (part_is @ total) (l : runs) : {u : unit | same (rings_sum l true) (of_part l)} =
  same_def (rings_sum l true) (of_part l); rings_sum_def l true; of_part_def l; zero_def (); match l with [] -> () | r :: rest -> signed r true; holes_are rest; minus_def (of_ring r) (holes rest)
let rec (parts_are @ total) (o : outline) : {u : unit | same (parts_sum o) (of_outline o)} =
  same_def (parts_sum o) (of_outline o); parts_sum_def o; of_outline_def o; zero_def ();
  match o with [] -> () | l :: rest -> part_is l; same_def (rings_sum l true) (of_part l); parts_are rest; same_def (parts_sum rest) (of_outline rest); plus_def (of_part l) (of_outline rest)
let (centre_is @ total) (u : {u : t | 0Z < u}) (o : {o : outline | 0Z < (of_outline o).sa}) : {v : unit | is_centre u o (centre u (of_outline o))} =
  let s = of_outline o in let c = centre u s in
  parts_are o; same_def (parts_sum o) s; is_centre_def u o c; centre_def u s; billion_def ();
  let d = 3Z * s.sa * u in let _ : {v : unit | 0Z < d} = () in nearest_is (billion () * s.sx) d; nearest_is (billion () * s.sy) d
let (centred_told @ total) (u : {u : t | 0Z < u}) (o : outline) (v' : place @ ghost) (w' : place @ ghost) : {w : two_places | centred_refused u o (centred_fault u o) w.v1 w.v2 v' w' (centre u (of_outline o))} @ real =
  let w = body_told u o v' w' in
  ghost_ (let s = of_outline o in let c = centre u s in
    centred_fault_def u o; centred_refused_def u o (centred_fault u o) w.v1 w.v2 v' w' c; body_fault_def u o; parts_are o; same_def (parts_sum o) s; billion_def ();
    beyond_is (billion ()) c; if 0Z < s.sa then centre_is u o else ());
  w

(* {1 The flat map} *)

(* What stands under the root is not below 0, whatever the cosine is, since the squared eccentricity is less than 1. *)
let (shrink_up @ total) (c : t) : {u : unit | 0Z <= Number_spec.shrink c} =
  Number_spec.shrink_def c; Number_spec.one_def (); Number_spec.e_above_def (); Number_spec.e_below_def (); Number_spec.flat_def ();
  let q = c * c / Number_spec.one () in
  divided (c * c) (Number_spec.one ()); let _ : {u : unit | 0Z <= c * c} = () in let _ : {u : unit | 0Z <= q} = () in
  divided (Number_spec.e_above () * (Number_spec.one () - q)) (Number_spec.e_below ())
let (scales_are @ total) (d : t) (y : t) : {r : t | are_scales d y (scales d y) r} =
  let w = Number_spec.shrink (Number_spec.cosine (Number_spec.angle d y)) in let r = root (w * Number_spec.one ()) in
  ghost_ (scales_def d y; shrink_up (Number_spec.cosine (Number_spec.angle d y)); Number_spec.one_def (); root_is (w * Number_spec.one ()); are_scales_def d y (scales d y) r); r
