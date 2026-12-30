(* The two statements of section 6 say the same, no second answer is right, and what each step hands to the next one is what it found. *)
open Bigint
open Land_spec
open Plain
open Villages_plain
open Body_spec
open Body_plain
open Rivers_spec
open Rivers_plain

(* {1 Names}  Two names, one written behind the other, are compared as their cleaned texts are. *)

let rec (amount_up @ total) (l : t option list) : {u : unit | 0Z <= In_texts.Plain.amount l} = In_texts.Plain.amount_def l; match l with [] -> () | _ :: r -> amount_up r
let (bag_shifted @ total) (w : t option) (l : t option list) (p : {p : t | 0Z <= p}) (b : In_texts.Cell_spec.bag) :
    {u : unit | In_texts.Place_laws.bag_stands (w :: l) (p + 1Z) b === In_texts.Place_laws.bag_stands l p b} =
  let m = w :: l in In_texts.Place_laws.bag_stands_def m (p + 1Z) b; In_texts.Place_laws.bag_stands_def l p b; In_texts.Plain.behind_bag_def m (p + 1Z); In_texts.Plain.behind_bag_def l p;
  In_texts.Plain.amount_def m; In_texts.Plain.odd_at_def m (p + 1Z); In_texts.Plain.number_at_def m (p + 1Z);
  match b with In_texts.Cell_spec.Blank -> () | In_texts.Cell_spec.Full a -> In_texts.Place_laws.length_up a; Works_laws.shifted w l (p + 1Z) a
let rec (bag_behind @ total) (s : t list) (l : t option list) (b : In_texts.Cell_spec.bag) :
    {u : unit | 0Z <= many s && In_texts.Place_laws.bag_stands (signs_onto s l) (many s) b === In_texts.Place_laws.bag_stands l 0Z b} =
  many_def s; signs_onto_def s l; match s with [] -> () | c :: r -> bag_behind r l b; bag_shifted (Some c) (signs_onto r l) (many r) b
let rec (signs_there @ total) (s : t list) (l : t option list) :
    {u : unit | In_texts.Place_laws.nums_at (signs_onto s l) 0Z s && In_texts.Plain.amount (signs_onto s l) = many s + In_texts.Plain.amount l && 0Z <= In_texts.Plain.amount l && In_texts.Cell_spec.length s = many s && 0Z <= many s} =
  many_def s; signs_onto_def s l; In_texts.Cell_spec.length_def s; In_texts.Place_laws.nums_at_def (signs_onto s l) 0Z s; In_texts.Plain.amount_def (signs_onto s l); In_texts.Plain.number_at_def (signs_onto s l) 0Z;
  match s with [] -> amount_up l | c :: r -> signs_there r l; Works_laws.shifted (Some c) (signs_onto r l) 0Z r
let (text_there @ total) (b : In_texts.Cell_spec.bag) (l : t option list) : {u : unit | In_texts.Place_laws.bag_stands (text_onto b l) 0Z b} =
  let w = text_onto b l in text_onto_def b l; In_texts.Place_laws.bag_stands_def w 0Z b; In_texts.Plain.behind_bag_def w 0Z; In_texts.Plain.amount_def w; In_texts.Plain.odd_at_def w 0Z; In_texts.Plain.number_at_def w 0Z; amount_up l;
  match b with In_texts.Cell_spec.Blank -> () | In_texts.Cell_spec.Full s -> signs_there s l; Works_laws.shifted (Some (many s)) (signs_onto s l) 0Z s
let[@def transparent] key (b : In_texts.Cell_spec.bag) : t list = In_texts.Words_spec.name_key b
let (compared_is @ total) (a : {a : In_texts.Cell_spec.bag | Asked_form.is_text a}) (b : {b : In_texts.Cell_spec.bag | Asked_form.is_text b}) : {u : unit | compared a b = In_texts.Words_spec.order (key a) (key b)} =
  let r = text_onto b [] in let l = text_onto a r in compared_def a b; Asked_form.is_text_def a; Asked_form.is_text_def b; In_texts.Question_spec.is_text_def a; In_texts.Question_spec.is_text_def b;
  text_there a r; text_there b []; let q = In_texts.Plain.behind_bag l 0Z in In_texts.Place_laws.bag_stands_def l 0Z a; text_onto_def a r;
  (match a with
   | In_texts.Cell_spec.Blank -> bag_shifted (Some (-1_000_000_000_000Z)) r 0Z b
   | In_texts.Cell_spec.Full s -> signs_there s r; bag_behind s r b; bag_shifted (Some (many s)) (signs_onto s r) (many s) b);
  In_texts.Name_laws.names_are l 0Z a q b

(* {1 Lengths}  Both statements add the same fractions, in another order: the number above the line and that below it are the same. *)

let[@def] same (f : In_streams.Fraction_spec.fraction) (x : exact) : bool = let d : t = f.In_streams.Fraction_spec.d in f.In_streams.Fraction_spec.n = x.up && d = x.down
(* [e] put in front of [w] and [x], and [w] and [e] put together first. *)
let (regrouped @ total) (e : exact) (w : exact) (x : exact) : {u : unit | together e (together w x) === together (together w e) x} =
  together_def w x; together_def w e; together_def e (together w x); together_def (together w e) x;
  let _ : {u : unit | e.up * (w.down * x.down) = e.up * w.down * x.down && (w.up * x.down + x.up * w.down) * e.down = w.up * e.down * x.down + x.up * (w.down * e.down)
     && (w.up * e.down + e.up * w.down) * x.down = w.up * e.down * x.down + e.up * w.down * x.down && e.down * (w.down * x.down) = w.down * e.down * x.down} = () in ()
let (both_ways @ total) (e : exact) (w : exact) : {u : unit | together e w === together w e} = together_def e w; together_def w e
let (none_first @ total) (x : exact) : {u : unit | together (none ()) x === x && together (none ()) (none ()) === none ()} = none_def (); together_def (none ()) x; together_def (none ()) (none ())
let (plus_same @ total) (f : In_streams.Fraction_spec.fraction) (g : In_streams.Fraction_spec.fraction) (x : {x : exact | same f x}) (y : {y : exact | same g y}) : {u : unit | same (In_streams.Fraction_spec.plus f g) (together x y)} =
  same_def f x; same_def g y; let h = In_streams.Fraction_spec.plus f g in same_def h (together x y); together_def x y; In_streams.Fraction_spec.plus_def f g; In_streams.Fraction_spec.times_def f.In_streams.Fraction_spec.d g.In_streams.Fraction_spec.d

let[@def transparent] sides (o : outline) : In_streams.Region_spec.edge list list = In_streams.Region_spec.edges_of (land_region o)
let[@def transparent] ground (kx : t) (ky : t) : In_streams.Stream_spec.ground = { In_streams.Stream_spec.kx; ky; area = 0Z; times = 1Z }
let (edge_same @ total) (o : outline) (kx : t) (ky : t) (a : Area_spec.corner) (b : Area_spec.corner) : {u : unit | same (In_streams.Stream_spec.amount_of (ground kx ky) (sides o) (point_of a) (point_of b)) (edge_length o kx ky a b)} =
  let p = point_of a in let q = point_of b in let g = ground kx ky in let f = In_streams.Stream_spec.amount_of g (sides o) p q in same_def f (edge_length o kx ky a b); edge_length_def o kx ky a b;
  In_streams.Stream_spec.amount_of_def g (sides o) p q; In_streams.Fraction_spec.scaled_def (In_streams.Stream_spec.length_of kx ky p q) (In_streams.Stream_spec.share (sides o) p q)
let rec (way_same @ total) (o : outline) (kx : t) (ky : t) (a : Area_spec.corner) (s : ring) (f : In_streams.Fraction_spec.fraction) (x : {x : exact | same f x}) :
    {u : unit | same (In_streams.Stream_spec.path_sum (ground kx ky) (sides o) (point_of a) (way_points s) f) (together (way_length o kx ky (a :: s)) x)} =
  let g = ground kx ky in way_points_def s; way_length_def o kx ky (a :: s); In_streams.Stream_spec.path_sum_def g (sides o) (point_of a) (way_points s) f; none_first x;
  match s with
  | [] -> way_length_def o kx ky []
  | b :: r ->
    point_of_def b; way_same o kx ky b r f x; edge_same o kx ky a b; let e = edge_length o kx ky a b in let w = way_length o kx ky (b :: r) in regrouped e w x;
    plus_same (In_streams.Stream_spec.amount_of g (sides o) (point_of a) (point_of b)) (In_streams.Stream_spec.path_sum g (sides o) (point_of b) (way_points r) f) e (together w x)
let rec (ways_same @ total) (o : outline) (kx : t) (ky : t) (p : ring list) (f : In_streams.Fraction_spec.fraction) (x : {x : exact | same f x}) :
    {u : unit | same (In_streams.Stream_spec.paths_sum (ground kx ky) (sides o) (way_paths p) f) (together (ways_length o kx ky p) x)} =
  let g = ground kx ky in way_paths_def p; ways_length_def o kx ky p; In_streams.Stream_spec.paths_sum_def g (sides o) (way_paths p) f; none_first x;
  match p with
  | [] -> ()
  | r :: s ->
    ways_same o kx ky s f x; let w = ways_length o kx ky s in let e = way_length o kx ky r in regrouped e w x; way_points_def r; way_length_def o kx ky r;
    (match r with
     | [] -> none_first (together w x)
     | a :: t -> point_of_def a; way_same o kx ky a t (In_streams.Stream_spec.paths_sum g (sides o) (way_paths s) f) (together w x))
let[@def] rec all_said (l : line list) : bool = match l with [] -> true | x :: r -> Asked_form.is_text x.name && all_said r
let rec (river_same @ total) (o : outline) (kx : t) (ky : t) (name : {b : In_texts.Cell_spec.bag | Asked_form.is_text b}) (l : {l : line list | all_said l}) :
    {u : unit | same (river_length (ground kx ky) (sides o) (key name) l) (named_length o kx ky name l)} =
  let g = ground kx ky in river_length_def g (sides o) (key name) l; named_length_def o kx ky name l; all_said_def l; let z = In_streams.Fraction_spec.whole 0Z in In_streams.Fraction_spec.whole_def 0Z; none_def (); same_def z (none ());
  match l with
  | [] -> ()
  | x :: r -> river_same o kx ky name r; compared_is x.name name; let w = named_length o kx ky name r in let e = ways_length o kx ky x.ways in
    if compared x.name name = 0Z then begin
      ways_same o kx ky x.ways (river_length g (sides o) (key name) r) w; both_ways e w end else ()
let (length_told @ total) (o : outline) (kx : t) (ky : t) (name : {b : In_texts.Cell_spec.bag | Asked_form.is_text b}) (l : {l : line list | all_said l}) (v : t) :
    {u : unit | (let f = named_length o kx ky name l in is_nearest f.up (f.down * 1_000Z) v) === (v = in_mm (river_length (ground kx ky) (sides o) (key name) l))} =
  river_same o kx ky name l; let f = river_length (ground kx ky) (sides o) (key name) l in let x = named_length o kx ky name l in same_def f x; in_mm_def f; let h = In_streams.Fraction_spec.over f 1_000Z in In_streams.Fraction_spec.over_def f 1_000Z;
  In_streams.Fraction_spec.nearest_def h; let d : t = f.In_streams.Fraction_spec.d in In_streams.Fraction_spec.times_def f.In_streams.Fraction_spec.d 1_000Z; Areas_laws.nearest_is x.up (d * 1_000Z) v

(* {1 The first line of a name} *)

let[@def transparent] has (k : t list) (l : t list list) : bool = In_texts.Sort.has k l
let rec (first_is @ total) (name : {b : In_texts.Cell_spec.bag | Asked_form.is_text b}) (i : t) (l : {l : line list | all_said l}) : {u : unit | first_named name i l = In_texts.Rule_spec.place_in (key name) i (line_keys l)} =
  let k = key name in first_named_def name i l; line_keys_def l; all_said_def l; In_texts.Rule_spec.place_in_def k i (line_keys l);
  match l with [] -> () | x :: r -> first_is name (i + 1Z) r; compared_is x.name name; In_texts.Sort.order_back k (key x.name)
(* A line of the list is said, and its name is among the names. *)
let rec (line_known @ total) (i : t) (l : {l : line list | all_said l}) : {u : unit | match line_at i l with None -> true | Some x -> Asked_form.is_text x.name && has (key x.name) (line_keys l)} =
  line_at_def i l; line_keys_def l; all_said_def l; In_texts.Sort.has_def (match line_at i l with None -> [] | Some x -> key x.name) (line_keys l);
  match l with [] -> () | y :: r -> In_texts.Sort.one_of (key y.name) (key y.name); line_known (i - 1Z) r
(* A name that is there has a first line, and that line has the name. *)
let rec (line_found @ total) (k : t list) (i : t) (l : {l : line list | has k (line_keys l)}) :
    {u : unit | let p = In_texts.Rule_spec.place_in k i (line_keys l) in i <= p && (match line_at (p - i + 1Z) l with None -> false | Some x -> key x.name === k)} =
  let s = line_keys l in line_keys_def l; In_texts.Sort.has_def k s; In_texts.Rule_spec.place_in_def k i s; let p = In_texts.Rule_spec.place_in k i s in line_at_def (p - i + 1Z) l;
  match l with [] -> () | x :: r -> In_texts.Sort.one_of k (key x.name); if In_texts.Words_spec.order k (key x.name) = 0Z then () else line_found k (i + 1Z) r

(* {1 The rivers of an answer} *)

(* The names that stand in an answer for [c] rivers. *)
let[@def] rec told_names (l : line list) (c : t) (a : t option list) : t list list =
  if c <= 0Z then [] else match a with Some i :: _ :: a -> (match line_at i l with None -> [] | Some x -> key x.name :: told_names l (c - 1Z) a) | _ -> []
[@@decreases if c <= 0Z then 0Z else c]
let[@def] is_among (part : t list list) (all : t list list) (k : t list) : bool = not (has k part) || has k all
let[@def] is_before (before : line option) (ks : t list list) : bool = match before with None -> In_texts.Sort.rising ks | Some w -> In_texts.Sort.rising (key w.name :: ks)
let[@def] is_said_line (x : line option) : bool = match x with None -> true | Some w -> Asked_form.is_text w.name
let (rising_on @ total) (before : line option) (k : t list) (ks : t list list) (x : {x : line | key x.name === k}) :
    {u : unit | is_before before (k :: ks) === (is_before (Some x) ks && (match before with None -> true | Some w -> In_texts.Words_spec.order (key w.name) k = -1Z))} =
  is_before_def before (k :: ks); is_before_def (Some x) ks; match before with None -> () | Some w -> let v = key w.name in In_texts.Sort.rising_def (v :: k :: ks); In_texts.Sort.before_def v k

let rec (told_is @ total) (q : {q : basin | all_said q.lines}) (kx : t) (ky : t) (c : {c : t | 0Z <= c}) (before : {b : line option | is_said_line b}) (a : {a : t option list | rivers_told q kx ky c before a}) (k : t list) :
    {u : unit | let ks = told_names q.lines c a in In_texts.Rule_spec.tally ks = c && is_before before ks && is_among ks (line_keys q.lines) k
       && a === rivers_out (ground kx ky) (sides q.rim) (line_keys q.lines) q.lines ks (from_place (2Z * c) a)} =
  let ks = told_names q.lines c a in let all = line_keys q.lines in let g = ground kx ky in
  rivers_told_def q kx ky c before a; told_names_def q.lines c a; In_texts.Rule_spec.tally_def ks; is_among_def ks all k; In_texts.Sort.has_def k ks; rivers_out_def g (sides q.rim) all q.lines ks (from_place (2Z * c) a); from_place_def (2Z * c) a;
  if c = 0Z then begin is_before_def before []; In_texts.Sort.rising_def []; (match before with None -> () | Some w -> In_texts.Sort.rising_def [ key w.name ]) end
  else
    match a with
    | Some i :: Some v :: b ->
      from_place_def (2Z * c - 1Z) (Some v :: b);
      (match line_at i q.lines with
       | None -> ()
       | Some x ->
         line_known i q.lines; is_said_line_def (Some x); let r = told_names q.lines (c - 1Z) b in told_is q kx ky (c - 1Z) (Some x) b k; is_among_def r all k; first_is x.name 1Z q.lines; length_told q.rim kx ky x.name q.lines v;
         rising_on before (key x.name) r x; In_texts.Sort.one_of k (key x.name); is_said_line_def before;
         (match before with None -> () | Some w -> compared_is w.name x.name; In_texts.Sort.order_back (key w.name) (key x.name)))
    | _ -> ()
[@@decreases c]

(* And the other way: the figures of rising names, each of a line, are told. *)
let rec (names_told @ total) (q : {q : basin | all_said q.lines}) (kx : t) (ky : t) (ks : t list list) (before : {b : line option | is_said_line b && is_before b ks})
    (know : (k : t list) -> {u : unit | is_among ks (line_keys q.lines) k}) (rest : t option list) :
    {u : unit | let c = In_texts.Rule_spec.tally ks in let a = rivers_out (ground kx ky) (sides q.rim) (line_keys q.lines) q.lines ks rest in
       0Z <= c && rivers_told q kx ky c before a && told_names q.lines c a === ks && from_place (2Z * c) a === rest} =
  let c = In_texts.Rule_spec.tally ks in let all = line_keys q.lines in let g = ground kx ky in let a = rivers_out g (sides q.rim) all q.lines ks rest in
  rivers_told_def q kx ky c before a; told_names_def q.lines c a; In_texts.Rule_spec.tally_def ks; rivers_out_def g (sides q.rim) all q.lines ks rest; from_place_def (2Z * c) a;
  match ks with
  | [] -> ()
  | k :: r ->
    know k; is_among_def ks all k; In_texts.Sort.has_def k ks; In_texts.Sort.one_of k k; line_found k 1Z q.lines; let i = In_texts.Rule_spec.place_in k 1Z all in
    (match line_at i q.lines with
     | None -> ()
     | Some x ->
       line_known i q.lines; is_said_line_def (Some x); rising_on before k r x; let v = in_mm (river_length g (sides q.rim) k q.lines) in length_told q.rim kx ky x.name q.lines v; first_is x.name 1Z q.lines;
       names_told q kx ky r (Some x) (fun h -> know h; is_among_def ks all h; is_among_def r all h; In_texts.Sort.has_def h ks) rest; from_place_def (2Z * c - 1Z) (Some v :: rivers_out g (sides q.rim) all q.lines r rest);
       is_said_line_def before; (match before with None -> () | Some w -> compared_is w.name x.name; In_texts.Sort.order_back (key w.name) (key x.name)))

(* {1 No river is missing} *)

let rec (river_there @ total) (q : {q : basin | all_said q.lines}) (kx : t) (ky : t) (c : t) (before : line option) (a : {a : t option list | rivers_told q kx ky c before a}) (name : {b : In_texts.Cell_spec.bag | Asked_form.is_text b}) :
    {u : unit | has_river q c a name === has (key name) (told_names q.lines c a)} =
  rivers_told_def q kx ky c before a; has_river_def q c a name; told_names_def q.lines c a; In_texts.Sort.has_def (key name) (told_names q.lines c a);
  if c <= 0Z then () else match a with
    | Some i :: Some _ :: b -> (match line_at i q.lines with None -> () | Some x -> river_there q kx ky (c - 1Z) (Some x) b name; line_known i q.lines; compared_is x.name name; In_texts.Sort.order_back (key name) (key x.name))
    | _ -> ()
[@@decreases if c <= 0Z then 0Z else c]
let rec (all_there @ total) (q : {q : basin | all_said q.lines}) (kx : t) (ky : t) (c : t) (before : line option) (a : {a : t option list | rivers_told q kx ky c before a}) (l : {l : line list | all_said l && all_have_rivers q c a l}) (k : t list) :
    {u : unit | not (has k (line_keys l)) || has k (told_names q.lines c a)} =
  all_have_rivers_def q c a l; line_keys_def l; all_said_def l; In_texts.Sort.has_def k (line_keys l); match l with [] -> () | x :: r -> all_there q kx ky c before a r k; river_there q kx ky c before a x.name; In_texts.Sort.one_of k (key x.name)
let rec (all_covered @ total) (q : {q : basin | all_said q.lines}) (kx : t) (ky : t) (c : t) (before : line option) (a : {a : t option list | rivers_told q kx ky c before a}) (l : {l : line list | all_said l})
    (know : (k : t list) -> {u : unit | not (has k (line_keys l)) || has k (told_names q.lines c a)}) : {u : unit | all_have_rivers q c a l} =
  all_have_rivers_def q c a l; line_keys_def l; all_said_def l;
  match l with
  | [] -> ()
  | x :: r -> let one (k : t list) : {u : unit | has k (line_keys l) === (k === key x.name || has k (line_keys r))} = In_texts.Sort.has_def k (line_keys l); In_texts.Sort.one_of k (key x.name) in
    all_covered q kx ky c before a r (fun k -> know k; one k); river_there q kx ky c before a x.name; know (key x.name); one (key x.name)

(* {1 Polygons}  The number below the line of a shared area is above 0 for every two outlines: the lemmas are those that native/shape_chains has for the area of one. *)

let (shared_above @ total) (s : Area_spec.surface) (u : {u : t | 0Z < u}) (a : outline) (b : outline) : {r : unit | 0Z < (Area_spec.shared s u a b).Area_spec.d} =
  Area_spec.shared_def s u a b; Area_spec.zero_def (); let other = Area_spec.near (Area_spec.shape_box a Area_spec.Nothing) b in let shape = Area_spec.near (Area_spec.shape_box other Area_spec.Nothing) a in
  match Area_spec.shape_box shape Area_spec.Nothing with
  | Area_spec.Nothing -> ()
  | Area_spec.Box (_, _, south, north) ->
    (match Area_spec.shape_box other Area_spec.Nothing with
     | Area_spec.Nothing -> ()
     | Area_spec.Box (_, _, south2, north2) ->
       let low = Area_spec.most south south2 in let high = Area_spec.least north north2 in
       let m = Area_spec.edges (-1Z) (-1Z) other [] in let l = Area_spec.edges 0Z 1Z shape m in Below_laws.edges_above_def []; Below_laws.all_edges_above (-1Z) (-1Z) other []; Below_laws.all_edges_above 0Z 1Z shape m;
       Area_spec.measured_def s u false l low high; let j = low / u in let r = Area_spec.strips s u false l high j (j * u) in Below_laws.strips_above s u false l high j (j * u);
       Below_laws.sum_above 24Z r; let f = Area_spec.sum 24Z r in Area_spec.in_cm2_def u f; Below_laws.above_two u u; Below_laws.above_two f.Area_spec.d (u * u); Below_laws.reduced_above { Area_spec.n = 10Z * f.Area_spec.n; d = f.Area_spec.d * (u * u) })

let (from_none @ total) (n : t) : {u : unit | from_place n [] === []} = from_place_def n []
let rec (from_both @ total) (m : {m : t | 0Z <= m}) (n : {n : t | 0Z <= n}) (a : t option list) : {u : unit | from_place (m + n) a === from_place n (from_place m a)} =
  from_place_def (m + n) a; from_place_def m a; from_none n; if m = 0Z then () else match a with [] -> () | _ :: r -> from_both (m - 1Z) n r
[@@decreases m]
let rec (lakes_are @ total) (o : outline) (l : lake list) (a : t option list) (rest : {r : t option list | match r with [] -> false | _ :: _ -> true}) :
    {u : unit | 0Z <= lakes_in l && (lakes_told o l a && from_place (lakes_in l) a === rest) === (a === lakes_out o l rest)} =
  lakes_told_def o l a; lakes_in_def l; lakes_out_def o l rest; from_place_def (lakes_in l) a;
  match l with
  | [] -> ()
  | x :: r ->
    lakes_are o r a rest; Areas_spec.units_def (); Areas_plain.hundredth_def (); let u = Areas_spec.units () in let f = Area_spec.shared Area_spec.Steps u x.shore o in shared_above Area_spec.Steps u x.shore o; Areas_spec.nearest_def f;
    match a with [] -> () | v :: b -> lakes_are o r b rest; (match v with None -> () | Some v -> Areas_laws.nearest_is f.Area_spec.n f.Area_spec.d v)

(* {1 The answer} *)

let (basin_is @ total) (q : {q : basin | land_fits q.rim && not (without_scales q) && all_said q.lines}) (a : t option list) : {u : unit | basin_told q a === (a === basin_answer q)} =
  let o = Handed.land_of q.rim in basin_told_def q a; basin_answer_def q; without_scales_def q; Body_laws.scaled_is q.rim;
  match scales_of q.rim with
  | None -> ()
  | Some k ->
    let g = ground k.kx k.ky in scale_of_def k; let e = sides q.rim in let all = line_keys q.lines in let names = In_texts.Rule_spec.sorted all in In_texts.Sort.sorted_rises all;
    let ends = [ Some k.east; Some k.north; Some k.kx; Some k.ky ] in let lakes = lakes_out q.rim q.lakes ends in let m = lakes_in q.lakes in
    match a with
    | Some c :: b ->
      (let kx = k.kx in let ky = k.ky in let n = In_texts.Rule_spec.tally names in let own = rivers_out g e all q.lines names lakes in is_said_line_def None; is_before_def None names;
       names_told q kx ky names None (fun t -> is_among_def names all t; In_texts.Sort.sorted_told all t) lakes; lakes_are q.rim q.lakes lakes ends; from_both (2Z * n) m own;
       Body_laws.middle_is o 1Z (Some k.east); Body_laws.middle_is o 2Z (Some k.north); Body_laws.scales_are (middle o 2Z) (Some kx) (Some ky);
       all_covered q kx ky n None own q.lines (fun t -> In_texts.Sort.sorted_told all t));
      if 0Z <= c && basin_told q a then begin
        from_both (2Z * c) m b;
        match from_place (2Z * c + m) b with
        | east :: north :: Some kx :: Some ky :: [] ->
          Body_laws.middle_is o 1Z east; Body_laws.middle_is o 2Z north; Body_laws.scales_are (middle o 2Z) (Some kx) (Some ky);
          let ks = told_names q.lines c b in let later = from_place (2Z * c) b in lakes_are q.rim q.lakes later ends; told_is q kx ky c None b []; is_before_def None ks;
          In_texts.Sort.one_list ks names (fun t -> told_is q kx ky c None b t; is_among_def ks all t; In_texts.Sort.sorted_told all t; all_there q kx ky c None b q.lines t)
        | _ -> () end
      else ()
    | _ -> ()

(* {1 Refusals} *)

let rec (ways_are @ total) (p : ring list) : {u : unit | things_of_ways p = part_size p} = things_of_ways_def p; part_size_def p; match p with [] -> () | r :: s -> Land_laws.corners_are r; ways_are s
let rec (lines_are @ total) (l : line list) :
    {u : unit | lines_in l = many l && things_of_lines l = lines_size l && some_line_long l === not (line_names_fit l) && some_line_far l === not (lines_fit l)} =
  lines_in_def l; many_def l; things_of_lines_def l; lines_size_def l; some_line_long_def l; line_names_fit_def l; some_line_far_def l; lines_fit_def l;
  match l with [] -> () | x :: r -> lines_are r; ways_are x.ways; Land_laws.part_is x.ways; name_long_def x.name; name_fits_def x.name
let rec (lakes_all @ total) (l : lake list) :
    {u : unit | lakes_in l = many l && things_of_lakes l = lakes_size l && some_lake_long l === not (lake_names_fit l) && some_lake_far l === not (lakes_fit l)} =
  lakes_in_def l; many_def l; things_of_lakes_def l; lakes_size_def l; some_lake_long_def l; lake_names_fit_def l; some_lake_far_def l; lakes_fit_def l;
  match l with [] -> () | x :: r -> lakes_all r; Land_laws.land_things x.shore; Land_laws.land_is x.shore; name_long_def x.called; name_fits_def x.called
let (basin_refusal_is @ total) (q : basin) :
    {u : unit | basin_refusal q === (if basin_too_much q then 12Z else if basin_out_of_range q then 13Z else if without_scales q then 14Z else 0Z)
       && (not (basin_refusal q = 0Z) || (land_fits q.rim && not (without_scales q)))} =
  basin_refusal_def q; basin_too_much_def q; basin_out_of_range_def q; without_scales_def q; lines_are q.lines; lakes_all q.lakes; Land_laws.land_things q.rim; Land_laws.land_is q.rim;
  if land_fits q.rim then Body_laws.scaled_is q.rim else ()
