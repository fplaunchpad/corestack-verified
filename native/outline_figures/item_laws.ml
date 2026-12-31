(* Laws of the answers of section 4, for a reader who does not want to read a definition: about lists of any length. The number 0 of an answer is the 0 at its front, then come the
   number of the large ones, `cut` and the number of the named ones. *)
open Bigint
open Land_spec
open Plain
open Named_spec
open Named_plain
open Item_plain
open Answer_plain

let[@def transparent] fine (q : named) : bool = not (named_words_bad q)
let rec (out_behind @ total) (n : {n : t | 0Z <= n}) (a : t option list) (i : {i : t | 0Z <= i}) : {u : unit | out (behind_of n a) i === out a (n + i)} =
  behind_of_def n a; out_def a (n + i); out_def [] i; if n = 0Z then () else match a with [] -> () | _ :: b -> out_behind (n - 1Z) b i
let rec (large_low @ total) (q : named) (l : outline list) : {u : unit | 0Z <= large_count q l} = large_count_def q l; match l with [] -> () | _ :: r -> large_low q r
let rec (polygons_low @ total) (l : outline list) : {u : unit | 0Z <= Towns_plain.watersheds_in l} = Towns_plain.watersheds_in_def l; match l with [] -> () | _ :: r -> polygons_low r
let rec (ridges_low @ total) (l : part list) : {u : unit | 0Z <= ridges_in l} = ridges_in_def l; match l with [] -> () | _ :: r -> ridges_low r

(* {1 The parts of an answer} *)

let rec (named_part @ total) (q : named) (cut : t) (j : {j : t | 1Z <= j}) (k : t) (last : t) (a : {a : t option list | named_from q cut j k last a}) (i : {i : t | j <= i && i <= k}) :
    {u : unit | match out a (3Z * (i - j)), out a (3Z * (i - j) + 1Z), out a (3Z * (i - j) + 2Z) with Some p, Some v, Some w -> is_named q i p v w | _ -> false} =
  named_from_def q cut j k last a; let n = 3Z * (i - j) in out_def a n; out_def a (n + 1Z); out_def a (n + 2Z);
  match a with
  | Some p :: Some v :: Some w :: b ->
    let a1 = Some v :: Some w :: b in let a2 = Some w :: b in out_def a1 (n - 1Z); out_def a1 n; out_def a1 (n + 1Z); out_def a2 (n - 2Z); out_def a2 (n - 1Z); out_def a2 n;
    if i = j then () else named_part q cut (j + 1Z) k p b i
  | _ -> ()
[@@decreases if k < j then 0Z else k - j + 1Z]
let rec (areas_part @ total) (q : named) (cut : t) (j : {j : t | 1Z <= j}) (k : {k : t | j <= k + 1Z}) (last : t) (a : {a : t option list | named_from q cut j k last a}) :
    {u : unit | areas_told q q.polygons (behind_of (3Z * (k - j + 1Z)) a) && (if k < j then cut = flag (is_cut_at q last) else match out a (3Z * (k - j)) with Some p -> cut = flag (is_cut_at q p) | None -> false)} =
  named_from_def q cut j k last a; let n = 3Z * (k - j + 1Z) in behind_of_def n a;
  if k < j then ()
  else match a with
    | Some p :: Some v :: Some w :: b ->
      let a1 = Some v :: Some w :: b in let a2 = Some w :: b in behind_of_def (n - 1Z) a1; behind_of_def (n - 2Z) a2; areas_part q cut (j + 1Z) k p b;
      out_def a (n - 3Z); out_def a1 (n - 4Z); out_def a2 (n - 5Z)
    | _ -> ()
[@@decreases if k < j then 0Z else k - j + 1Z]
let rec (area_part @ total) (q : named) (l : outline list) (a : {a : t option list | areas_told q l a}) (i : {i : t | 1Z <= i}) :
    {u : unit | ridges_told q q.ridges (behind_of (Towns_plain.watersheds_in l) a)
      && (match polygon_at i l with None -> true | Some o -> match out a (i - 1Z) with Some v -> let f = ground_in q o in is_nearest f.Area_spec.n f.Area_spec.d v | None -> false)} =
  areas_told_def q l a; polygon_at_def i l; Towns_plain.watersheds_in_def l; behind_of_def (Towns_plain.watersheds_in l) a; out_def a (i - 1Z);
  match l with [] -> () | _ :: r -> polygons_low r; (match a with Some _ :: b -> area_part q r b (if i = 1Z then 1Z else i - 1Z) | _ -> ())
let rec (ridge_part @ total) (q : named) (l : part list) (a : {a : t option list | ridges_told q l a}) (i : {i : t | 1Z <= i}) :
    {u : unit | places_told q q.places (behind_of (ridges_in l) a) && (match ridge_at i l with None -> true | Some w -> out a (i - 1Z) === Some (flag (Wide_spec.line_in (wide q) w)))} =
  ridges_told_def q l a; ridge_at_def i l; ridges_in_def l; behind_of_def (ridges_in l) a; out_def a (i - 1Z);
  match l with [] -> () | _ :: r -> ridges_low r; (match a with Some _ :: b -> ridge_part q r b (if i = 1Z then 1Z else i - 1Z) | _ -> ())
let rec (place_part @ total) (q : named) (l : Area_spec.corner option list) (a : {a : t option list | places_told q l a}) (i : {i : t | 1Z <= i}) :
    {u : unit | match place_at i l with None -> true
      | Some None -> out a (2Z * i - 2Z) === None && out a (2Z * i - 1Z) === Some 4Z
      | Some (Some c) -> out a (2Z * i - 2Z) === Some (flag (Wide_spec.place_in (wide q) c)) && out a (2Z * i - 1Z) === Some 0Z} =
  places_told_def q l a; place_at_def i l; out_def a (2Z * i - 2Z); out_def a (2Z * i - 1Z);
  match l with [] -> () | _ :: r -> (match a with _ :: Some why :: b -> let c = Some why :: b in out_def c (2Z * i - 3Z); out_def c (2Z * i - 2Z); if i = 1Z then () else place_part q r b (i - 1Z) | _ -> ())

(* {1 The answer}  [value_of] is a value of it by its number, 0 the first. The named ones begin at number 4, the areas at 4 + 3 k when k are named, and then come the ridges and the
   places, two values for each. *)

let[@def] value_of (q : named) (i : t) : t option = out (Some 0Z :: named_answer q) i
let[@def] areas_from (q : named) : t = 4Z + 3Z * named_count q
let[@def] ridges_from (q : named) : t = areas_from q + Towns_plain.watersheds_in q.polygons
let[@def] places_from (q : named) : t = ridges_from q + ridges_in q.ridges
let[@def] tail_of (q : named) : t option list = behind_of 3Z (named_answer q)
let (tail_is @ total) (q : {q : named | fine q}) :
    {u : unit | 0Z <= named_count q && value_of q 1Z === Some (large_count q q.polygons) && value_of q 3Z === Some (named_count q) && (match value_of q 2Z with Some cut -> named_from q cut 1Z (named_count q) 0Z (tail_of q) | None -> false)} =
  let a = named_answer q in Named_laws.named_are q a; named_told_def q a; named_count_def q; large_low q q.polygons; named_words_bad_def q; outside_def 0Z q.top 1_000_000Z; tail_of_def q;
  let b = Some 0Z :: a in value_of_def q 1Z; value_of_def q 2Z; value_of_def q 3Z; out_def b 1Z; out_def b 2Z; out_def b 3Z; out_def a 0Z; out_def a 1Z; out_def a 2Z; behind_of_def 3Z a;
  match a with
  | _ :: b -> out_def b 0Z; out_def b 1Z; behind_of_def 2Z b; (match b with _ :: c -> out_def c 0Z; behind_of_def 1Z c; (match c with _ :: d -> behind_of_def 0Z d | _ -> ()) | _ -> ())
  | _ -> ()
let (value_behind @ total) (q : named) (i : {i : t | 0Z <= i}) : {u : unit | value_of q (4Z + i) === out (tail_of q) i} =
  value_of_def q (4Z + i); out_def (Some 0Z :: named_answer q) (4Z + i); tail_of_def q; out_behind 3Z (named_answer q) i
(* The one with the number [j]: it is large, and j - 1 large ones are in front of it. *)
let (named_at @ total) (q : {q : named | fine q}) (j : {j : t | 1Z <= j && j <= named_count q}) :
    {u : unit | match value_of q (3Z * j + 1Z), value_of q (3Z * j + 2Z), value_of q (3Z * j + 3Z) with Some p, Some v, Some w -> is_named q j p v w | _ -> false} =
  tail_is q; let n = 3Z * (j - 1Z) in value_behind q n; value_behind q (n + 1Z); value_behind q (n + 2Z); match value_of q 2Z with Some cut -> named_part q cut 1Z (named_count q) 0Z (tail_of q) j | None -> ()
let (areas_tail @ total) (q : {q : named | fine q}) : {u : unit | 0Z <= named_count q && areas_told q q.polygons (behind_of (3Z * named_count q) (tail_of q))} =
  tail_is q; match value_of q 2Z with Some cut -> areas_part q cut 1Z (named_count q) 0Z (tail_of q) | None -> ()
(* The area of each polygon, whatever the others are. *)
let (area_at @ total) (q : {q : named | fine q}) (i : {i : t | 1Z <= i}) :
    {u : unit | match polygon_at i q.polygons with None -> true | Some o -> match value_of q (areas_from q + i - 1Z) with Some v -> let f = ground_in q o in is_nearest f.Area_spec.n f.Area_spec.d v | None -> false} =
  areas_tail q; let n = 3Z * named_count q in areas_from_def q; let b = behind_of n (tail_of q) in area_part q q.polygons b i; out_behind n (tail_of q) (i - 1Z); value_behind q (n + i - 1Z)
let (ridges_tail @ total) (q : {q : named | fine q}) (i : {i : t | 0Z <= i}) :
    {u : unit | let b = behind_of (Towns_plain.watersheds_in q.polygons) (behind_of (3Z * named_count q) (tail_of q)) in ridges_told q q.ridges b && out b i === value_of q (ridges_from q + i)} =
  areas_tail q; let n = 3Z * named_count q in areas_from_def q; ridges_from_def q; let m = Towns_plain.watersheds_in q.polygons in polygons_low q.polygons; let b = behind_of n (tail_of q) in area_part q q.polygons b 1Z;
  out_behind m b i; out_behind n (tail_of q) (m + i); value_behind q (n + m + i)
let (ridge_told @ total) (q : {q : named | fine q}) (i : {i : t | 1Z <= i}) :
    {u : unit | match ridge_at i q.ridges with None -> true | Some w -> value_of q (ridges_from q + i - 1Z) === Some (flag (Wide_spec.line_in (wide q) w))} =
  ridges_tail q (i - 1Z); ridge_part q q.ridges (behind_of (Towns_plain.watersheds_in q.polygons) (behind_of (3Z * named_count q) (tail_of q))) i
let (place_told @ total) (q : {q : named | fine q}) (i : {i : t | 1Z <= i}) :
    {u : unit | let n = places_from q + 2Z * i in match place_at i q.places with None -> true
      | Some None -> value_of q (n - 2Z) === None && value_of q (n - 1Z) === Some 4Z
      | Some (Some c) -> value_of q (n - 2Z) === Some (flag (Wide_spec.place_in (wide q) c)) && value_of q (n - 1Z) === Some 0Z} =
  let r = ridges_in q.ridges in ridges_low q.ridges; places_from_def q; ridges_tail q (r + 2Z * i - 2Z); ridges_tail q (r + 2Z * i - 1Z);
  let b = behind_of (Towns_plain.watersheds_in q.polygons) (behind_of (3Z * named_count q) (tail_of q)) in ridge_part q q.ridges b 1Z; let c = behind_of r b in place_part q q.places c i; out_behind r b (2Z * i - 2Z); out_behind r b (2Z * i - 1Z)

(* {1 None is skipped}  Each large polygon has a number, and is named at it when it is at most `top`. *)

let rec (less_than_all @ total) (q : named) (f : Area_spec.fraction) (p : t) (i : t) (l : outline list) :
    {u : unit | 0Z <= front_count q f p i l && front_count q f p i l <= large_count q l && (match polygon_at (p - i + 1Z) l with None -> true | Some o -> not (is_large q o && ground_in q o === f) || front_count q f p i l < large_count q l)} =
  front_count_def q f p i l; large_count_def q l; polygon_at_def (p - i + 1Z) l; match l with [] -> () | o :: r -> less_than_all q f p (i + 1Z) r; in_front_def q (ground_in q o) i f p
let (rank_fits @ total) (q : {q : named | fine q}) (p : t) :
    {u : unit | match polygon_at p q.polygons with None -> true | Some o -> not (is_large q o) || (1Z <= rank q o p && rank q o p <= large_count q q.polygons)} =
  match polygon_at p q.polygons with None -> () | Some o -> rank_def q o p; less_than_all q (ground_in q o) p 1Z q.polygons
let (named_where @ total) (q : {q : named | fine q}) (p : t) :
    {u : unit | match polygon_at p q.polygons with None -> true | Some o -> not (is_large q o && rank q o p <= q.top) || (rank q o p <= named_count q && value_of q (3Z * rank q o p + 1Z) === Some p)} =
  match polygon_at p q.polygons with
  | None -> ()
  | Some o ->
    if is_large q o && rank q o p <= q.top then begin
      let j = rank q o p in rank_def q o p; rank_fits q p; named_count_def q; named_at q j; let f = ground_in q o in Named_laws.ground_is q o; named_words_bad_def q; outside_def 1Z q.unit_ 1_000_000_000Z;
      let v = near f.Area_spec.n f.Area_spec.d in let _ : {u : unit | 0Z < f.Area_spec.d * q.unit_} = () in let w = near f.Area_spec.n (f.Area_spec.d * q.unit_) in Named_laws.nearest_is f.Area_spec.n f.Area_spec.d v; Named_laws.nearest_is f.Area_spec.n (f.Area_spec.d * q.unit_) w;
      is_named_def q j p v w; let s = Named_laws.put_in_order q in Named_laws.put_in_order_def q; Named_laws.all_large_def q 1Z q.polygons; Named_laws.large_are q 1Z q.polygons;
      Named_laws.order_counts q.order q.least 1Z (areas_of (region_with q) q.polygons) { amount = 0Z; over = 1Z; place = 0Z }; let _ : {u : unit | j <= how_many s} = () in
      Named_laws.named_is q j p v w; (match value_of q (3Z * j + 1Z), value_of q (3Z * j + 2Z), value_of q (3Z * j + 3Z) with Some p2, Some v2, Some w2 -> Named_laws.named_is q j p2 v2 w2 | _ -> ()) end
    else ()

(* {1 The number that is cut} *)

let (cut_told @ total) (q : {q : named | fine q}) :
    {u : unit | let k = named_count q in if k = 0Z then value_of q 2Z === Some 0Z else match value_of q (3Z * k + 1Z) with Some p -> value_of q 2Z === Some (flag (is_cut_at q p)) | None -> false} =
  tail_is q; let k = named_count q in is_cut_at_def q 0Z; Named_laws.polygon_low 0Z q.polygons; flag_def (is_cut_at q 0Z); if k = 0Z then () else value_behind q (3Z * (k - 1Z)); match value_of q 2Z with Some cut -> areas_part q cut 1Z k 0Z (tail_of q) | None -> ()

(* {1 One polygon more} *)

let rec (one_more @ total) (q : named) (i : t) (o : outline) (l : outline list) :
    {u : unit | match with_polygon i o l with None -> true | Some m -> large_count q m = large_count q l + (if is_large q o then 1Z else 0Z) && Towns_plain.watersheds_in m = Towns_plain.watersheds_in l + 1Z && polygon_at i m === Some o} =
  with_polygon_def i o l; large_count_def q l; Towns_plain.watersheds_in_def l; polygon_at_def i l;
  if i = 1Z then begin let m = o :: l in large_count_def q m; Towns_plain.watersheds_in_def m; polygon_at_def i m end
  else match l with [] -> () | p :: r -> one_more q (i - 1Z) o r; (match with_polygon (i - 1Z) o r with None -> () | Some m -> large_count_def q (p :: m); Towns_plain.watersheds_in_def (p :: m); polygon_at_def i (p :: m))
let rec (others_stay @ total) (i : {i : t | 1Z <= i}) (o : outline) (l : outline list) (j : {j : t | 1Z <= j}) : {u : unit | match with_polygon i o l with None -> true | Some m -> polygon_at (if j < i then j else j + 1Z) m === polygon_at j l} =
  with_polygon_def i o l; let n = if j < i then j else j + 1Z in polygon_at_def j l;
  if i = 1Z then polygon_at_def n (o :: l) else match l with [] -> () | p :: r -> (match with_polygon (i - 1Z) o r with None -> () | Some m -> polygon_at_def n (p :: m)); if j = 1Z then () else others_stay (i - 1Z) o r (j - 1Z)
(* Two questions with one region, one margin and one `round` have the same areas for the same polygon, wherever it stands. *)
let[@def transparent] same_ground (q : named) (r : named) : bool @ ghost = ghost_ (q.margin = r.margin && q.round = r.round && q.region === r.region)
let (area_alone @ total) (q : {q : named | fine q}) (r : {r : named | fine r && same_ground q r}) (i : {i : t | 1Z <= i}) (j : {j : t | 1Z <= j && polygon_at j r.polygons === polygon_at i q.polygons}) :
    {u : unit | match polygon_at i q.polygons with None -> true | Some _ -> value_of q (areas_from q + i - 1Z) === value_of r (areas_from r + j - 1Z)} =
  area_at q i; area_at r j;
  match polygon_at i q.polygons with
  | None -> ()
  | Some o ->
    ground_in_def q o; ground_in_def r o; wide_def q; wide_def r; Named_laws.ground_is q o; let f = ground_in q o in
    (match value_of q (areas_from q + i - 1Z), value_of r (areas_from r + j - 1Z) with Some v, Some w -> Named_laws.nearest_is f.Area_spec.n f.Area_spec.d v; Named_laws.nearest_is f.Area_spec.n f.Area_spec.d w | _ -> ())
let (ridge_alone @ total) (q : {q : named | fine q}) (r : {r : named | fine r && same_ground q r}) (i : {i : t | 1Z <= i}) (j : {j : t | 1Z <= j && ridge_at j r.ridges === ridge_at i q.ridges}) :
    {u : unit | match ridge_at i q.ridges with None -> true | Some _ -> value_of q (ridges_from q + i - 1Z) === value_of r (ridges_from r + j - 1Z)} = ridge_told q i; ridge_told r j; wide_def q; wide_def r
let (place_alone @ total) (q : {q : named | fine q}) (r : {r : named | fine r && same_ground q r}) (i : {i : t | 1Z <= i}) (j : {j : t | 1Z <= j && place_at j r.places === place_at i q.places}) :
    {u : unit | match place_at i q.places with None -> true | Some _ -> value_of q (places_from q + 2Z * i - 2Z) === value_of r (places_from r + 2Z * j - 2Z) && value_of q (places_from q + 2Z * i - 1Z) === value_of r (places_from r + 2Z * j - 1Z)} =
  place_told q i; place_told r j; wide_def q; wide_def r

(* {1 No margin}  Then `round` changes nothing. *)

let (round_alike @ total) (q : {q : named | q.margin = 0Z}) (n : t) : {u : unit | named_answer (with_round n q) === named_answer q} =
  let r = with_round n q in with_round_def n q; Wide_spec.region_of_def q.margin q.round q.region; Wide_spec.region_of_def q.margin n q.region; region_with_def q; region_with_def r; named_answer_def q; named_answer_def r;
  let g = region_with q in let a = areas_of g q.polygons in let s = in_order q.order (large q.least 1Z a) in told_def q g a s; told_def r g a s

(* {1 How many values an answer has} *)

let rec (places_long @ total) (q : named) (l : Area_spec.corner option list) (a : {a : t option list | places_told q l a}) : {u : unit | size a = 2Z * Towns_plain.places_in l} =
  places_told_def q l a; Towns_plain.places_in_def l; size_def a; match l with [] -> () | _ :: r -> (match a with _ :: Some why :: b -> size_def (Some why :: b); places_long q r b | _ -> ())
let rec (ridges_long @ total) (q : named) (l : part list) (a : {a : t option list | ridges_told q l a}) : {u : unit | size a = ridges_in l + 2Z * Towns_plain.places_in q.places} =
  ridges_told_def q l a; ridges_in_def l; size_def a; match l with [] -> places_long q q.places a | _ :: r -> (match a with Some _ :: b -> ridges_long q r b | _ -> ())
let rec (areas_long @ total) (q : named) (l : outline list) (a : {a : t option list | areas_told q l a}) : {u : unit | size a = Towns_plain.watersheds_in l + ridges_in q.ridges + 2Z * Towns_plain.places_in q.places} =
  areas_told_def q l a; Towns_plain.watersheds_in_def l; size_def a; match l with [] -> ridges_long q q.ridges a | _ :: r -> (match a with Some _ :: b -> areas_long q r b | _ -> ())
let rec (named_long @ total) (q : named) (cut : t) (j : t) (k : {k : t | j <= k + 1Z}) (last : t) (a : {a : t option list | named_from q cut j k last a}) :
    {u : unit | size a = 3Z * (k - j + 1Z) + Towns_plain.watersheds_in q.polygons + ridges_in q.ridges + 2Z * Towns_plain.places_in q.places} =
  named_from_def q cut j k last a; size_def a;
  if k < j then areas_long q q.polygons a
  else match a with Some p :: Some v :: Some w :: b -> let a2 = Some w :: b in size_def (Some v :: a2); size_def a2; named_long q cut (j + 1Z) k p b | _ -> ()
[@@decreases if k < j then 0Z else k - j + 1Z]
let (answer_long @ total) (q : {q : named | fine q}) :
    {u : unit | size (named_answer q) = 3Z + 3Z * named_count q + Towns_plain.watersheds_in q.polygons + ridges_in q.ridges + 2Z * Towns_plain.places_in q.places} =
  let a = named_answer q in Named_laws.named_are q a; named_words_bad_def q; outside_def 0Z q.top 1_000_000Z; named_told_def q a; named_count_def q; large_low q q.polygons; size_def a;
  match a with Some _ :: Some cut :: Some k :: b -> let a1 = Some k :: b in size_def (Some cut :: a1); size_def a1; named_long q cut 1Z k 0Z b | _ -> ()

(* When no polygon of a list is out of range, the one with the number [i] is not. *)
let rec (one_is_near @ total) (i : t) (l : outline list) : {u : unit | Towns_plain.region_far l || (match polygon_at i l with None -> true | Some o -> not (Land_plain.some_far o))} =
  Towns_plain.region_far_def l; polygon_at_def i l; match l with [] -> () | _ :: r -> if i = 1Z then () else one_is_near (i - 1Z) r

(* {1 The reply to the line of a question} *)

let (named_reply @ total) (q : named) (i : t) :
    {u : unit | let a = Question_spec.reply (Asked_form.asked (Asked_form.Named q)) in
      named_refusal q = Question_spec.refusal (Asked_form.Named q) && (if named_refusal q = 0Z then fine q && a === Some 0Z :: named_answer q && out a i === value_of q i else a === [ Some (named_refusal q) ] && not (out a 0Z === Some 0Z))} =
  let s = Asked_form.Named q in Reading.question_back s; Question_spec.reply_def (Asked_form.asked s); Question_spec.answered_def s; Question_spec.refusal_def s; Question_spec.answer_def s; Cell_spec.refuse_def (named_refusal q); Named_laws.named_refusal_is q; value_of_def q i; out_def (Question_spec.reply (Asked_form.asked s)) 0Z
