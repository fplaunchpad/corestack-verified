(* Laws of the answers, for a reader who does not want to read a definition: about lists of any length. build.sh says each of them once more for the answer that is given to a line. *)
open Bigint
open Land_spec
open Handed
open Plain
open Villages_plain
open Towns_spec
open Towns_plain
open Answer_plain

(* {1 The values of an answer}  Those of place [i] are number 2 i - 1 and 2 i of the answer, behind the 0 at its front. *)

let (out_next @ total) (v : t option) (a : t option list) (i : {i : t | 1Z <= i}) : {u : unit | out (v :: a) i === out a (i - 1Z)} = out_def (v :: a) i
let rec (place_values @ total) (axis : t) (s : In_zones.Outline_spec.sums) (l : Area_spec.corner option list) (rest : t option list) (i : {i : t | 1Z <= i}) :
    {u : unit | match place_at i l with None -> true
      | Some p -> let c = town_side axis s p in let a = sides_out axis s l rest in out a (2Z * i - 2Z) === c.Cell_spec.v && out a (2Z * i - 1Z) === Some c.Cell_spec.why} =
  place_at_def i l; sides_out_def axis s l rest; let a = sides_out axis s l rest in
  match l with
  | [] -> ()
  | p :: r ->
    let c = town_side axis s p in let b = sides_out axis s r rest in Cell_spec.put_def c b; let d = Some c.Cell_spec.why :: b in
    if i = 1Z then begin out_def a 0Z; out_next c.Cell_spec.v d 1Z; out_def d 0Z end
    else begin out_next c.Cell_spec.v d (2Z * i - 2Z); out_next (Some c.Cell_spec.why) b (2Z * i - 3Z); out_next c.Cell_spec.v d (2Z * i - 1Z); out_next (Some c.Cell_spec.why) b (2Z * i - 2Z); place_values axis s r rest (i - 1Z) end
let rec (centre_values @ total) (axis : t) (s : In_zones.Outline_spec.sums) (l : Area_spec.corner option list) (rest : t option list) (k : {k : t | 0Z <= k}) :
    {u : unit | out (sides_out axis s l rest) (2Z * places_in l + k) === out rest k && 0Z <= places_in l} =
  places_in_def l; sides_out_def axis s l rest;
  match l with
  | [] -> ()
  | p :: r ->
    let c = town_side axis s p in let b = sides_out axis s r rest in Cell_spec.put_def c b; centre_values axis s r rest k; let d = Some c.Cell_spec.why :: b in let n = 2Z * places_in l + k in
    out_next c.Cell_spec.v d n; out_next (Some c.Cell_spec.why) b (n - 1Z)

(* A question that is not refused: what stands at place [i]. *)
let[@def transparent] asked_well (q : towns) : bool = region_fits q.region && 0Z <= q.axis && q.axis <= 1Z
let (answer_at @ total) (q : {q : towns | asked_well q}) (i : {i : t | 1Z <= i}) :
    {u : unit | match place_at i q.places with None -> true | Some p -> let a = Some 0Z :: towns_answer q in let c = town_side q.axis (Towns_laws.sums_of q) p in out a (2Z * i - 1Z) === c.Cell_spec.v && out a (2Z * i) === Some c.Cell_spec.why} =
  let s = Towns_laws.sums_of q in Towns_laws.sums_of_def q; towns_answer_def q; let b = towns_answer q in place_values q.axis s q.places (centre_shown s) i; out_next (Some 0Z) b (2Z * i - 1Z); out_next (Some 0Z) b (2Z * i)

(* {1 The side in plain comparisons} *)

let[@def transparent] compares (single : bool) (v : t option) (px : t) (x : t) (py : t) (y : t) : bool @ ghost = ghost_ (
  (v === Some 2Z) === (x < px && y < py) && (v === Some 4Z) === (x < px && py < y) && (v === Some 6Z) === (px < x && py < y) && (v === Some 8Z) === (px < x && y < py)
  && (if single then (v === Some 1Z) === (px = x && y < py) && (v === Some 3Z) === (x < px && py = y) && (v === Some 5Z) === (px = x && py < y) && (v === Some 7Z) === (px < x && py = y) && (v === Some 0Z) === (px = x && py = y)
      else (v === Some 0Z) === (px = x || py = y)))
let (side_compares @ total) (q : {q : towns | asked_well q && 0Z < region_total 0Z q.region}) (i : {i : t | 1Z <= i}) :
    {u : unit | match place_at i q.places with Some (Some c) -> let a = Some 0Z :: towns_answer q in let n = 3Z * region_total 0Z q.region in
      out a (2Z * i) === Some 0Z && compares (q.axis = 1Z) (out a (2Z * i - 1Z)) (n * c.Area_spec.x) (region_total 1Z q.region) (n * c.Area_spec.y) (region_total 2Z q.region) | _ -> true} =
  answer_at q i; Towns_laws.sums_are q; let s = Towns_laws.sums_of q in
  match place_at i q.places with
  | Some (Some c) ->
    town_side_def q.axis s (Some c); side_of_def q.axis s c; Cell_spec.known_def (side_of q.axis s c); let n = 3Z * s.In_zones.Outline_spec.a in let px = n * c.Area_spec.x in let py = n * c.Area_spec.y in
    let x = s.In_zones.Outline_spec.mx in let y = s.In_zones.Outline_spec.my in Side_spec.side_with_def q.axis x y px py; Side_spec.side_def x y px py
  | _ -> ()
(* A place that is not there, and a region without a centre. *)
let (blank_place @ total) (q : {q : towns | asked_well q}) (i : {i : t | 1Z <= i}) :
    {u : unit | let a = Some 0Z :: towns_answer q in match place_at i q.places with None -> true | Some p ->
      if region_total 0Z q.region <= 0Z then out a (2Z * i - 1Z) === None && out a (2Z * i) === Some 5Z else match p with None -> out a (2Z * i - 1Z) === None && out a (2Z * i) === Some 4Z | Some _ -> true} =
  answer_at q i; Towns_laws.sums_are q; Cell_spec.missing_def 5Z; Cell_spec.missing_def 4Z; match place_at i q.places with None -> () | Some p -> town_side_def q.axis (Towns_laws.sums_of q) p
let (centre_at @ total) (q : {q : towns | asked_well q}) :
    {u : unit | let a = Some 0Z :: towns_answer q in let n = 2Z * places_in q.places in is_centre_of q.region (out a (n + 1Z)) (out a (n + 2Z)) && (region_total 0Z q.region > 0Z || out a (n + 1Z) === None && out a (n + 2Z) === None)} =
  let s = Towns_laws.sums_of q in Towns_laws.sums_of_def q; towns_answer_def q; Towns_laws.sums_are q; let c = centre_shown s in let b = towns_answer q in let n = 2Z * places_in q.places in
  centre_values q.axis s q.places c 0Z; centre_values q.axis s q.places c 1Z; out_next (Some 0Z) b (n + 1Z); out_next (Some 0Z) b (n + 2Z); centre_shown_def s;
  match c with [ e; f ] -> let r = [ f ] in out_def c 0Z; out_next e r 1Z; out_def r 0Z; Towns_laws.centre_said q e f | _ -> ()

(* {1 Each place alone} *)

let (alone_told @ total) (q : {q : towns | asked_well q}) (r : {r : towns | asked_well r && r.axis = q.axis && r.region === q.region}) (i : {i : t | 1Z <= i}) (j : {j : t | 1Z <= j && place_at j r.places === place_at i q.places}) :
    {u : unit | match place_at i q.places with None -> true | Some _ -> let a = Some 0Z :: towns_answer q in let b = Some 0Z :: towns_answer r in out a (2Z * i - 1Z) === out b (2Z * j - 1Z) && out a (2Z * i) === out b (2Z * j)} =
  answer_at q i; answer_at r j; Towns_laws.sums_of_def q; Towns_laws.sums_of_def r
(* `single` and `centre` give another side only where `centre` says 0, and there `single` gives one of the four that lie in one direction. *)
let (axis_told @ total) (q : {q : towns | asked_well q}) (i : {i : t | 1Z <= i}) :
    {u : unit | match place_at i q.places with None -> true | Some _ ->
      let a = Some 0Z :: towns_answer (with_axis 0Z q) in let b = Some 0Z :: towns_answer (with_axis 1Z q) in let v = out a (2Z * i - 1Z) in let w = out b (2Z * i - 1Z) in
      out a (2Z * i) === out b (2Z * i) && (v === w || v === Some 0Z && (w === Some 1Z || w === Some 3Z || w === Some 5Z || w === Some 7Z))} =
  let c = with_axis 0Z q in let d = with_axis 1Z q in with_axis_def 0Z q; with_axis_def 1Z q; answer_at c i; answer_at d i; Towns_laws.sums_of_def c; Towns_laws.sums_of_def d; let s = Towns_laws.sums_of c in
  match place_at i q.places with
  | None -> ()
  | Some p ->
    town_side_def 0Z s p; town_side_def 1Z s p;
    (match p with
     | None -> ()
     | Some c ->
       side_of_def 0Z s c; side_of_def 1Z s c; Cell_spec.known_def (side_of 0Z s c); Cell_spec.known_def (side_of 1Z s c); let n = 3Z * s.In_zones.Outline_spec.a in let px = n * c.Area_spec.x in let py = n * c.Area_spec.y in
       let x = s.In_zones.Outline_spec.mx in let y = s.In_zones.Outline_spec.my in Side_spec.side_with_def 0Z x y px py; Side_spec.side_with_def 1Z x y px py; Side_spec.side_def x y px py)

(* {1 A part or a hole more}  A part adds its own sums to those of the region, and a hole takes its own away. *)

let[@def transparent] sum_no (axis : t) : bool = 0Z <= axis && axis <= 2Z
let (one_part @ total) (axis : {k : t | sum_no k}) (p : part) (o : outline) : {u : unit | land_total axis (land_of (p :: o)) = land_total axis (land_of o) + land_total axis (land_of [ p ])} =
  land_of_def (p :: o); land_of_def [ p ]; land_of_def []; land_total_def axis (land_of (p :: o)); land_total_def axis (land_of [ p ]); land_total_def axis []
let rec (part_adds @ total) (axis : {k : t | sum_no k}) (i : t) (p : part) (o : outline) :
    {u : unit | match with_part i p o with None -> true | Some m -> land_total axis (land_of m) = land_total axis (land_of o) + land_total axis (land_of [ p ])} =
  with_part_def i p o; one_part axis p o; if i = 1Z then () else match o with [] -> () | q :: r -> part_adds axis (i - 1Z) p r; one_part axis q r; (match with_part (i - 1Z) p r with None -> () | Some m -> one_part axis q m)
let rec (ring_adds @ total) (axis : {k : t | sum_no k}) (i : t) (h : ring) (p : part) :
    {u : unit | match with_ring i h p with None -> true | Some m -> rings_total axis (part_of m) = rings_total axis (part_of p) + ring_total axis (ring_of h)} =
  with_ring_def i h p; part_of_def p; rings_total_def axis (part_of p);
  if i = 1Z then begin part_of_def (h :: p); rings_total_def axis (part_of (h :: p)) end
  else match p with [] -> () | r :: s -> ring_adds axis (i - 1Z) h s; (match with_ring (i - 1Z) h s with None -> () | Some m -> part_of_def (r :: m); rings_total_def axis (part_of (r :: m)))
let rec (hole_takes @ total) (axis : {k : t | sum_no k}) (j : t) (i : t) (h : ring) (o : outline) :
    {u : unit | match with_hole j i h o with None -> true | Some m -> land_total axis (land_of m) = land_total axis (land_of o) - ring_total axis (ring_of h)} =
  with_hole_def j i h o;
  match o with
  | [] -> ()
  | p :: s ->
    if j = 1Z then begin
      if i <= 1Z then () else begin
        with_ring_def i h p; land_of_def o; land_total_def axis (land_of o); part_of_def p;
        match p with
        | [] -> ()
        | r :: holes ->
          ring_adds axis (i - 1Z) h holes;
          (match with_ring (i - 1Z) h holes with None -> () | Some m -> let q = r :: m in part_of_def q; land_of_def (q :: s); land_total_def axis (land_of (q :: s))) end end
    else begin hole_takes axis (j - 1Z) i h s; one_part axis p s; match with_hole (j - 1Z) i h s with None -> () | Some m -> one_part axis p m end
let rec (region_part @ total) (axis : {k : t | sum_no k}) (w : t) (i : t) (p : part) (l : outline list) :
    {u : unit | match region_with_part w i p l with None -> true | Some m -> region_total axis m = region_total axis l + region_total axis [ [ p ] ]} =
  region_with_part_def w i p l; region_total_def axis [ [ p ] ]; region_total_def axis []; region_total_def axis l;
  match l with
  | [] -> ()
  | o :: r ->
    if w = 1Z then begin part_adds axis i p o; match with_part i p o with None -> () | Some m -> region_total_def axis (m :: r) end
    else begin region_part axis (w - 1Z) i p r; match region_with_part (w - 1Z) i p r with None -> () | Some m -> region_total_def axis (o :: m) end
let rec (region_hole @ total) (axis : {k : t | sum_no k}) (w : t) (j : t) (i : t) (h : ring) (l : outline list) :
    {u : unit | match region_with_hole w j i h l with None -> true | Some m -> region_total axis m = region_total axis l - ring_total axis (ring_of h)} =
  region_with_hole_def w j i h l; region_total_def axis l;
  match l with
  | [] -> ()
  | o :: r ->
    if w = 1Z then begin hole_takes axis j i h o; match with_hole j i h o with None -> () | Some m -> region_total_def axis (m :: r) end
    else begin region_hole axis (w - 1Z) j i h r; match region_with_hole (w - 1Z) j i h r with None -> () | Some m -> region_total_def axis (o :: m) end

(* {1 How the parts are shared out}  Only which parts there are matters, and not in which watershed or in which order. *)

let rec (without_told @ total) (axis : {k : t | sum_no k}) (p : part) (o : outline) :
    {u : unit | match without p o with None -> true
      | Some m -> land_total axis (land_of o) = land_total axis (land_of m) + land_total axis (land_of [ p ]) && land_size o = 1Z + part_size p + land_size m && land_fits o === (part_fits p && land_fits m)} @ ghost = ghost_ (
  without_def p o; land_size_def o; land_fits_def o;
  match o with
  | [] -> ()
  | q :: r -> one_part axis q r; without_told axis p r; (match without p r with None -> () | Some m -> one_part axis q m; land_size_def (q :: m); land_fits_def (q :: m)))
let rec (same_told @ total) (axis : {k : t | sum_no k}) (o : outline) (l : {l : outline | same_parts o l}) :
    {u : unit | land_total axis (land_of o) = land_total axis (land_of l) && land_size o = land_size l && land_fits o === land_fits l} @ ghost = ghost_ (
  same_parts_def o l; land_size_def o; land_fits_def o;
  match o with [] -> () | p :: r -> one_part axis p r; without_told axis p l; (match without p l with None -> () | Some m -> same_told axis r m))
let rec (size_joined @ total) (o : outline) (l : outline) : {u : unit | land_size (joined o l) = land_size o + land_size l} = joined_def o l; land_size_def o; land_size_def (joined o l); match o with [] -> () | _ :: r -> size_joined r l
let rec (region_size_is @ total) (l : outline list) : {u : unit | region_size l = land_size (all_parts l)} =
  region_size_def l; all_parts_def l; match l with [] -> land_size_def [] | o :: r -> region_size_is r; size_joined o (all_parts r)
let (shared_out @ total) (q : towns) (l : {l : outline list | same_parts (all_parts q.region) (all_parts l) && 1Z <= many l && many l <= 1_000_000Z && 1Z <= many q.region && many q.region <= 1_000_000Z}) :
    {u : unit | let r = with_region l q in Question_spec.answered (Asked_form.Towns q) === Question_spec.answered (Asked_form.Towns r)} =
  let r = with_region l q in with_region_def l q; let o = all_parts q.region in let m = all_parts l in ghost_ (same_told 0Z o m; same_told 1Z o m; same_told 2Z o m); region_size_is q.region; region_size_is l;
  Towns_laws.region_fits_is q.region; Towns_laws.region_fits_is l; Question_spec.answered_def (Asked_form.Towns q); Question_spec.answered_def (Asked_form.Towns r); Question_spec.refusal_def (Asked_form.Towns q); Question_spec.refusal_def (Asked_form.Towns r);
  Question_spec.answer_def (Asked_form.Towns q); Question_spec.answer_def (Asked_form.Towns r); towns_refusal_def q; towns_refusal_def r; in__def 1Z (many q.region) 1_000_000Z; in__def 1Z (many l) 1_000_000Z;
  if region_fits q.region then begin
    Towns_laws.sums_are q; Towns_laws.sums_are r; Towns_laws.total_is 0Z q.region; Towns_laws.total_is 1Z q.region; Towns_laws.total_is 2Z q.region; Towns_laws.total_is 0Z l; Towns_laws.total_is 1Z l; Towns_laws.total_is 2Z l;
    Towns_laws.sums_of_def q; Towns_laws.sums_of_def r; towns_answer_def q; towns_answer_def r end
  else ()

(* {1 The middle of a rectangle}  is half way between its sides. *)

let (rectangle_middle @ total) (w : t) (s : t) (e : t) (n : t)
    (fine : {u : unit | w < e && s < n && -180_000_000_000_000_000Z <= w && e <= 180_000_000_000_000_000Z && -60_000_000_000_000_000Z <= s && n <= 60_000_000_000_000_000Z}) :
    {u : unit | let l = [ [ [ rectangle w s e n ] ] ] in let a = region_total 0Z l in 0Z < a && 2Z * region_total 1Z l = 3Z * a * (w + e) && 2Z * region_total 2Z l = 3Z * a * (s + n)} =
  let r = rectangle w s e n in rectangle_def w s e n; let l = [ [ [ r ] ] ] in let q = { axis = 1Z; region = l; places = [] } in let o = [ [ r ] ] in
  let a = { Area_spec.x = w; y = s } in let b = { Area_spec.x = e; y = s } in let c = { Area_spec.x = e; y = n } in let d = { Area_spec.x = w; y = n } in let r1 = [ d ] in let r2 = c :: r1 in let r3 = b :: r2 in
  let far (v : {v : Area_spec.corner | -180_000_000_000_000_000Z <= v.Area_spec.x && v.Area_spec.x <= 180_000_000_000_000_000Z && -60_000_000_000_000_000Z <= v.Area_spec.y && v.Area_spec.y <= 60_000_000_000_000_000Z}) : {u : unit | is_place v} =
    is_place_def v; in__def (-180_000_000_000_000_000Z) v.Area_spec.x 180_000_000_000_000_000Z; in__def (-60_000_000_000_000_000Z) v.Area_spec.y 60_000_000_000_000_000Z in
  far a; far b; far c; far d; ring_fits_def r; ring_fits_def r3; ring_fits_def r2; ring_fits_def r1; ring_fits_def []; part_fits_def [ r ]; part_fits_def []; land_fits_def o; land_fits_def []; region_fits_def l; region_fits_def [];
  Towns_laws.sums_are q; Towns_laws.sums_of_def q; all_parts_def l; all_parts_def []; joined_def o []; joined_def [] []; Body_spec.zone_land_def o; Body_spec.zone_land_def []; Body_spec.zone_part_def [ r ]; Body_spec.zone_part_def [];
  Body_spec.zone_ring_def r; Body_spec.zone_ring_def r3; Body_spec.zone_ring_def r2; Body_spec.zone_ring_def r1; Body_spec.zone_ring_def [];
  let za = { In_zones.Outline_spec.x = w; y = s } in let zb = { In_zones.Outline_spec.x = e; y = s } in let zc = { In_zones.Outline_spec.x = e; y = n } in let zd = { In_zones.Outline_spec.x = w; y = n } in
  let g = [ zb; zc; zd ] in In_zones.Outline_spec.of_outline_def [ [ za :: g ] ]; In_zones.Outline_spec.of_outline_def []; In_zones.Outline_spec.none_def (); In_zones.Outline_spec.of_part_def [ za :: g ]; In_zones.Outline_spec.holes_def [];
  In_zones.Outline_spec.of_ring_def (za :: g); let s1 = In_zones.Outline_spec.around za za g in In_zones.Outline_spec.turned_def s1; In_zones.Outline_spec.around_def za za g; In_zones.Outline_spec.around_def za zb [ zc; zd ];
  In_zones.Outline_spec.around_def za zc [ zd ]; In_zones.Outline_spec.around_def za zd [];
  let side (p : In_zones.Outline_spec.corner) (q : In_zones.Outline_spec.corner) : {u : unit | let k = In_zones.Outline_spec.side p q in let v = p.In_zones.Outline_spec.x * q.In_zones.Outline_spec.y - q.In_zones.Outline_spec.x * p.In_zones.Outline_spec.y in
      k.In_zones.Outline_spec.a = v && k.In_zones.Outline_spec.mx = (p.In_zones.Outline_spec.x + q.In_zones.Outline_spec.x) * v && k.In_zones.Outline_spec.my = (p.In_zones.Outline_spec.y + q.In_zones.Outline_spec.y) * v} =
    In_zones.Outline_spec.side_def p q; In_zones.Outline_spec.term_def p q in
  side za zb; side zb zc; side zc zd; side zd za; let k1 = In_zones.Outline_spec.side zd za in let k2 = In_zones.Outline_spec.side zc zd in let k3 = In_zones.Outline_spec.side zb zc in let k4 = In_zones.Outline_spec.side za zb in
  In_zones.Outline_spec.plus_def k2 k1; let m2 = In_zones.Outline_spec.plus k2 k1 in In_zones.Outline_spec.plus_def k3 m2; let m3 = In_zones.Outline_spec.plus k3 m2 in In_zones.Outline_spec.plus_def k4 m3;
  let o0 = In_zones.Outline_spec.none () in In_zones.Outline_spec.plus_def s1 o0; let t_ = In_zones.Outline_spec.plus s1 o0 in In_zones.Outline_spec.plus_def t_ o0;
  let wide = e - w in let high = n - s in let _ : {u : unit | 0Z < wide * high} = () in
  let _ : {u : unit | s1.In_zones.Outline_spec.a = 2Z * (wide * high)} = () in
  let _ : {u : unit | s1.In_zones.Outline_spec.mx = 3Z * (w + e) * (wide * high)} = () in
  let _ : {u : unit | s1.In_zones.Outline_spec.my = 3Z * (s + n) * (wide * high)} = () in ignore (fine : unit)

(* Where a place lies when the region is one rectangle: east exactly when twice its longitude is above the sum of those of the two sides, and so on. *)
let (rectangle_side @ total) (q : {q : towns | asked_well q}) (w : t) (s : t) (e : t) (n : t)
    (fine : {u : unit | q.region === [ [ [ rectangle w s e n ] ] ] && w < e && s < n && -180_000_000_000_000_000Z <= w && e <= 180_000_000_000_000_000Z && -60_000_000_000_000_000Z <= s && n <= 60_000_000_000_000_000Z}) (i : {i : t | 1Z <= i}) :
    {u : unit | match place_at i q.places with Some (Some c) -> let a = Some 0Z :: towns_answer q in
      out a (2Z * i) === Some 0Z && compares (q.axis = 1Z) (out a (2Z * i - 1Z)) (2Z * c.Area_spec.x) (w + e) (2Z * c.Area_spec.y) (s + n) | _ -> true} =
  rectangle_middle w s e n (); side_compares q i; ignore (fine : unit); let a = region_total 0Z q.region in
  let order (p : t) (m : t) (x : {x : t | 2Z * x = 3Z * a * m}) : {u : unit | (3Z * a * p < x) === (2Z * p < m) && (x < 3Z * a * p) === (m < 2Z * p) && (3Z * a * p = x) === (2Z * p = m)} =
    let _ : {u : unit | 2Z * (3Z * a * p) - 2Z * x = 3Z * a * (2Z * p - m)} = () in let d = 2Z * p - m in
    if 1Z <= d then (let _ : {u : unit | 0Z < a * d} = () in ()) else if d <= -1Z then (let _ : {u : unit | a * d < 0Z} = () in ()) else () in
  match place_at i q.places with Some (Some c) -> order c.Area_spec.x (w + e) (region_total 1Z q.region); order c.Area_spec.y (s + n) (region_total 2Z q.region) | _ -> ()

(* {1 The reply to the line of a question} *)

let (reply_is @ total) (q : towns) :
    {u : unit | let a = Question_spec.reply (Asked_form.asked (Asked_form.Towns q)) in
      towns_refusal q = Question_spec.refusal (Asked_form.Towns q) && (if towns_refusal q = 0Z then a === Some 0Z :: towns_answer q && asked_well q else a === [ Some (towns_refusal q) ] && not (out a 0Z === Some 0Z))} =
  let s = Asked_form.Towns q in Reading.question_back s; Question_spec.reply_def (Asked_form.asked s); Question_spec.answered_def s; Question_spec.refusal_def s; Question_spec.answer_def s; Cell_spec.refuse_def (towns_refusal q);
  out_def (Question_spec.reply (Asked_form.asked s)) 0Z; towns_refusal_def q; in__def 0Z q.axis 1Z
(* A place that is as far to the east as another one, or farther, does not lie west of the middle when the other does not, and so for each direction. No sum is named here. *)
let (order_told @ total) (q : {q : towns | asked_well q && q.axis = 1Z}) (i : {i : t | 1Z <= i}) (j : {j : t | 1Z <= j}) :
    {u : unit | match place_at i q.places, place_at j q.places with
      | Some (Some c), Some (Some d) -> let a = Some 0Z :: towns_answer q in
        (match out a (2Z * i - 1Z), out a (2Z * j - 1Z) with
         | Some v, Some w ->
           (d.Area_spec.x < c.Area_spec.x || not (one_of v 2Z 3Z 4Z) || one_of w 2Z 3Z 4Z) && (d.Area_spec.x < c.Area_spec.x || not (one_of w 6Z 7Z 8Z) || one_of v 6Z 7Z 8Z)
           && (d.Area_spec.y < c.Area_spec.y || not (one_of v 8Z 1Z 2Z) || one_of w 8Z 1Z 2Z) && (d.Area_spec.y < c.Area_spec.y || not (one_of w 4Z 5Z 6Z) || one_of v 4Z 5Z 6Z)
         | None, None -> true | _ -> false)
      | _ -> true} =
  let g = region_total 0Z q.region in
  match place_at i q.places, place_at j q.places with
  | Some (Some c), Some (Some d) ->
    if g <= 0Z then begin blank_place q i; blank_place q j end
    else begin
      side_compares q i; side_compares q j; answer_at q i; answer_at q j; Towns_laws.sums_are q; let s = Towns_laws.sums_of q in town_side_def 1Z s (Some c); town_side_def 1Z s (Some d); Cell_spec.known_def (side_of 1Z s c); Cell_spec.known_def (side_of 1Z s d);
      let n = 3Z * g in let more (x : t) (y : t) : {u : unit | not (x <= y) || n * x <= n * y} = (if x <= y then (let _ : {u : unit | 0Z <= n * (y - x)} = () in ()) else ()) in
      more c.Area_spec.x d.Area_spec.x; more c.Area_spec.y d.Area_spec.y;
      let a = Some 0Z :: towns_answer q in
      (match out a (2Z * i - 1Z), out a (2Z * j - 1Z) with
       | Some v, Some w -> one_of_def v 2Z 3Z 4Z; one_of_def w 2Z 3Z 4Z; one_of_def v 6Z 7Z 8Z; one_of_def w 6Z 7Z 8Z; one_of_def v 8Z 1Z 2Z; one_of_def w 8Z 1Z 2Z; one_of_def v 4Z 5Z 6Z; one_of_def w 4Z 5Z 6Z
       | _ -> ()) end
  | _ -> ()
