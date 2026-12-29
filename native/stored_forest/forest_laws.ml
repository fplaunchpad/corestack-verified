(* The figures of the definition are right by the second statement for each pixel, and no others are. *)
open Bigint
open Word_spec
open Asked_spec
open Range_spec
open Forest_spec
open Reading_laws
open Plain_range
open Plain_forest
open Range_laws
open Weather_laws
open Feature_laws
open Walk_laws

let (nearest_one @ total) (p : t) (n : {n : t | 0Z < n}) (r : {r : t | Plain.is_nearest p n r}) (s : {s : t | Plain.is_nearest p n s}) : {u : unit | r = s} =
  Plain.is_nearest_def p n r; Plain.is_nearest_def p n s; if r < s then (let _ : {u : unit | 0Z <= (s - r - 1Z) * n} = () in ()) else if s < r then (let _ : {u : unit | 0Z <= (r - s - 1Z) * n} = () in ()) else ()
let (same_is @ total) (v : t option) (w : t option) : {u : unit | is_same v w === (v === w)} = is_same_def v w; match v, w with Some _, Some _ -> () | _ -> ()

(* What a question that is not refused gives for each of its pixels. *)
let[@def] is_ready (q : question) : bool = is_even q && place_in q.place && zones_in (zones_of q.forests) && forests_in q.forests && 1Z <= q.scale.a && 1Z <= q.scale.b
let[@def] rec all_ready (q : question) (l : pixel list) : bool = match l with [] -> true | p :: r -> is_pixel q p && all_ready q r
let rec (pixels_ready @ total) (q : {q : question | is_even q && place_in q.place}) (l : {l : pixel list | scenes_in l && pixels_inside q.place l}) : {u : unit | all_ready q l} =
  scenes_in_def l; pixels_inside_def q.place l; all_ready_def q l; place_in_def q.place;
  match l with [] -> () | p :: r -> is_pixel_def q p; is_stored_def p; is_inside_def q p; in__def q.place.left p.x q.place.right; in__def q.place.below p.y q.place.above; pixels_ready q r
let (is_ready_for_all @ total) (q : {q : question | is_even q && is_sound q}) : {u : unit | is_ready q && all_ready q q.pixels} = is_sound_def q; is_ready_def q; pixels_ready q q.pixels

(* The three values of one pixel. *)
let[@def] told_for (q : question) (p : pixel) : told =
  match q.zones with
  | [] -> without 1Z
  | z :: _ -> (match trees_for z q.forests with None -> without 2Z | Some trees -> pixel_told q (day_of q) (has_day q.time q.images) trees p)
let (denominator @ total) (n : {n : t | 1Z <= n}) (b : {b : t | 1Z <= b}) : {u : unit | 0Z < n * b} = ()
let (told_right @ total) (q : {q : question | is_ready q}) (p : {p : pixel | is_pixel q p}) : {u : unit | says_pixel q p (told_for q p).number (Some (told_for q p).why) (first_zone q)} =
  let a = told_for q p in told_for_def q p; is_ready_def q; is_pixel_def q p; first_zone_def q; reason_def q p; says_pixel_def q p a.number (Some a.why) (first_zone q); same_is (first_zone q) (first_zone q); same_is (Some a.why) (Some (reason q p));
  without_def 1Z; without_def 2Z; without_def 3Z; without_def 4Z; without_def 5Z; same_zones q.forests;
  match q.zones with
  | [] -> ()
  | z :: _ ->
    zone_is q p z q.forests;
    (match trees_for z q.forests with
      | None -> ()
      | Some trees ->
        pixel_told_def q (day_of q) (has_day q.time q.images) trees p; bands_are p; images_are q.time q.images; features_are q p 0Z 0Z; features_of_def q p;
        (match bands_of p with
          | None -> ()
          | Some v ->
            (match quantities_at q.leave (weights_of q.place p.x p.y) (day_of q) with
              | None -> ()
              | Some l -> trees_sum_is q p (nine v l) trees 0Z; denominator (many trees) q.scale.b; Place_laws.nearest_is (trees_sum q p trees * q.scale.a) (many trees * q.scale.b))))
let (says_one @ total) (q : {q : question | is_ready q}) (p : pixel) (n : t option) (why : t option) (zone : t option) (m : t option) (reason_ : t option) (zone_ : {z : t option | says_pixel q p n why zone && says_pixel q p m reason_ z}) :
    {u : unit | n === m && why === reason_ && zone === zone_} =
  says_pixel_def q p n why zone; says_pixel_def q p m reason_ zone_; same_is zone (first_zone q); same_is zone_ (first_zone q); same_is why (Some (reason q p)); same_is reason_ (Some (reason q p)); is_ready_def q; same_zones q.forests;
  match n, m, zone with
  | Some n, Some m, Some z ->
    first_zone_def q; reason_def q p; zone_is q p z q.forests; (match trees_for z q.forests with Some v -> denominator (many v) q.scale.b | None -> ()); nearest_one (zone_sum q p z q.forests * q.scale.a) (trees_with z q.forests * q.scale.b) n m
  | _ -> ()

(* {1 All pixels} *)

let[@def] rec values_for (q : question) (l : pixel list) : t option list = match l with [] -> [] | p :: r -> let a = told_for q p in a.number :: Some a.why :: first_zone q :: values_for q r
let rec (without_is @ total) (q : question) (why : t) (l : pixel list) (front : {f : t option list | match q.zones with [] -> why = 1Z | z :: _ -> why = 2Z && trees_for z q.forests === None}) :
    {u : unit | each_without why (first_zone q) l front === onto front (values_for q l)} =
  each_without_def why (first_zone q) l front; values_for_def q l;
  match l with
  | [] -> ()
  | p :: r ->
    let z = first_zone q in told_for_def q p; without_def why; let f = None :: front in let g = Some why :: f in let h = z :: g in without_is q why r h; let v = values_for q r in onto_def h v; onto_def g (z :: v); onto_def f (Some why :: z :: v)
let rec (over_is @ total) (q : question) (z : {z : t | first_zone q === Some z}) (trees : {v : tree list | trees_for z q.forests === Some v}) (l : pixel list) (front : t option list) :
    {u : unit | over_pixels q (day_of q) (has_day q.time q.images) trees z l front === onto front (values_for q l)} =
  over_pixels_def q (day_of q) (has_day q.time q.images) trees z l front; values_for_def q l; first_zone_def q;
  match l with
  | [] -> ()
  | p :: r ->
    told_for_def q p; let a = told_for q p in let f = a.number :: front in let g = Some a.why :: f in let h = Some z :: g in over_is q z trees r h; let v = values_for q r in onto_def h v; onto_def g (Some z :: v); onto_def f (Some a.why :: Some z :: v)
let (figures_are @ total) (q : question) : {u : unit | figures q === values_for q q.pixels} =
  figures_def q; first_zone_def q; day_of_def q; onto_def [] (values_for q q.pixels);
  match q.zones with [] -> without_is q 1Z q.pixels [] | z :: _ -> (match trees_for z q.forests with None -> without_is q 2Z q.pixels [] | Some v -> over_is q z v q.pixels [])
let rec (values_right @ total) (q : {q : question | is_ready q}) (l : {l : pixel list | all_ready q l}) : {u : unit | says_pixels q l (values_for q l)} =
  values_for_def q l; says_pixels_def q l (values_for q l); all_ready_def q l; match l with [] -> () | p :: r -> told_right q p; values_right q r
let rec (values_one @ total) (q : {q : question | is_ready q}) (l : pixel list) (a : {a : t option list | says_pixels q l a}) (b : {b : t option list | says_pixels q l b}) : {u : unit | a === b} =
  says_pixels_def q l a; says_pixels_def q l b;
  match l, a, b with
  | p :: r, n :: why :: zone :: c, m :: reason_ :: zone_ :: d -> says_one q p n why zone m reason_ zone_; values_one q r c d
  | _ -> ()

let (figures_right @ total) (q : {q : question | is_even q && is_sound q}) : {u : unit | says_question q (Some 0Z :: figures q)} = is_ready_for_all q; figures_are q; values_right q q.pixels; says_question_def q (Some 0Z :: figures q)
let (figures_one @ total) (q : {q : question | is_even q && is_sound q}) (a : {a : t option list | says_question q a && Plain.gives a 0Z 0Z}) (b : {b : t option list | says_question q b && Plain.gives b 0Z 0Z}) : {u : unit | a === b} =
  is_ready_for_all q; says_question_def q a; says_question_def q b; Plain.gives_def a 0Z 0Z; Plain.gives_def b 0Z 0Z; Plain.out_def a 0Z; Plain.out_def b 0Z; match a, b with _ :: c, _ :: d -> values_one q q.pixels c d | _ -> ()
