(* What a reader of the figures would expect, for the definition: about any pixels, any groups and any circles, within the conditions that are said. *)
open Group_spec
open List_laws
open Figure_laws

let[@def] rec join (a : pixel list) (b : pixel list) : pixel list = match a with [] -> b | p :: later -> p :: join later b
let[@def] within (u : Bigint.t) (v : Bigint.t) (w : Bigint.t) : bool = Bigint.( <= ) u v && Bigint.( <= ) v w

(* {1 A mean lies between the least and the largest value used} *)

(* Each value of a known member is from [u] to [w]. *)
let[@def] rec used_within (g : group) (u : Bigint.t) (w : Bigint.t) (l : pixel list) : bool =
  match l with [] -> true | p :: later -> (not (is_member g p) || (match p.value with None -> true | Some v -> within u v w)) && used_within g u w later
let rec (sum_within @ total) (g : group) (u : Bigint.t) (w : Bigint.t) (l : {l : pixel list | fair l && used_within g u w l}) : {x : unit | let t = tally_of g l in Bigint.( <= ) (Bigint.mul u t.ks) t.q && Bigint.( <= ) t.q (Bigint.mul w t.ks)} =
  fair_def l; used_within_def g u w l;
  match l with
  | [] -> Tally_laws.tally_none g; Tally_laws.nothing_def ()
  | p :: later ->
    sum_within g u w later; Tally_laws.tally_more g p later; let t = tally_of g later in Tally_laws.added_def p t;
    match p.value with
    | None -> ()
    | Some v -> within_def u v w; if is_member g p then begin
        let _ : {x : unit | Bigint.( <= ) (Bigint.mul p.weight u) (Bigint.mul p.weight v) && Bigint.( <= ) (Bigint.mul p.weight v) (Bigint.mul p.weight w)} = () in
        let _ : {x : unit | Bigint.mul u (Bigint.add p.weight t.ks) = Bigint.add (Bigint.mul p.weight u) (Bigint.mul u t.ks) && Bigint.mul w (Bigint.add p.weight t.ks) = Bigint.add (Bigint.mul p.weight w) (Bigint.mul w t.ks)} = () in () end else ()
(* Of two quotients the larger one is not smaller when it is rounded. *)
let (nearest_grows @ total) (x : Bigint.t) (d : {d : Bigint.t | Bigint.( < ) 0Z d}) (y : Bigint.t) (e : {e : Bigint.t | Bigint.( < ) 0Z e && Bigint.( <= ) (Bigint.mul x e) (Bigint.mul y d)}) : {u : unit | Bigint.( <= ) (Pixel_spec.nearest x d) (Pixel_spec.nearest y e)} =
  let v = Pixel_spec.nearest x d in let w = Pixel_spec.nearest y e in nearest_told x d; nearest_told y e; Plain.is_nearest_def x d v; Plain.is_nearest_def y e w;
  if Bigint.( <= ) v w then ()
  else begin
    let de = Bigint.mul d e in
    let _ : {u : unit | Bigint.( < ) 0Z de && Bigint.( <= ) (Bigint.mul de (Bigint.add w 1Z)) (Bigint.mul de v)} = () in
    let _ : {u : unit | Bigint.( <= ) (Bigint.mul e (Bigint.mul 2Z (Bigint.mul d v))) (Bigint.mul e (Bigint.add (Bigint.mul 2Z x) d))} = () in
    let _ : {u : unit | Bigint.( < ) (Bigint.mul d (Bigint.add (Bigint.mul 2Z y) e)) (Bigint.mul d (Bigint.add (Bigint.mul 2Z (Bigint.mul e w)) (Bigint.mul 2Z e)))} = () in
    let _ : {u : unit | Bigint.mul e (Bigint.mul 2Z (Bigint.mul d v)) = Bigint.mul 2Z (Bigint.mul de v) && Bigint.mul e (Bigint.add (Bigint.mul 2Z x) d) = Bigint.add (Bigint.mul 2Z (Bigint.mul x e)) de} = () in
    let _ : {u : unit | Bigint.mul d (Bigint.add (Bigint.mul 2Z y) e) = Bigint.add (Bigint.mul 2Z (Bigint.mul y d)) de && Bigint.mul d (Bigint.add (Bigint.mul 2Z (Bigint.mul e w)) (Bigint.mul 2Z e)) = Bigint.mul 2Z (Bigint.mul de (Bigint.add w 1Z))} = () in () end
let (mean_within @ total) (g : group) (u : Bigint.t) (w : Bigint.t) (l : {l : pixel list | fair l && used_within g u w l}) (least : Bigint.t) (a : {a : Bigint.t | Bigint.( <= ) 1Z a}) (b : {b : Bigint.t | Bigint.( <= ) 1Z b}) :
    {x : unit | match average least a b (size l) (tally_of g l) with Pixel_spec.Number v -> Bigint.( <= ) (Pixel_spec.nearest (Bigint.mul u a) b) v && Bigint.( <= ) v (Pixel_spec.nearest (Bigint.mul w a) b) | _ -> true} =
  let t = tally_of g l in average_def least a b (size l) t; reason_def least (size l) t; tally_range g l; sum_within g u w l;
  if reason least (size l) t = 0 then begin
    let d = Bigint.mul t.ks b in let q = Bigint.mul t.q a in let ab = Bigint.mul a b in
    let _ : {x : unit | Bigint.( < ) 0Z d && Bigint.( < ) 0Z ab} = () in
    let _ : {x : unit | Bigint.( <= ) (Bigint.mul ab (Bigint.mul u t.ks)) (Bigint.mul ab t.q) && Bigint.( <= ) (Bigint.mul ab t.q) (Bigint.mul ab (Bigint.mul w t.ks))} = () in
    let _ : {x : unit | Bigint.mul (Bigint.mul u a) d = Bigint.mul ab (Bigint.mul u t.ks) && Bigint.mul q b = Bigint.mul ab t.q && Bigint.mul (Bigint.mul w a) d = Bigint.mul ab (Bigint.mul w t.ks)} = () in
    nearest_grows (Bigint.mul u a) b q d; nearest_grows q d (Bigint.mul w a) b end else ()

(* {1 Pixels outside the group, and the order of the pixels} *)

let rec (outsider @ total) (g : group) (x : pixel list) (p : {p : pixel | not (is_member g p)}) (y : pixel list) : {u : unit | tally_of g (join x (p :: y)) === tally_of g (join x y)} =
  join_def x (p :: y); join_def x y; match x with [] -> Tally_laws.tally_more g p y | r :: later -> outsider g later p y; Tally_laws.tally_more g r (join later (p :: y)); Tally_laws.tally_more g r (join later y)
let rec (size_above @ total) (l : pixel list) : {u : unit | Bigint.( <= ) 0Z (size l)} = size_def l; match l with [] -> () | _ :: later -> size_above later
let rec (one_longer @ total) (x : pixel list) (p : pixel) (y : pixel list) : {u : unit | Bigint.equal (size (join x (p :: y))) (Bigint.add 1Z (size (join x y))) && Bigint.( <= ) 0Z (size (join x y))} =
  join_def x (p :: y); join_def x y; size_def (join x (p :: y)); size_def (join x y); match x with [] -> size_above y | _ :: later -> one_longer later p y
(* The five figures of a group and an image stay as they are, when there is another pixel. *)
let (outsider_figures @ total) (g : group) (x : pixel list) (p : {p : pixel | not (is_member g p)}) (y : {y : pixel list | not (Bigint.equal (size (join x y)) 0Z)}) (least : Bigint.t) (a : Bigint.t) (b : Bigint.t) :
    {u : unit | let l = join x (p :: y) in let m = join x y in image_fields least a b (size l) (tally_of g l) [] === image_fields least a b (size m) (tally_of g m) []} =
  let l = join x (p :: y) in let m = join x y in outsider g x p y; one_longer x p y; let t = tally_of g m in image_fields_def least a b (size l) t []; image_fields_def least a b (size m) t []; average_def least a b (size l) t; average_def least a b (size m) t; reason_def least (size l) t; reason_def least (size m) t

(* Two lists have the same pixels, each as often, when each pixel of the first can be taken out of the second and nothing is left. *)
let[@def] same_number (a : Bigint.t option) (b : Bigint.t option) : bool = match a, b with None, None -> true | Some v, Some w -> Bigint.equal v w | _ -> false
let[@def] same_kind (a : int option) (b : int option) : bool = match a, b with None, None -> true | Some v, Some w -> v = w | _ -> false
let[@def] same_pixel (p : pixel) (r : pixel) : bool = Bigint.equal p.weight r.weight && same_kind p.kind r.kind && same_number p.value r.value
let[@def] rec taken_out (p : pixel) (l : pixel list) : pixel list option =
  match l with [] -> None | r :: later -> if same_pixel p r then Some later else (match taken_out p later with None -> None | Some rest -> Some (r :: rest))
let[@def] rec same_pixels (a : pixel list) (b : pixel list) : bool =
  match a with [] -> (match b with [] -> true | _ -> false) | p :: later -> (match taken_out p b with None -> false | Some rest -> same_pixels later rest)
let (added_twice @ total) (p : pixel) (r : pixel) (t : tally) : {u : unit | Tally_laws.added p (Tally_laws.added r t) === Tally_laws.added r (Tally_laws.added p t)} =
  Tally_laws.added_def p t; Tally_laws.added_def r t; Tally_laws.added_def p (Tally_laws.added r t); Tally_laws.added_def r (Tally_laws.added p t)
let rec (taken_told @ total) (g : group) (p : pixel) (l : pixel list) : {u : unit | match taken_out p l with None -> true | Some rest -> tally_of g l === tally_of g (p :: rest) && Bigint.equal (size l) (size (p :: rest)) && Bigint.equal (weights l) (weights (p :: rest)) && Bigint.equal (weights (without_class l)) (weights (without_class (p :: rest)))} =
  taken_out_def p l;
  match l with
  | [] -> ()
  | r :: later ->
    same_pixel_def p r; same_kind_def p.kind r.kind; same_number_def p.value r.value;
    if same_pixel p r then begin let _ : {u : unit | p === r} = () in () end
    else begin
      taken_told g p later;
      match taken_out p later with
      | None -> ()
      | Some rest ->
        Tally_laws.tally_more g r later; Tally_laws.tally_more g p (r :: rest); Tally_laws.tally_more g r rest; Tally_laws.tally_more g p rest; added_twice p r (tally_of g rest);
        size_def l; size_def (p :: rest); size_def (p :: r :: rest); size_def (r :: rest); weights_def l; weights_def (p :: rest); weights_def (p :: r :: rest); weights_def (r :: rest);
        without_class_def l; without_class_def (p :: rest); without_class_def (p :: r :: rest); without_class_def (r :: rest); let e = without_class rest in weights_def (p :: e); weights_def (r :: e); weights_def (r :: without_class later); weights_def (p :: r :: e) end
let rec (any_order @ total) (g : group) (a : pixel list) (b : {b : pixel list | same_pixels a b}) :
    {u : unit | tally_of g a === tally_of g b && Bigint.equal (size a) (size b) && Bigint.equal (weights a) (weights b) && Bigint.equal (weights (without_class a)) (weights (without_class b))} =
  same_pixels_def a b;
  match a with
  | [] -> ()
  | p :: later ->
    (match taken_out p b with
     | None -> ()
     | Some rest -> taken_told g p b; any_order g later rest; Tally_laws.tally_more g p later; Tally_laws.tally_more g p rest; size_def a; size_def (p :: rest); weights_def a; weights_def (p :: rest); without_class_def a; without_class_def (p :: rest); weights_def (p :: without_class later); weights_def (p :: without_class rest))

(* {1 Shares} *)

(* A part is from 0 to 1,000,000 millionths of the whole. *)
let (share_within @ total) (part : {p : Bigint.t | Bigint.( <= ) 0Z p}) (all : {a : Bigint.t | Bigint.( < ) 0Z a && Bigint.( <= ) part a}) : {u : unit | Bigint.( <= ) 0Z (millionths part all) && Bigint.( <= ) (millionths part all) 1_000_000Z} =
  millionths_def part all; let x = Bigint.mul 1_000_000Z part in nearest_told x all; let v = Pixel_spec.nearest x all in Plain.is_nearest_def x all v;
  if Bigint.( < ) v 0Z then begin let _ : {u : unit | Bigint.( <= ) (Bigint.mul all (Bigint.add v 1Z)) 0Z} = () in () end
  else if Bigint.( < ) 1_000_000Z v then begin let _ : {u : unit | Bigint.( <= ) (Bigint.mul all 1_000_001Z) (Bigint.mul all v)} = () in () end else ()
let (parts_of_the_whole @ total) (g : group) (l : {l : pixel list | fair l}) :
    {u : unit | let t = tally_of g l in Bigint.( <= ) 0Z t.k && Bigint.( <= ) t.k t.m && Bigint.( <= ) t.m (size l) && Bigint.( <= ) 0Z t.ks && Bigint.( <= ) t.ks t.s && Bigint.( <= ) t.s (weights l)
      && (Bigint.equal t.m 0Z || (Bigint.( <= ) (millionths t.ks t.s) 1_000_000Z && Bigint.( <= ) 0Z (millionths t.ks t.s))) && (Bigint.equal (size l) 0Z || (Bigint.( <= ) (millionths t.s (weights l)) 1_000_000Z && Bigint.( <= ) 0Z (millionths t.s (weights l))))} =
  tally_range g l; sums_above l; let t = tally_of g l in (if Bigint.equal t.m 0Z then () else share_within t.ks t.s); if Bigint.equal (size l) 0Z then () else share_within t.s (weights l)

(* {1 Weights in another unit} *)

let[@def] rec heavier (c : Bigint.t) (l : pixel list) : pixel list = match l with [] -> [] | p :: later -> { p with weight = Bigint.mul c p.weight } :: heavier c later
let rec (heavier_sums @ total) (c : Bigint.t) (g : group) (l : pixel list) :
    {u : unit | let t = tally_of g l in let r = tally_of g (heavier c l) in Bigint.equal r.m t.m && Bigint.equal r.k t.k && Bigint.equal r.s (Bigint.mul c t.s) && Bigint.equal r.ks (Bigint.mul c t.ks) && Bigint.equal r.q (Bigint.mul c t.q) && Bigint.equal (size (heavier c l)) (size l) && Bigint.equal (weights (heavier c l)) (Bigint.mul c (weights l))} =
  heavier_def c l; size_def l; size_def (heavier c l); weights_def l; weights_def (heavier c l);
  match l with
  | [] -> Tally_laws.tally_none g; Tally_laws.nothing_def ()
  | p :: later ->
    let r = { p with weight = Bigint.mul c p.weight } in let old = heavier c later in heavier_sums c g later; Tally_laws.tally_more g p later; Tally_laws.tally_more g r old; is_member_def g p; is_member_def g r; Tally_laws.added_def p (tally_of g later); Tally_laws.added_def r (tally_of g old);
    match p.value with None -> () | Some v -> let _ : {u : unit | Bigint.mul (Bigint.mul c p.weight) v = Bigint.mul c (Bigint.mul p.weight v)} = () in ()
let (nearest_scaled @ total) (c : {c : Bigint.t | Bigint.( <= ) 1Z c}) (x : Bigint.t) (d : {d : Bigint.t | Bigint.( < ) 0Z d}) : {u : unit | Bigint.equal (Pixel_spec.nearest (Bigint.mul c x) (Bigint.mul c d)) (Pixel_spec.nearest x d)} =
  let e = Bigint.mul c d in let y = Bigint.mul c x in let _ : {u : unit | Bigint.( < ) 0Z e && Bigint.mul x e = Bigint.mul y d} = () in nearest_grows x d y e; nearest_grows y e x d
(* The mean, its reason and both shares are the same. *)
let (heavier_figures @ total) (c : {c : Bigint.t | Bigint.( <= ) 1Z c}) (g : group) (l : {l : pixel list | fair l}) (least : Bigint.t) (a : Bigint.t) (b : {b : Bigint.t | Bigint.( <= ) 1Z b}) :
    {u : unit | let t = tally_of g l in let r = tally_of g (heavier c l) in let n = size l in average least a b n r === average least a b n t && reason least n r = reason least n t && Bigint.equal (size (heavier c l)) n
      && (Bigint.equal t.m 0Z || Bigint.equal (millionths r.ks r.s) (millionths t.ks t.s)) && (Bigint.equal n 0Z || Bigint.equal (millionths r.s (weights (heavier c l))) (millionths t.s (weights l)))} =
  let t = tally_of g l in let r = tally_of g (heavier c l) in let n = size l in heavier_sums c g l; tally_range g l; sums_above l; average_def least a b n r; average_def least a b n t; reason_def least n r; reason_def least n t;
  let x = Bigint.mul t.ks 1_000_000Z in let y = Bigint.mul least t.s in
  let _ : {u : unit | Bigint.mul r.ks 1_000_000Z = Bigint.mul c x && Bigint.mul least r.s = Bigint.mul c y && Bigint.( < ) (Bigint.mul c x) (Bigint.mul c y) = Bigint.( < ) x y} = () in
  millionths_def r.ks r.s; millionths_def t.ks t.s; millionths_def r.s (weights (heavier c l)); millionths_def t.s (weights l);
  (if Bigint.equal t.m 0Z then () else begin let _ : {u : unit | Bigint.mul 1_000_000Z r.ks = Bigint.mul c (Bigint.mul 1_000_000Z t.ks)} = () in nearest_scaled c (Bigint.mul 1_000_000Z t.ks) t.s end);
  (if Bigint.equal n 0Z then () else begin let _ : {u : unit | Bigint.mul 1_000_000Z r.s = Bigint.mul c (Bigint.mul 1_000_000Z t.s)} = () in nearest_scaled c (Bigint.mul 1_000_000Z t.s) (weights l) end);
  if Bigint.equal t.k 0Z then () else begin
    let _ : {u : unit | Bigint.( < ) 0Z (Bigint.mul t.ks b) && Bigint.mul r.q a = Bigint.mul c (Bigint.mul t.q a) && Bigint.mul r.ks b = Bigint.mul c (Bigint.mul t.ks b)} = () in nearest_scaled c (Bigint.mul t.q a) (Bigint.mul t.ks b) end

(* {1 Several groups} *)

let[@def] rec both (a : int list) (b : int list) : int list = match a with [] -> b | c :: later -> c :: both later b
(* No class is in both lists. A class may be there twice in one of them. *)
let[@def] rec no_common (a : int list) (b : int list) : bool = match a with [] -> true | c :: later -> not (among c b) && no_common later b
let rec (in_both @ total) (c : int) (a : int list) (b : int list) : {u : unit | among c (both a b) = (among c a || among c b) && (not (no_common a b) || not (among c a && among c b))} =
  both_def a b; among_def c (both a b); among_def c a; no_common_def a b; match a with [] -> () | _ :: later -> in_both c later b
let rec (added_up @ total) (a : int list) (b : {b : int list | no_common a b}) (l : pixel list) : {u : unit | tally_of (Listed (both a b)) l === Tally_laws.plus (tally_of (Listed a) l) (tally_of (Listed b) l)} =
  match l with
  | [] -> Tally_laws.tally_none (Listed (both a b)); Tally_laws.tally_none (Listed a); Tally_laws.tally_none (Listed b); Tally_laws.plus_nothing (Tally_laws.nothing ())
  | p :: later ->
    added_up a b later; Tally_laws.tally_more (Listed (both a b)) p later; Tally_laws.tally_more (Listed a) p later; Tally_laws.tally_more (Listed b) p later; is_member_def (Listed (both a b)) p; is_member_def (Listed a) p; is_member_def (Listed b) p;
    Tally_laws.added_left p (tally_of (Listed a) later) (tally_of (Listed b) later); (match p.kind with None -> () | Some c -> in_both c a b)
(* A class that is in a list twice means the same as once. *)
let rec (twice_is_once @ total) (a : int list) (l : pixel list) : {u : unit | tally_of (Listed (Tally_laws.once a)) l === tally_of (Listed a) l} =
  match l with
  | [] -> Tally_laws.tally_none (Listed (Tally_laws.once a)); Tally_laws.tally_none (Listed a)
  | p :: later -> twice_is_once a later; Tally_laws.tally_more (Listed (Tally_laws.once a)) p later; Tally_laws.tally_more (Listed a) p later; is_member_def (Listed (Tally_laws.once a)) p; is_member_def (Listed a) p; (match p.kind with None -> () | Some c -> Tally_laws.once_told c 255 a)
(* The classes of all lists, the lists in which no class is in two of them, and the sum of their weights. *)
let[@def] rec all_classes (lists : int list list) : int list = match lists with [] -> [] | a :: later -> both a (all_classes later)
let[@def] rec all_separate (lists : int list list) : bool = match lists with [] -> true | a :: later -> no_common a (all_classes later) && all_separate later
let[@def] rec sum_of_groups (lists : int list list) (l : pixel list) : Bigint.t = match lists with [] -> 0Z | a :: later -> Bigint.add (tally_of (Listed a) l).s (sum_of_groups later l)
let rec (no_classes @ total) (l : pixel list) : {u : unit | tally_of (Listed []) l === Tally_laws.nothing ()} =
  match l with [] -> Tally_laws.tally_none (Listed []) | p :: later -> no_classes later; Tally_laws.tally_more (Listed []) p later; is_member_def (Listed []) p; (match p.kind with None -> () | Some c -> among_def c [])
let rec (groups_are @ total) (lists : {lists : int list list | all_separate lists}) (l : pixel list) : {u : unit | Bigint.equal (sum_of_groups lists l) (tally_of (Listed (all_classes lists)) l).s} =
  all_separate_def lists; all_classes_def lists; sum_of_groups_def lists l;
  match lists with [] -> no_classes l; Tally_laws.nothing_def () | a :: later -> let b = all_classes later in groups_are later l; added_up a b l; Tally_laws.plus_def (tally_of (Listed a) l) (tally_of (Listed b) l)
(* Each class that a pixel has is in the list [a]. *)
let[@def] rec all_named (a : int list) (l : pixel list) : bool = match l with [] -> true | p :: later -> (match p.kind with None -> true | Some c -> among c a) && all_named a later
let rec (named_and_open @ total) (a : int list) (l : {l : pixel list | all_named a l}) : {u : unit | Bigint.equal (Bigint.add (tally_of (Listed a) l).s (weights (without_class l))) (weights l)} =
  all_named_def a l; weights_def l; without_class_def l;
  match l with
  | [] -> Tally_laws.tally_none (Listed a); Tally_laws.nothing_def ()
  | p :: later -> named_and_open a later; Tally_laws.tally_more (Listed a) p later; is_member_def (Listed a) p; Tally_laws.added_def p (tally_of (Listed a) later); weights_def (p :: without_class later)
(* When each class is in one group, the groups and the pixels without a class are the area. *)
let (groups_fill_the_area @ total) (lists : {lists : int list list | all_separate lists}) (l : {l : pixel list | all_named (all_classes lists) l}) : {u : unit | Bigint.equal (Bigint.add (sum_of_groups lists l) (weights (without_class l))) (weights l)} =
  groups_are lists l; named_and_open (all_classes lists) l

(* {1 Rings} *)

(* A pixel is in some ring exactly when it is beyond the inner circle and not beyond the outer one, or is the point itself where [inner] is 0. *)
let (the_disc @ total) (c : {c : Ring_spec.point | Circle_laws.is_point c && 1 <= c.Ring_spec.rings}) (d : {d : Bigint.t | Bigint.( <= ) 0Z d}) :
    {u : unit | let k = Ring_spec.ring_from c d 1 in 0 <= k && k <= c.Ring_spec.rings && (k = 0 || Ring_spec.in_ring c d k)
      && (k <> 0) = ((Bigint.( < ) (Ring_spec.circle c 0) d && Bigint.( <= ) d (Ring_spec.circle c c.Ring_spec.rings)) || (Bigint.equal c.Ring_spec.inner 0Z && Bigint.equal d 0Z))} =
  let all = c.Ring_spec.rings in Circle_laws.is_point_def c; Circle_laws.circle_grows c 0 all; Circle_laws.inner_told c;
  let rec (found @ total) (from : {j : int | 1 <= j && j <= 256}) : {u : unit | let k = Ring_spec.ring_from c d from in k = 0 || (Ring_spec.in_ring c d k && 1 <= k && k <= all)} =
    Ring_spec.ring_from_def c d from; if from <= all && not (Ring_spec.in_ring c d from) then found (from + 1) else () [@@decreases let from : int = from in 257 - from] in
  found 1;
  if Bigint.( < ) (Ring_spec.circle c all) d then Circle_laws.no_ring c d 1
  else if Bigint.( <= ) d (Ring_spec.circle c 0) then begin if Bigint.equal c.Ring_spec.inner 0Z && Bigint.equal d 0Z then begin Ring_spec.in_ring_def c d 1; Circle_laws.ring_is c d 1 1 end else Circle_laws.no_ring c d 1 end
  else begin let _k = Ring_code.halved c d 0 all in () end
(* When nothing is missing the code is a number. *)
let (must_be_sure @ total) (c : {c : Ring_spec.point | not (c.Ring_spec.h === None)}) (p : {p : Ring_spec.spot | not (p.Ring_spec.class_ === None) && not (p.Ring_spec.height === None)}) : {u : unit | not (Ring_spec.code c p === Pixel_spec.Nothing)} = Ring_spec.code_def c p
