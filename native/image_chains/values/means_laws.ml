(* The figures of the windows are right by the second statement, and no others are. *)
open Bigint
open Word_spec
open Frac_spec
open Plain
open Chain_spec
open Image_spec
open Means_spec
open Plain_image
open Plain_means

(* {1 The lists of a window} *)

let[@def] good (c : chain) : bool = not (odd_sensor c.sensors) && 0Z < c.scale.Asked_spec.a && 0Z < c.scale.Asked_spec.b
let (one_more @ total) (v : frac option) (l : {l : frac list | Order_laws.all_up l && Image_laws.known_up v}) :
    {u : unit | Order_laws.all_up (with_known v l) && with_known v l === (match v with None -> l | Some v -> v :: l)} =
  with_known_def v l; Order_laws.all_up_def (with_known v l); Image_laws.known_up_def v
let rec (lists_are @ total) (c : {c : chain | good c}) (from : t) (behind : t) (l : shot list) :
    {u : unit | let s = within c.zone { Window_spec.from; behind } (all_seen c l) in all_p s === values_of c First from behind l && all_q s === values_of c Second from behind l && all_index s === values_of c Of_index from behind l
      && many_seen s = images_in c from behind l && 0Z <= many_seen s && Order_laws.all_up (all_p s) && Order_laws.all_up (all_q s) && Order_laws.all_up (all_index s)
      && (many_seen s <> 0Z || (all_p s === [] && all_q s === [] && all_index s === []))} =
  let w = { Window_spec.from; behind } in let g = all_seen c l in let s = within c.zone w g in good_def c; all_seen_def c l; within_def c.zone w g; many_seen_def s; images_in_def c from behind l;
  all_p_def s; all_q_def s; all_index_def s; values_of_def c First from behind l; values_of_def c Second from behind l; values_of_def c Of_index from behind l; Order_laws.all_up_def [];
  match l with
  | [] -> ()
  | v :: r ->
    lists_are c from behind r; Image_laws.seen_is c v; let g = seen_in c v in value_of_def c First v; value_of_def c Second v; value_of_def c Of_index v; Common_laws.in_is c.zone w v.time; flag_def (Common_plain.falls_in from behind c.zone v.time);
    let o = within c.zone w (all_seen c r) in if Common_plain.falls_in from behind c.zone v.time then begin one_more g.p_is (all_p o); one_more g.q_is (all_q o); one_more g.index_is (all_index o) end else ()

(* {1 Means} *)

let rec (all_low_up @ total) (l : {l : frac list | Order_laws.all_up l}) : {u : unit | 0Z < all_low l} =
  all_low_def l; Order_laws.all_up_def l; match l with [] -> () | v :: r -> Order_laws.is_up_def v; all_low_up r; Image_laws.product v.low (all_low r)
let (step @ total) (a : t) (b : t) (c : t) (d : t) (x : t) (y : t) : {u : unit | (a * d + c * b) * y + x * (b * d) = a * (d * y) + (c * y + d * x) * b && b * d * y = b * (d * y)} = ()
let rec (added_is @ total) (y : frac) (l : frac list) : {u : unit | let z = added y l in z.top = y.top * all_low l + all_top l * y.low && z.low = y.low * all_low l} =
  added_def y l; all_low_def l; all_top_def l; match l with [] -> () | v :: r -> sum_of_def y v; added_is (sum_of y v) r; step y.top y.low v.top v.low (all_top r) (all_low r)
let (mean_is @ total) (l : {l : frac list | Order_laws.all_up l && not (l === [])}) : {u : unit | mean l === average l && Order_laws.is_up (mean l)} =
  mean_def l; average_def l; whole_def 0Z; added_is (whole 0Z) l; Middle_laws.counts_are (whole 0Z) l; Order_laws.many_up l; all_low_up l; Image_laws.product (all_low l) (many l); Order_laws.is_up_def (mean l)
let (centre_up @ total) (l : {l : frac list | Order_laws.all_up l && not (l === [])}) : {u : unit | middle l === Plain_middle.centre l && Order_laws.is_up (middle l)} =
  Middle_laws.centre_is l; middle_def l; let k = many l in let s = in_order l in middle_in_def s k; Order_laws.many_up l; let h = k / 2Z in
  if k mod 2Z = 1Z then Order_laws.place_is_rank l (h + 1Z)
  else begin Order_laws.place_is_rank l h; Order_laws.place_is_rank l (h + 1Z); let x = number s h in let y = number s (h + 1Z) in mean_of_def x y; Order_laws.is_up_def x; Order_laws.is_up_def y; Image_laws.product x.low y.low; Order_laws.is_up_def (mean_of x y) end

(* {1 One window} *)

let (rounded_is @ total) (c : {c : chain | good c}) (v : {v : frac | Order_laws.is_up v}) : {u : unit | rounded_right c v (Some (rounded v { a = c.scale.Asked_spec.a; b = c.scale.Asked_spec.b }))} =
  good_def c; Order_laws.is_up_def v; let s = { a = c.scale.Asked_spec.a; b = c.scale.Asked_spec.b } in let r = rounded v s in rounded_right_def c v (Some r); rounded_def v s; let p = v.top * s.a in let q = v.low * s.b in Image_laws.product v.low s.b;
  Cell_spec.nearest_def p q; is_nearest_def p q r
let (rounded_one @ total) (c : {c : chain | good c}) (v : {v : frac | Order_laws.is_up v}) (f : {f : t option | rounded_right c v f}) : {u : unit | f === Some (rounded v { a = c.scale.Asked_spec.a; b = c.scale.Asked_spec.b })} =
  rounded_is c v; good_def c; Order_laws.is_up_def v; let s = { a = c.scale.Asked_spec.a; b = c.scale.Asked_spec.b } in rounded_right_def c v f; let r = rounded v s in rounded_right_def c v (Some r); let p = v.top * s.a in let q = v.low * s.b in
  Image_laws.product v.low s.b; is_nearest_def p q r; match f with None -> () | Some g -> is_nearest_def p q g; if g < r then Image_laws.product_step g r q else if r < g then Image_laws.product_step r g q else ()
let (is_known @ total) (v : t option) (w : t) : {u : unit | is v w === (v === Some w)} = is_def v w
let (gone_is @ total) (v : t option) : {u : unit | is_gone v === (v === None)} = is_gone_def v

(* The rounding that the definition calls is that of native/image_fits. *)
let (given_is @ total) (v : frac) (s : Asked_spec.scale) (counts : t option list) : {u : unit | given v s counts === Some (rounded v { a = s.Asked_spec.a; b = s.Asked_spec.b }) :: Some 0Z :: counts} =
  given_def v s counts; let r = Dividing.rounded v { a = s.Asked_spec.a; b = s.Asked_spec.b } in ()

(* What the definition gives is right, and what is right is what it gives. [rest] is what stands behind the figures of the window. *)
let (means_are @ total) (c : {c : chain | good c}) (from : t) (behind : t) (s : {s : seen list | s === within c.zone { Window_spec.from; behind } (all_seen c c.shots)}) (rest : t option list)
    (figure : t option) (why : t option) (n : t option) (k : t option) (m : t option) :
    {u : unit | means_right c from behind figure why n k m === (of_means c s rest === figure :: why :: n :: k :: m :: rest)} =
  lists_are c from behind c.shots; let u = all_p s in let v = all_q s in let i = many_seen s in means_right_def c from behind figure why n k m; of_means_def c s rest; Middle_laws.counts_are (whole 0Z) u; Middle_laws.counts_are (whole 0Z) v; Order_laws.many_up u; Order_laws.many_up v;
  let counts = Some i :: Some (many u) :: Some (many v) :: rest in none_def 1Z counts; none_def 2Z counts; none_def 3Z counts; is_known n i; is_known k (many u); is_known m (many v); is_known why 0Z; is_known why 1Z; is_known why 2Z; is_known why 3Z; is_known why 4Z; is_known figure 0Z; gone_is figure;
  if i = 0Z || many u = 0Z || many v = 0Z then ()
  else begin
    mean_is u; mean_is v; let p = mean u in let q = mean v in Image_laws.index_is p q;
    if is_nought p q then () else begin let x = index_value p q in given_is x c.scale counts; rounded_is c x; if rounded_right c x figure then rounded_one c x figure else () end end
(* The two in the middle: a figure that is decided, or reason 5. *)
let (two_right @ total) (c : chain) (d : {d : frac list | Order_laws.all_up d && not (d === [])}) (counts : t option list) (figure : t option) (why : t option) :
    {u : unit | squared_right c d figure why === (of_two (two_middle d) c.scale counts === figure :: why :: counts) && (match of_two (two_middle d) c.scale counts with _ :: _ :: r -> r === counts | _ -> false)} =
  Pair_laws.two_are d; let v = two_middle d in squared_right_def c d figure why; of_two_def v c.scale counts; none_def 5Z counts; let r = Pair_spec.low_pair v.lower.top v.lower.low v.upper.top v.upper.low c.scale.Asked_spec.a c.scale.Asked_spec.b in
  is_known why 0Z; is_known why 5Z; is_known figure r; gone_is figure
let (indices_are @ total) (c : {c : chain | good c && not (c.what === Of_means)}) (from : t) (behind : t) (s : {s : seen list | s === within c.zone { Window_spec.from; behind } (all_seen c c.shots)}) (rest : t option list)
    (figure : t option) (why : t option) (n : t option) (k : t option) :
    {u : unit | indices_right c from behind figure why n k === (of_indices c s rest === figure :: why :: n :: k :: rest)} =
  lists_are c from behind c.shots; let d = all_index s in let i = many_seen s in indices_right_def c from behind figure why n k; of_indices_def c s rest; Middle_laws.counts_are (whole 0Z) d; Order_laws.many_up d;
  let counts = Some i :: Some (many d) :: rest in none_def 1Z counts; none_def 2Z counts; is_known n i; is_known k (many d); is_known why 0Z; is_known why 1Z; is_known why 2Z; gone_is figure;
  if i = 0Z || many d = 0Z then ()
  else begin
    match c.what with
    | Squared -> two_right c d counts figure why
    | _ -> mean_is d; centre_up d; let x = (match c.what with Middle -> middle d | _ -> mean d) in given_is x c.scale counts; rounded_is c x; if rounded_right c x figure then rounded_one c x figure else () end

(* {1 All windows} *)

let rec (figures_are @ total) (c : {c : chain | good c}) (days : t option list) : {u : unit | each_right c days (figures c (all_seen c c.shots) days)} =
  let l = all_seen c c.shots in let a = figures c l days in figures_def c l days; each_right_def c days a;
  match days with
  | Some from :: Some behind :: r ->
    figures_are c r; let s = within c.zone { Window_spec.from; behind } l in let rest = figures c l r in
    (match c.what with
      | Of_means -> of_means_def c s rest; let cs = Some (many_seen s) :: Some (many (all_p s)) :: Some (many (all_q s)) :: rest in none_def 1Z cs; none_def 2Z cs; none_def 3Z cs; given_is (index_value (mean (all_p s)) (mean (all_q s))) c.scale cs;
        (match a with f :: why :: n :: k :: m :: _ -> means_are c from behind s rest f why n k m | _ -> ())
      | _ -> of_indices_def c s rest; let d = all_index s in let cs = Some (many_seen s) :: Some (many d) :: rest in none_def 1Z cs; none_def 2Z cs; given_is (match c.what with Middle -> middle d | _ -> mean d) c.scale cs; of_two_def (two_middle d) c.scale cs; none_def 5Z cs;
        (match a with f :: why :: n :: k :: _ -> indices_are c from behind s rest f why n k | _ -> ()))
  | _ -> ()
let rec (figures_one @ total) (c : {c : chain | good c}) (days : t option list) (a : {a : t option list | each_right c days a}) : {u : unit | a === figures c (all_seen c c.shots) days} =
  let l = all_seen c c.shots in figures_def c l days; each_right_def c days a;
  match days with
  | Some from :: Some behind :: r ->
    let s = within c.zone { Window_spec.from; behind } l in
    (match c.what, a with
      | Of_means, f :: why :: n :: k :: m :: later -> figures_one c r later; means_are c from behind s later f why n k m
      | Of_means, _ -> ()
      | _, f :: why :: n :: k :: later -> figures_one c r later; indices_are c from behind s later f why n k
      | _ -> ())
  | _ -> ()
