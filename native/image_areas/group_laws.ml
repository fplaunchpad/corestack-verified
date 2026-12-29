(* The figures of the definition are right by the second statement, and no others are, for a question about groups that is not refused. *)
open Number_spec
open Group_spec
open Asked_spec
open Plain
open Plain_groups
open Layout_laws
open Place_laws
open Figure_laws
open Account_laws

let (scale_told @ total) (b : {b : bytes | accepted b}) :
    {u : unit | Bigint.equal (whole b 6) (big (number b 6)) && Bigint.equal (whole b 7) (big (number b 7)) && Bigint.equal (whole b 8) (big (number b 8)) && Bigint.( <= ) 0Z (whole b 6) && Bigint.( <= ) 1Z (whole b 7) && Bigint.( <= ) 1Z (whole b 8)} =
  accepted_told b; accepted_def b; fits_def (number b 6) 0 1_000_000 false; fits_def (number b 7) 1 1_000_000_000 false; fits_def (number b 8) 1 1_000_000_000_000 false; big_def (number b 6); big_def (number b 7); big_def (number b 8);
  Number_laws.number_is b 6; Number_laws.number_is b 7; Number_laws.number_is b 8

(* {1 The reason} *)

let (reason_is @ total) (n : Bigint.t) (u : {u : tally | Bigint.( <= ) 0Z u.k && Bigint.( <= ) u.k u.m && Bigint.( <= ) u.m n}) (least : Bigint.t) (r : Bigint.t) : {u_ : unit | reason_says n u.m u.s u.k u.ks least r = Bigint.equal r (Bigint.of_int (reason least n u))} =
  reason_says_def n u.m u.s u.k u.ks least r; reason_def least n u;
  let _ : {u_ : unit | Bigint.mul 1_000_000Z u.ks = Bigint.mul u.ks 1_000_000Z && Bigint.mul u.s least = Bigint.mul least u.s} = () in ()

(* {1 One group} *)

(* What the accounts of a group are, for the first two of them. *)
let (group_sums @ total) (b : {b : bytes | accepted b}) (j : {j : int | 0 <= j && j < groups b}) :
    {u : unit | let l = pixels_from b (-1) 0 in let u = tally_of (group_of b j) l in Bigint.equal (closed b j 0 Heads) u.m && Bigint.equal (closed b j 0 Load) u.s && Bigint.equal (area_of b false (many b)) (weights l) && Bigint.equal (area_of b true (many b)) (weights (without_class l))
      && Bigint.equal (size l) (whole b 1) && Bigint.equal (big (pixels b)) (whole b 1) && (many b = 0) = Bigint.equal (whole b 1) 0Z && Bigint.( <= ) (whole b 1) (weights l)} =
  accepted_shaped b; counts_told b; let l = pixels_from b (-1) 0 in let u = tally_of (group_of b j) l in fitting_def b Heads 0 (-1); fitting_def b Load 0 (-1); closed_told b j Heads 0 (-1); closed_told b j Load 0 (-1); part_def Heads u; part_def Load u;
  area_told b (pixels b); pixels_from_def b (-1) (pixels b); weights_def []; without_class_def []; size_told b (-1) 0; big_def (pixels b); fair_told b (-1) 0; List_laws.sums_above l
let (group_told @ total) (b : {b : bytes | accepted b}) (j : {j : int | 0 <= j && j < groups b}) :
    {u : unit | let l = pixels_from b (-1) 0 in let u = tally_of (group_of b j) l in group_says b j (Pixel_spec.Number u.m) (Pixel_spec.Number u.s) (if Bigint.equal (big (pixels b)) 0Z then Pixel_spec.Nothing else Pixel_spec.Number (millionths u.s (weights l)))} =
  group_sums b j; let l = pixels_from b (-1) 0 in let u = tally_of (group_of b j) l in let f = if Bigint.equal (big (pixels b)) 0Z then Pixel_spec.Nothing else Pixel_spec.Number (millionths u.s (weights l)) in
  group_says_def b j (Pixel_spec.Number u.m) (Pixel_spec.Number u.s) f; is_number_def (Pixel_spec.Number u.m) (closed b j 0 Heads); is_number_def (Pixel_spec.Number u.s) (closed b j 0 Load); share_says_def (many b = 0) (closed b j 0 Load) (area_of b false (many b)) f; is_nothing_def f;
  accepted_shaped b; counts_told b; millionths_def u.s (weights l); if many b = 0 then () else rounded_told (Bigint.mul 1_000_000Z u.s) (weights l)
let (one_group @ total) (b : {b : bytes | accepted b}) (j : {j : int | 0 <= j && j < groups b}) (m : Pixel_spec.field) (s : Pixel_spec.field) (share : {share : Pixel_spec.field | group_says b j m s share}) :
    {u : unit | let l = pixels_from b (-1) 0 in let u = tally_of (group_of b j) l in m === Pixel_spec.Number u.m && s === Pixel_spec.Number u.s && share === (if Bigint.equal (big (pixels b)) 0Z then Pixel_spec.Nothing else Pixel_spec.Number (millionths u.s (weights l)))} =
  group_sums b j; let l = pixels_from b (-1) 0 in let u = tally_of (group_of b j) l in group_says_def b j m s share; one_number (closed b j 0 Heads) m; one_number (closed b j 0 Load) s; share_says_def (many b = 0) (closed b j 0 Load) (area_of b false (many b)) share;
  accepted_shaped b; counts_told b; millionths_def u.s (weights l); if many b = 0 then one_nothing share else one_rounded (Bigint.mul (closed b j 0 Load) 1_000_000Z) (area_of b false (many b)) share

(* {1 One group in one image} *)

let (image_sums @ total) (b : {b : bytes | accepted b}) (j : {j : int | 0 <= j && j < groups b}) (t : {t : int | 0 <= t && t < images b}) :
    {u : unit | let u = tally_of (group_of b j) (pixels_from b t 0) in Bigint.equal (closed b j t Heads) u.m && Bigint.equal (closed b j t Load) u.s && Bigint.equal (closed b j t Heard) u.k && Bigint.equal (closed b j t Heard_load) u.ks && Bigint.equal (closed b j t Worth) u.q
      && Bigint.equal (big (pixels b)) (whole b 1) && Bigint.( <= ) 0Z u.k && Bigint.( <= ) u.k u.m && Bigint.( <= ) u.k u.ks && Bigint.( <= ) u.m u.s && Bigint.( <= ) u.m (whole b 1)} =
  let l = pixels_from b t 0 in let u = tally_of (group_of b j) l in let f = fitting_def b in f Heads t t; f Load t t; f Heard t t; f Heard_load t t; f Worth t t;
  closed_told b j Heads t t; closed_told b j Load t t; closed_told b j Heard t t; closed_told b j Heard_load t t; closed_told b j Worth t t; part_def Heads u; part_def Load u; part_def Heard u; part_def Heard_load u; part_def Worth u;
  accepted_shaped b; counts_told b; size_told b t 0; big_def (pixels b); fair_told b t 0; List_laws.tally_range (group_of b j) l
let[@def] why_of (b : bytes) (u : tally) : int = reason (big (number b 6)) (big (pixels b)) u
let[@def] mean_of (b : bytes) (u : tally) : Pixel_spec.field = average (big (number b 6)) (big (number b 7)) (big (number b 8)) (big (pixels b)) u
let[@def] known_of (u : tally) : Pixel_spec.field = if Bigint.equal u.m 0Z then Pixel_spec.Nothing else Pixel_spec.Number (millionths u.ks u.s)
let (image_told @ total) (b : {b : bytes | accepted b}) (j : {j : int | 0 <= j && j < groups b}) (t : {t : int | 0 <= t && t < images b}) :
    {u : unit | let u = tally_of (group_of b j) (pixels_from b t 0) in image_says b j t (mean_of b u) (Pixel_spec.Number (Bigint.of_int (why_of b u))) (Pixel_spec.Number u.k) (Pixel_spec.Number u.ks) (known_of u)} =
  image_sums b j t; scale_told b; let u = tally_of (group_of b j) (pixels_from b t 0) in let r = Bigint.of_int (why_of b u) in let k = Pixel_spec.Number u.k in let ks = Pixel_spec.Number u.ks in
  image_says_def b j t (mean_of b u) (Pixel_spec.Number r) k ks (known_of u); why_of_def b u; mean_of_def b u; known_of_def u; let least = big (number b 6) in let a = big (number b 7) in let c = big (number b 8) in let n = big (pixels b) in
  average_def least a c n u; reason_is n u least r; reason_def least n u; is_number_def k (closed b j t Heard); is_number_def ks (closed b j t Heard_load); is_nothing_def (mean_of b u); is_nothing_def (known_of u);
  share_says_def (Bigint.equal (closed b j t Heads) 0Z) (closed b j t Heard_load) (closed b j t Load) (known_of u); millionths_def u.ks u.s;
  (if why_of b u = 0 then begin let d = Bigint.mul u.ks c in let _ : {x : unit | Bigint.( < ) 0Z d && Bigint.mul c u.ks = d && Bigint.mul a u.q = Bigint.mul u.q a} = () in rounded_told (Bigint.mul u.q a) d end else ());
  if Bigint.equal u.m 0Z then () else rounded_told (Bigint.mul 1_000_000Z u.ks) u.s
let (one_image @ total) (b : {b : bytes | accepted b}) (j : {j : int | 0 <= j && j < groups b}) (t : {t : int | 0 <= t && t < images b}) (mean : Pixel_spec.field) (why : Pixel_spec.field) (k : Pixel_spec.field) (ks : Pixel_spec.field)
    (share : {share : Pixel_spec.field | image_says b j t mean why k ks share}) :
    {u : unit | let u = tally_of (group_of b j) (pixels_from b t 0) in mean === mean_of b u && why === Pixel_spec.Number (Bigint.of_int (why_of b u)) && k === Pixel_spec.Number u.k && ks === Pixel_spec.Number u.ks && share === known_of u} =
  image_sums b j t; scale_told b; let u = tally_of (group_of b j) (pixels_from b t 0) in image_says_def b j t mean why k ks share; why_of_def b u; mean_of_def b u; known_of_def u; let least = big (number b 6) in let a = big (number b 7) in let c = big (number b 8) in let n = big (pixels b) in
  average_def least a c n u; reason_def least n u; one_number (closed b j t Heard) k; one_number (closed b j t Heard_load) ks; share_says_def (Bigint.equal (closed b j t Heads) 0Z) (closed b j t Heard_load) (closed b j t Load) share; millionths_def u.ks u.s;
  (match why with
   | Pixel_spec.Number r ->
     reason_is n u least r;
     if Bigint.equal r 0Z then begin let d = Bigint.mul u.ks c in let _ : {x : unit | Bigint.( < ) 0Z d && Bigint.mul c u.ks = d && Bigint.mul a u.q = Bigint.mul u.q a} = () in one_rounded (Bigint.mul a u.q) (Bigint.mul c u.ks) mean end else one_nothing mean
   | _ -> ());
  if Bigint.equal u.m 0Z then one_nothing share else one_rounded (Bigint.mul u.ks 1_000_000Z) u.s share

(* {1 All images and groups} *)

let rec (images_told @ total) (b : {b : bytes | accepted b}) (j : {j : int | 0 <= j && j < groups b}) (t : {t : int | 0 <= t}) (rest : Pixel_spec.field list) : {u : unit | images_say b j t (images_answer b j t rest) === Some rest} =
  accepted_shaped b; counts_told b; let a = images_answer b j t rest in images_answer_def b j t rest; images_say_def b j t a;
  if t < images b then begin
    let more = images_answer b j (t + 1) rest in let u = tally_of (group_of b j) (pixels_from b t 0) in image_fields_def (big (number b 6)) (big (number b 7)) (big (number b 8)) (big (pixels b)) u more; why_of_def b u; mean_of_def b u; known_of_def u; image_told b j t; images_told b j (t + 1) rest end else ()
[@@decreases let t : int = t in let n : int = images b in if 0 <= t && t < n then n - t else 0]
let rec (one_images @ total) (b : {b : bytes | accepted b}) (j : {j : int | 0 <= j && j < groups b}) (t : {t : int | 0 <= t}) (a : Pixel_spec.field list) : {u : unit | match images_say b j t a with None -> true | Some rest -> a === images_answer b j t rest} =
  accepted_shaped b; counts_told b; images_say_def b j t a; (match images_say b j t a with None -> () | Some rest -> images_answer_def b j t rest);
  if t < images b then (match a with
    | mean :: why :: k :: ks :: share :: later ->
      if image_says b j t mean why k ks share then begin
        one_image b j t mean why k ks share; one_images b j (t + 1) later; let u = tally_of (group_of b j) (pixels_from b t 0) in why_of_def b u; mean_of_def b u; known_of_def u;
        (match images_say b j (t + 1) later with None -> () | Some rest -> image_fields_def (big (number b 6)) (big (number b 7)) (big (number b 8)) (big (pixels b)) u (images_answer b j (t + 1) rest)) end else ()
    | _ -> ()) else ()
[@@decreases let t : int = t in let n : int = images b in if 0 <= t && t < n then n - t else 0]
let rec (all_images_told @ total) (b : {b : bytes | accepted b}) (j : {j : int | 0 <= j}) : {u : unit | all_images_say b j (all_images b j)} =
  accepted_shaped b; counts_told b; all_images_def b j; all_images_say_def b j (all_images b j); if j < groups b then begin images_told b j 0 (all_images b (j + 1)); all_images_told b (j + 1) end else ()
[@@decreases let j : int = j in let n : int = groups b in if 0 <= j && j < n then n - j else 0]
let rec (one_all_images @ total) (b : {b : bytes | accepted b}) (j : {j : int | 0 <= j}) (a : {a : Pixel_spec.field list | all_images_say b j a}) : {u : unit | a === all_images b j} =
  accepted_shaped b; counts_told b; all_images_def b j; all_images_say_def b j a; if j < groups b then begin one_images b j 0 a; (match images_say b j 0 a with None -> () | Some rest -> one_all_images b (j + 1) rest) end else ()
[@@decreases let j : int = j in let n : int = groups b in if 0 <= j && j < n then n - j else 0]
let rec (groups_told @ total) (b : {b : bytes | accepted b}) (j : {j : int | 0 <= j}) : {u : unit | groups_say b j (groups_answer b (weights (pixels_from b (-1) 0)) j (all_images b 0))} =
  accepted_shaped b; counts_told b; let whole_ = weights (pixels_from b (-1) 0) in let rest = all_images b 0 in groups_answer_def b whole_ j rest; groups_say_def b j (groups_answer b whole_ j rest);
  if j < groups b then begin group_fields_def (big (pixels b)) whole_ (tally_of (group_of b j) (pixels_from b (-1) 0)) (groups_answer b whole_ (j + 1) rest); group_told b j; groups_told b (j + 1) end else all_images_told b 0
[@@decreases let j : int = j in let n : int = groups b in if 0 <= j && j < n then n - j else 0]
let rec (one_groups @ total) (b : {b : bytes | accepted b}) (j : {j : int | 0 <= j}) (a : {a : Pixel_spec.field list | groups_say b j a}) : {u : unit | a === groups_answer b (weights (pixels_from b (-1) 0)) j (all_images b 0)} =
  accepted_shaped b; counts_told b; let whole_ = weights (pixels_from b (-1) 0) in let rest = all_images b 0 in groups_answer_def b whole_ j rest; groups_say_def b j a;
  if j < groups b then (match a with
    | m :: s :: share :: later -> one_group b j m s share; one_groups b (j + 1) later; group_fields_def (big (pixels b)) whole_ (tally_of (group_of b j) (pixels_from b (-1) 0)) (groups_answer b whole_ (j + 1) rest)
    | _ -> ()) else one_all_images b 0 a
[@@decreases let j : int = j in let n : int = groups b in if 0 <= j && j < n then n - j else 0]
let (figures_told @ total) (b : {b : bytes | accepted b}) : {u : unit | figures_say b (groups_fields b)} =
  accepted_shaped b; counts_told b; group_sums b 0; groups_told b 0; let l = pixels_from b (-1) 0 in groups_fields_def b; area_fields_def l (groups_answer b (weights l) 0 (all_images b 0)); figures_say_def b (groups_fields b);
  is_number_def (Pixel_spec.Number (size l)) (whole b 1); is_number_def (Pixel_spec.Number (weights l)) (area_of b false (many b)); is_number_def (Pixel_spec.Number (weights (without_class l))) (area_of b true (many b))
let (one_figures @ total) (b : {b : bytes | accepted b}) (a : {a : Pixel_spec.field list | figures_say b a}) : {u : unit | a === groups_fields b} =
  accepted_shaped b; counts_told b; group_sums b 0; let l = pixels_from b (-1) 0 in groups_fields_def b; area_fields_def l (groups_answer b (weights l) 0 (all_images b 0)); figures_say_def b a;
  match a with n :: all :: open_ :: rest -> one_number (whole b 1) n; one_number (area_of b false (many b)) all; one_number (area_of b true (many b)) open_; one_groups b 0 rest | _ -> ()
