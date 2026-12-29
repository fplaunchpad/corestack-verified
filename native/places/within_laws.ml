(* The two statements of sections 5 and 6 say the same. *)
open Form_spec
open Shapes_plain
open Within_plain
module S = Shape_spec
module R = Region_spec
module L = Region_laws
module T = Within_spec
module P = Plain_shapes
module G = Plain_regions

let rec (area_told @ total) (p : corner) (l : line list) : {u : unit | in_area p l = T.in_some p l} = in_area_def p l; T.in_some_def p l; match l with [] -> () | h :: later -> G.parts_told h; P.in_told p (parts_of h); area_told p later
let (work_told @ total) (area : line list) (f : place) : {u : unit | is_work In area f = (T.work area f === S.N 1Z) && is_work Out area f = (T.work area f === S.N 0Z) && is_work Unknown area f = (T.work area f === S.M)} =
  is_work_def In area f; is_work_def Out area f; is_work_def Unknown area f; T.work_def area f; match f with At p -> area_told p area | _ -> ()
let rec (works_told @ total) (area : line list) (l : line list) (a : cell list list) : {u : unit | let w = T.works area l in works_say area l a = (a === T.one_each w)
    && works_that In area l = T.count_cell (S.N 1Z) w && works_that Out area l = T.count_cell (S.N 0Z) w && works_that Unknown area l = T.count_cell S.M w} =
  let w = T.works area l in works_say_def area l a; T.works_def area l; T.one_each_def w; works_that_def In area l; works_that_def Out area l; works_that_def Unknown area l; T.count_cell_def (S.N 1Z) w; T.count_cell_def (S.N 0Z) w; T.count_cell_def S.M w;
  match l with [] -> () | h :: later ->
    works_told area later (match a with [] -> [] | _ :: rest -> rest); work_told area h.place; let c = T.work area h.place in T.work_def area h.place; T.same_cell_def (S.N 1Z) c; T.same_cell_def (S.N 0Z) c; T.same_cell_def S.M c;
    (match a with [] -> () | r :: _ -> (match r with [] -> () | c :: _ -> Site_laws.says_told c 1Z; Site_laws.says_told c 0Z))
let (works_answers_told @ total) (q : question) (a : cell list list) : {u : unit | works_answers q.one q.two a = (a === T.works_answer q)} =
  works_answers_def q.one q.two a; T.works_answer_def q; works_told q.one q.two (match a with [] -> [] | _ :: rest -> rest);
  match a with [] -> () | first :: _ -> (match first with [] -> () | c :: more -> Site_laws.says_told c (works_that In q.one q.two);
    (match more with [] -> () | c :: more -> Site_laws.says_told c (works_that Out q.one q.two); (match more with [] -> () | c :: _ -> Site_laws.says_told c (works_that Unknown q.one q.two))))

(* {1 The villages of a position} *)

let rec (rest_told @ total) (p : corner) (l : line list) : {u : unit | in_rest p l = T.in_loose p l} =
  in_rest_def p l; T.in_loose_def p l; match l with [] -> () | h :: later -> G.parts_told h; P.in_told p (parts_of h); T.village_number_def h; rest_told p later
let rec (holders_told @ total) (p : corner) (l : line list) (v : int) : {u : unit | let h = T.holders p l in L.growing h && L.member v h = (1 <= v && R.has_number v l && is_in p (land_of v l)) && (not (is_in p (land_of v l)) || R.has_number v l)} =
  T.holders_def p l; R.has_number_def v l; land_of_def v l; L.growing_def []; L.member_def v []; is_in_def p [];
  match l with
  | [] -> ()
  | h :: later ->
    holders_told p later v; G.parts_told h; P.in_told p (parts_of h); T.village_number_def h; G.has_told v h; has_def v h; G.in_onto p (if has v h then parts_of h else []) (land_of v later); L.put_told (T.village_number h) (T.holders p later) v

let (pair_told @ total) (n : int) (v : int) (title : bool) (r : cell list) : {u : unit | pair_says n v title r = (r === [ S.N (S.big n); S.N (S.big v); S.N (if title then 1Z else 0Z) ])} =
  pair_says_def n v title r; P.big_told n; P.big_told v; match r with [] -> () | c :: more -> Site_laws.says_told c (big n); (match more with [] -> () | c :: more -> Site_laws.says_told c (big v); (match more with [] -> () | c :: _ -> Site_laws.says_told c (if title then 1Z else 0Z)))
(* [t] are the villages with the position and a number above [low], in growing order. *)
let rec (villages_told @ total) (p : corner) (n : int) (title : bool) (l : line list) (low : int) (t : {t : int list | L.grows low t})
    (fact : ((v : {v : int | low < v}) -> {u : unit | L.member v t = (R.has_number v l && is_in p (land_of v l))})) (a : cell list list) (rest : cell list list) :
    {u : unit | (match villages_say p n title l low a with None -> true | Some r -> a === T.pairs_of n title t r) && (not (a === T.pairs_of n title t rest) || villages_say p n title l low a === Some rest)
      && (match t with [] -> villages_with p l low = 0Z | _ :: more -> Bigint.( <= ) 1Z (villages_with p l low) && (match more with [] -> villages_with p l low = 1Z | _ -> Bigint.( <= ) 2Z (villages_with p l low)))} =
  villages_say_def p n title l low a; villages_with_def p l low; T.pairs_of_def n title t rest; fewer low l; L.grows_def low t; (match villages_say p n title l low a with None -> () | Some r -> T.pairs_of_def n title t r);
  match after low l with
  | None -> (match t with [] -> () | x :: _ -> fact x; L.member_def x t; G.after_told low l x)
  | Some w ->
    fewer w l; G.after_told low l w; fact w; (match t with [] -> L.member_def w t | x :: _ -> L.member_def x t; fact x; G.after_told low l x);
    if is_in p (land_of w l) then
      (match t with
       | [] -> ()
       | x :: more ->
         (if x < w then () else if w < x then begin L.above x more w; L.member_def w t end else ());
         pair_told n w title (match a with [] -> [] | r :: _ -> r);
         villages_told p n title l w more (fun v -> fact v; L.member_def v t) (match a with [] -> [] | _ :: later -> later) rest;
         L.grows_def w more)
    else begin
      (match t with [] -> () | x :: more -> if x <= w then L.member_def x t else L.grows_def w t);
      L.grows_def w t; villages_told p n title l w t (fun v -> fact v) a rest end
[@@decreases lines_after low l]

(* {1 The lines of a facility} *)

let[@def] rec same_before (before : line list) (seen : int list) : bool =
  match before with [] -> (match seen with [] -> true | _ -> false) | h :: more -> (match seen with [] -> false | v :: seen -> v = T.facility_number h && same_before more seen)
let rec (before_told @ total) (n : int) (before : line list) (seen : {s : int list | same_before before s}) : {u : unit | was_there n before = Refusal_spec.member n seen} =
  same_before_def before seen; was_there_def n before; Refusal_spec.member_def n seen; match before with [] -> () | h :: more -> number_of_def h; T.facility_number_def h; (match seen with [] -> () | _ :: s -> before_told n more s)
let[@def] lead (f : T.fate) (rest : cell list list) : cell list list = match f with T.Counts (n, named, v) -> T.pairs_of n named v rest | _ -> rest
let (facility_told @ total) (l : line list) (before : line list) (seen : {s : int list | same_before before s}) (h : line) (a : cell list list) (rest : cell list list) :
    {u : unit | let f = T.fate seen l h in (match facility_says l before h a with None -> true | Some r -> a === lead f r) && (not (a === lead f rest) || facility_says l before h a === Some rest)
      && is_kind Repeated l before h = (f === T.Repeat) && is_kind Without_place l before h = (f === T.No_position)
      && is_kind Held l before h = (match f with T.Counts (_, _, v) -> (match v with [] -> false | _ -> true) | _ -> false)
      && is_kind Held_twice l before h = (match f with T.Counts (_, _, v) -> (match v with [] -> false | _ :: more -> (match more with [] -> false | _ -> true)) | _ -> false)} =
  let f = T.fate seen l h in let n = number_of h in number_of_def h; T.facility_number_def h; before_told n before seen; facility_says_def l before h a; T.fate_def seen l h; lead_def f rest;
  is_kind_def Repeated l before h; is_kind_def Without_place l before h; is_kind_def Held l before h; is_kind_def Held_twice l before h;
  (match facility_says l before h a with None -> () | Some r -> lead_def f r);
  match h.place with
  | At p ->
    named_def h; T.has_name_def h; (match h.rows with [] -> () | r :: _ -> Names_laws.blank_told r); T.places_of_def p l; rest_told p l; let t = T.holders p l in
    let fact = (fun (v : {v : int | 0 < v}) : {u : unit | L.member v t = (R.has_number v l && is_in p (land_of v l))} -> holders_told p l v) in
    holders_told p l 0; L.growing_def t; L.grows_def 0 t; (match t with [] -> () | x :: _ -> holders_told p l x; L.member_def x t);
    villages_told p n (named h) l 0 t (fun v -> fact v) a rest;
    pair_told n 0 (named h) (match a with [] -> [] | r :: _ -> r); let z = [ 0 ] in T.pairs_of_def n (named h) z rest; T.pairs_of_def n (named h) [] rest;
    (match a with [] -> () | _ :: r -> T.pairs_of_def n (named h) z r; T.pairs_of_def n (named h) [] r); T.pairs_of_def n (named h) [] a
  | _ -> ()
let rec (all_told @ total) (l : line list) (before : line list) (seen : {s : int list | same_before before s}) (m : line list) (a : cell list list) :
    {u : unit | let f = T.fates seen l m in let c = T.counts f in all_say l before m a = (a === T.pairs f)
      && facilities_that Held l before m = c.T.held && facilities_that Held_twice l before m = c.T.twice && facilities_that Repeated l before m = c.T.repeats && facilities_that Without_place l before m = c.T.placeless} =
  let f = T.fates seen l m in all_say_def l before m a; T.fates_def seen l m; T.pairs_def f; T.counts_def f; let k = facilities_that_def in k Held l before m; k Held_twice l before m; k Repeated l before m; k Without_place l before m;
  match m with
  | [] -> ()
  | h :: later ->
    let b = h :: before in let s = T.facility_number h :: seen in same_before_def b s; let rest = T.pairs (T.fates s l later) in facility_told l before seen h a rest; lead_def (T.fate seen l h) rest;
    all_told l b s later rest; (match facility_says l before h a with None -> () | Some r -> all_told l b s later r)
let (facilities_told @ total) (q : question) (a : cell list list) : {u : unit | facilities_answers q.one q.two a = (a === T.facilities_answer q)} =
  let l = q.one in let m = q.two in facilities_answers_def l m a; T.facilities_answer_def q; same_before_def [] []; all_told l [] [] m (match a with [] -> [] | _ :: rest -> rest);
  match a with [] -> () | first :: _ -> (match first with [] -> () | c :: more -> Site_laws.says_told c (facilities_that Held l [] m); (match more with [] -> () | c :: more -> Site_laws.says_told c (facilities_that Held_twice l [] m);
    (match more with [] -> () | c :: more -> Site_laws.says_told c (facilities_that Repeated l [] m); (match more with [] -> () | c :: _ -> Site_laws.says_told c (facilities_that Without_place l [] m)))))
