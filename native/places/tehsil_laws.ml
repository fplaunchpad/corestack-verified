(* The two statements of section 3 say the same. *)
open Form_spec
open Shapes_plain
open Tehsil_plain
module S = Shape_spec
module R = Region_spec
module L = Region_laws
module T = Tehsil_spec
module P = Plain_shapes
module G = Plain_regions

let rec (nameless_told @ total) (l : row list) : {u : unit | nameless l = T.some_blank l} = nameless_def l; T.some_blank_def l; match l with [] -> () | r :: later -> Names_laws.blank_told r; nameless_told later
let rec (all_same_told @ total) (l : row list) (m : row list) : {u : unit | all_same l m = T.same_rows l m} =
  all_same_def l m; T.same_rows_def l m; match l with [] -> () | r :: l -> (match m with [] -> () | s :: m -> Names_laws.same_told r s; all_same_told l m)
let (asked_told @ total) (asked : row list) (h : line) : {u : unit | is_asked asked h = T.is_found asked h} = is_asked_def asked h; T.is_found_def asked h; nameless_told h.rows; all_same_told h.rows asked
let rec (lines_told @ total) (asked : row list) (l : line list) : {u : unit | lines_that (Asked asked) l = T.found_count asked l && lines_that Nameless l = T.blank_count l && asked_land asked l === T.tehsil asked l} =
  lines_that_def (Asked asked) l; lines_that_def Nameless l; T.found_count_def asked l; T.blank_count_def l; asked_land_def asked l; T.tehsil_def asked l;
  match l with [] -> () | h :: later -> lines_told asked later; asked_told asked h; nameless_told h.rows; G.parts_told h; let r = asked_land asked later in G.onto_told (if is_asked asked h then parts_of h else []) r; R.joined_def [] r

let (says_told @ total) (c : cell) (v : Bigint.t) : {u : unit | says c v = (c === S.N v)} = says_def c v; match c with S.M -> () | S.N _ -> ()
let (belongs_told @ total) (q : question) (g : {g : R.region | g.R.shape === R.all_parts g.R.number q.two}) : {u : unit | belongs q g.R.number = T.is_chosen q.a q.b (T.tehsil q.asked q.one) g} =
  let v = g.R.number in let t = T.tehsil q.asked q.one in belongs_def q v; T.is_chosen_def q.a q.b t g; G.land_told v q.two; lines_told q.asked q.one; P.touching_told g.R.shape t; P.both_told g.R.shape t; P.size_told g.R.shape;
  P.is_some_told (S.shared g.R.shape t); P.big_told q.b; let s = S.shared g.R.shape t in let a = S.area g.R.shape in T.enough_def (S.big q.b) s a;
  let n = Bigint.mul in let _ : {u : unit | n (big q.b) (n a.Area_spec.n s.Area_spec.d) = n (n (big q.b) a.Area_spec.n) s.Area_spec.d && n 1_000_000Z (n s.Area_spec.n a.Area_spec.d) = n (n 1_000_000Z s.Area_spec.n) a.Area_spec.d} = () in ()
let (row_told @ total) (q : question) (g : {g : R.region | g.R.shape === R.all_parts g.R.number q.two}) (r : cell list) :
    {u : unit | row_says q g.R.number r = (r === [ S.N (S.big g.R.number); S.share (S.shared g.R.shape (T.tehsil q.asked q.one)) (S.area g.R.shape) ])} =
  let v = g.R.number in let t = T.tehsil q.asked q.one in row_says_def q v r; G.land_told v q.two; lines_told q.asked q.one; P.both_told g.R.shape t; P.size_told g.R.shape; P.big_told v;
  match r with [] -> () | n :: more -> says_told n (big v); (match more with [] -> () | c :: _ -> P.share_told c (S.shared g.R.shape t) (S.area g.R.shape))

(* [s] are the numbers above [low], in growing order. *)
let rec (rows_told @ total) (q : question) (low : int) (s : {s : int list | L.grows low s}) (fact : ((v : {v : int | low < v}) -> {u : unit | L.member v s = R.has_number v q.two})) (a : cell list list) :
    {u : unit | rows_say q low a = (a === T.chosen q.a q.b (T.tehsil q.asked q.one) (R.regions_for s q.two)) && without_area q low = T.empty_count (R.regions_for s q.two)} =
  let t = T.tehsil q.asked q.one in let l = R.regions_for s q.two in
  rows_say_def q low a; without_area_def q low; R.regions_for_def s q.two; T.chosen_def q.a q.b t l; T.empty_count_def l; G.head_told low q.two s (fun v -> fact v); L.grows_def low s;
  match s with
  | [] -> ()
  | x :: more ->
    let g = { R.number = x; first = R.place_of x q.two 0; shape = R.all_parts x q.two } in
    let next = (fun (v : {v : int | x < v}) : {u : unit | L.member v more = R.has_number v q.two} -> fact v; G.rest_told x more v) in
    belongs_told q g; G.land_told x q.two; P.size_told g.R.shape; P.is_some_told (S.area g.R.shape);
    rows_told q x more (fun v -> next v) (match a with [] -> [] | _ :: rest -> rest); rows_told q x more (fun v -> next v) a;
    (match a with [] -> () | r :: _ -> row_told q g r)
let (answers_told @ total) (q : question) (positive : ((v : {v : int | v <= 0}) -> {u : unit | not (R.has_number v q.two)})) (a : cell list list) : {u : unit | answers q a = (a === T.answer q)} =
  answers_def q a; T.answer_def q; R.regions_def q.two; G.all_told 0 q.two (fun v -> positive v); lines_told q.asked q.one;
  rows_told q 0 (R.numbers_of q.two) (fun v -> L.numbers_told q.two v) (match a with [] -> [] | _ :: rest -> rest);
  match a with [] -> () | first :: _ -> (match first with [] -> () | f :: more -> says_told f (lines_that (Asked q.asked) q.one);
    (match more with [] -> () | b :: more -> says_told b (lines_that Nameless q.one); (match more with [] -> () | e :: _ -> says_told e (without_area q 0))))
