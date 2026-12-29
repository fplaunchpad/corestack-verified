(* The two statements of section 9 say the same. *)
open Form_spec
open Shapes_plain
open Group_plain
module S = Shape_spec
module T = Group_spec
module P = Plain_shapes

module N = Refusal_spec

let rec (distance_told @ total) (k : {k : int | 1 <= k}) (l : line list) : {u : unit | distance k l === T.known l k} = distance_def k l; T.known_def l k; match l with [] -> () | _ :: later -> if k = 1 then () else distance_told (k - 1) later
let rec (counts_told @ total) (l : line list) (high : int) (g : {g : int list | N.all_between 1 high g}) : {u : unit | classes_in g = T.length g && distances_in l g = T.known_count l g} =
  N.all_between_def 1 high g; classes_in_def g; T.length_def g; distances_in_def l g; T.known_count_def l g; match g with [] -> () | k :: later -> distance_told k l; counts_told l high later
let rec (none_told @ total) (near : bool) (l : line list) (high : int) (g : {g : int list | N.all_between 1 high g}) (d : int) :
    {u : unit | none_better near l g d = (match T.chosen near l g with None -> true | Some s -> not (better near s.T.metres d)) && (T.known_count l g = 0Z) = (match T.chosen near l g with None -> true | _ -> false) && Bigint.( <= ) 0Z (T.known_count l g)
      && Bigint.( <= ) (T.known_count l g) (T.length g)} =
  N.all_between_def 1 high g; none_better_def near l g d; T.chosen_def near l g; T.known_count_def l g; T.length_def g;
  match g with [] -> () | k :: later -> distance_told k l; none_told near l high later d; (match T.known l k with None -> () | Some e -> better_def near e d; (match T.chosen near l later with None -> () | Some s -> better_def near s.T.metres d))
let rec (answer_told @ total) (near : bool) (l : line list) (high : int) (g : {g : int list | N.all_between 1 high g}) (c : int) (d : int) : {u : unit | is_answer near l g c d = (T.chosen near l g === Some { T.metres = d; of_class = c })} =
  N.all_between_def 1 high g; is_answer_def near l g c d; T.chosen_def near l g;
  match g with [] -> () | k :: later ->
    distance_told k l; answer_told near l high later c d; none_told near l high later d;
    (match T.known l k with None -> () | Some e -> better_def near d e; (match T.chosen near l later with None -> () | Some s -> better_def near s.T.metres d; better_def near s.T.metres e))
let (row_told @ total) (near : bool) (skip : bool) (l : line list) (high : int) (g : {g : int list | N.all_between 1 high g}) (r : cell list) : {u : unit | row_says near skip l g r = (r === T.group near skip l (Some g))} =
  row_says_def near skip l g r; T.group_def near skip l (Some g); counts_told l high g; none_told near l high g 0; let k = T.known_count l g in let n = T.length g in
  match r with
  | d :: c :: a :: b :: _ ->
    Site_laws.says_told a k; Site_laws.says_told b n; Site_laws.says_told c 0Z; Site_laws.says_told d 0Z; let v = number_in d in let w = number_in c in number_in_def d; number_in_def c; P.big_told v; P.big_told w; Site_laws.says_told d (big v); Site_laws.says_told c (big w); answer_told near l high g w v;
    (match T.chosen near l g with None -> () | Some s -> P.big_told s.T.metres; P.big_told s.T.of_class)
  | _ -> ()
(* Each line has one group, and its classes are from 1 on. *)
let[@def] rec groups_fit (high : int) (m : line list) : bool = match m with [] -> true | h :: later -> (match h.rows with [] -> false | r :: _ -> (match r with None -> false | Some g -> N.all_between 1 high g)) && groups_fit high later
let rec (answers_told @ total) (near : bool) (skip : bool) (l : line list) (high : int) (m : {m : line list | groups_fit high m}) (a : cell list list) : {u : unit | answers near skip l m a = (a === T.groups near skip l m)} =
  groups_fit_def high m; answers_def near skip l m a; T.groups_def near skip l m;
  match m with [] -> () | h :: later -> group_in_def h; (match a with [] -> () | r :: rest -> (match h.rows with [] -> () | t :: _ -> (match t with None -> () | Some g -> row_told near skip l high g r)); answers_told near skip l high later rest)
