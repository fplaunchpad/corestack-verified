(* The figures of the district a second time: exact numbers of pixels and areas, and the shares by what is left when they are multiplied back. *)
open Input_spec
open Input
open Rule_spec
open Sums
open Read_laws
open Figure_laws

(* {1 Millionths} *)

(* [q] is the number of millionths that [part] is of [all]: what is left is less than half a millionth of [all], or it is just a half and [q] is
   the larger of the two that are equally near. *)
let[@def] in_millionths (q : Bigint.t) (part : Bigint.t) (all : Bigint.t) =
  let twice_left = Bigint.mul 2Z (Bigint.sub (Bigint.mul 1_000_000Z part) (Bigint.mul q all)) in Bigint.( <= ) (Bigint.neg all) twice_left && Bigint.( < ) twice_left all
let[@def] does_not_exist (q : Bigint.t) = Bigint.equal q (Bigint.neg 1_000_000_000_000_000_000Z)

let (rounded_is @ total) (a : Bigint.t) (b : {b : Bigint.t | Bigint.( < ) 0Z b}) :
    {u : unit | let q = Quotient.rounded a b in let r = Bigint.sub (Bigint.add (Bigint.mul 2Z a) b) (Bigint.mul 2Z (Bigint.mul q b)) in Bigint.( <= ) 0Z r && Bigint.( < ) r (Bigint.mul 2Z b)} =
  Quotient.rounded_def a b; let v = ghost_ (Bigint.add (Bigint.mul 2Z a) b) in let d = ghost_ (Bigint.mul 2Z b) in let q = ghost_ (Bigint.div v d) in let r = ghost_ (Bigint.modulo v d) in
  let _ : {u : unit | v = Bigint.add (Bigint.mul d q) r && Bigint.( <= ) 0Z r && Bigint.( < ) r d} = () in
  let _ : {u : unit | Bigint.mul d q = Bigint.mul 2Z (Bigint.mul q b)} = () in ()

let (millionths_told @ total) (part : int) (all : {n : int | 0 <= n}) :
    {u : unit | let q = Quotient.millionths part all in if all = 0 then does_not_exist q else in_millionths q (Bigint.of_int part) (Bigint.of_int all)} =
  let q = Quotient.millionths part all in Quotient.millionths_def part all; Quotient.none_def (); does_not_exist_def q; in_millionths_def q (Bigint.of_int part) (Bigint.of_int all);
  if all = 0 then () else rounded_is (Bigint.mul 1_000_000Z (Bigint.of_int part)) (Bigint.of_int all)
(* There is one such number, *)
let (one_only @ total) (q : Bigint.t) (o : {o : Bigint.t | Bigint.( < ) q o}) (part : Bigint.t) (all : {all : Bigint.t | Bigint.( < ) 0Z all && in_millionths q part all}) : {u : unit | not (in_millionths o part all)} =
  in_millionths_def q part all; in_millionths_def o part all; Place.Exact.grows 1Z (Bigint.sub o q) all
(* and it is never the one for a figure that does not exist: a part that is at least minus the whole has at least minus a million. *)
let (exists_told @ total) (q : Bigint.t) (part : Bigint.t) (all : {all : Bigint.t | Bigint.( < ) 0Z all && Bigint.( <= ) (Bigint.neg all) part && in_millionths q part all}) :
    {u : unit | Bigint.( <= ) (-1_000_000Z) q && not (does_not_exist q) && (Bigint.( < ) part 0Z || Bigint.( <= ) 0Z q) && (Bigint.( < ) all part || Bigint.( <= ) q 1_000_000Z)} =
  in_millionths_def q part all; does_not_exist_def q;
  (if Bigint.( < ) q (-1_000_000Z) then Place.Exact.grows 1Z (Bigint.sub (-1_000_000Z) q) all else ());
  (if Bigint.( < ) q 0Z then Place.Exact.grows 1Z (Bigint.neg q) all else ());
  if Bigint.( < ) 1_000_000Z q then Place.Exact.grows 1Z (Bigint.sub q 1_000_000Z) all else ()

(* {1 The eight figures} *)

let rec (parts_is @ total) (b : accepted) (n : {n : int | 0 <= n && n <= pixels b}) : {u : unit | total b Seen n <= total b Eligible n && total b Predicted n <= 625_000_000 * total b Eligible n && total b Eligible n <= n} =
  total_def b Seen n; total_def b Eligible n; total_def b Predicted n; accepted_is b;
  if 0 < n then begin
    let i = n - 1 in parts_is b i; adds_def b Seen i; adds_def b Eligible i; adds_def b Predicted i; allowed_is b 5 i; density_def b i; total_is b Eligible i; total_is b Predicted i; total_is b Seen i end
  else ()
[@@decreases let n : int = n in n]

(* The area of the places of a list. *)
let[@def] area_of (l : point list) : Bigint.t = Bigint.mul 625_000_000Z (length l)
type figures = { unknown : Bigint.t; able : Bigint.t; gone : Bigint.t; expected : Bigint.t; more : Bigint.t; wrong_by : Bigint.t; gone_share : Bigint.t; expected_share : Bigint.t }
let[@def] no_pixel (l : point list) = match l with [] -> true | _ -> false
(* What the eight figures are, in the numbers of the file. *)
let[@def] district_is (b : bytes) (f : figures) =
  let eligible = area_of (pixels_of b Known_forest) in let observed = area_of (pixels_of b Lost_forest) in let predicted = densities b (pixels_of b Known_forest) in
  f.unknown = length (pixels_of b Unknown_forest) && f.able = eligible && f.gone = observed && f.expected = predicted && Bigint.add f.more observed = predicted
  && (if no_pixel (pixels_of b Lost_forest) then does_not_exist f.wrong_by else in_millionths f.wrong_by f.more observed && Bigint.( <= ) (-1_000_000Z) f.wrong_by)
  && (if no_pixel (pixels_of b Known_forest) then does_not_exist f.gone_share && does_not_exist f.expected_share
      else in_millionths f.gone_share observed eligible && in_millionths f.expected_share predicted eligible
        && Bigint.( <= ) 0Z f.gone_share && Bigint.( <= ) f.gone_share 1_000_000Z && Bigint.( <= ) 0Z f.expected_share && Bigint.( <= ) f.expected_share 1_000_000Z)

let[@def] figures_of (b : bytes) : figures =
  { unknown = Bigint.of_int (sum b Unjudged); able = Bigint.of_int (area (sum b Eligible)); gone = Bigint.of_int (area (sum b Seen)); expected = Bigint.of_int (sum b Predicted); more = Bigint.of_int (difference b);
    wrong_by = error b; gone_share = observed_share b; expected_share = predicted_share b }
let (district_told @ total) (b : accepted) : {u : unit | district_is b (figures_of b)} =
  let f = figures_of b in figures_of_def b; district_is_def b f; accepted_is b;
  let k = pixels_of b Known_forest in let l = pixels_of b Lost_forest in
  cell_on_def b Unknown_forest; cell_on_def b Known_forest; cell_on_def b Lost_forest; counted_by_def b Unknown_forest; counted_by_def b Known_forest; counted_by_def b Lost_forest; added_by_def b Known_forest;
  count_told b Unknown_forest; count_told b Known_forest; count_told b Lost_forest; densities_told b Known_forest; area_of_def k; area_of_def l; no_pixel_def k; no_pixel_def l; Cell_laws.length_is k; Cell_laws.length_is l;
  count_is b Unjudged; count_is b Eligible; count_is b Seen; sum_def b Predicted; sum_def b Seen; sum_def b Eligible; total_is b Predicted (pixels b); parts_is b (pixels b);
  difference_def b; error_def b; observed_share_def b; predicted_share_def b;
  let eligible = area (sum b Eligible) in let observed = area (sum b Seen) in area_def (sum b Eligible); area_def (sum b Seen);
  millionths_told (difference b) observed; millionths_told observed eligible; millionths_told (sum b Predicted) eligible;
  (if observed = 0 then () else exists_told (error b) (Bigint.of_int (difference b)) (Bigint.of_int observed));
  if eligible = 0 then () else begin exists_told (observed_share b) (Bigint.of_int observed) (Bigint.of_int eligible); exists_told (predicted_share b) (Bigint.of_int (sum b Predicted)) (Bigint.of_int eligible) end
