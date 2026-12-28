(* The map in the words of plain_areas.ml: the sums, the lines that are accepted or refused, and the rows of the output. *)
open Spec
open Questions
open Areas_spec
open Plain
open Plain_years
open Agree_z
open Agree_years
open Agree_scores
open Told_small
open Told_pixel
open Told_numbers
open Plain_areas

(* {1 The figures} *)

let rec (same_nth @ total) (l : score list) (t : {t : int | 1 <= t}) : {u : unit | score_at l t === nth_score l t} =
  score_at_def l t; nth_score_def l t; match l with [] -> () | _ :: later -> if t = 1 then () else same_nth later (t - 1)

type year = {t : int | 1 <= t && t <= 60}
type column = {j : int | 1 <= j && j <= 14}

let rec (add_up_is @ total) (l : cell list) (k : int) (t : year) (j : column) (sum : Bigint.t) : {u : unit | add_up l k t j sum = Bigint.add sum (area_of l k t j)} =
  area_of_def l k t j; add_up_def l k t j sum;
  match l with
  | [] -> ()
  | c :: later ->
    same_nth c.found t; counts_def j (score_at c.found t); (match nth_score c.found t with Some s -> in_column_def j s.state s.hold s.again | None -> ());
    add_up_is later k t j sum; add_up_is later k t j (Bigint.add sum (Bigint.of_int c.area))

let[@def] rec positive (l : cell list) = match l with [] -> true | c :: later -> 1 <= c.area && positive later

let rec (land_is @ total) (l : {l : cell list | positive l}) (k : int) (sum : {s : Bigint.t | Bigint.( <= ) 0Z s}) : {u : unit | Bigint.( <= ) sum (land_of l k sum) && (land_of l k sum = sum) = not (has_pixel l k)} =
  positive_def l; land_of_def l k sum; has_pixel_def l k; match l with [] -> () | c :: later -> land_is later k sum; land_is later k (Bigint.add sum (Bigint.of_int c.area))

let rec (area_range @ total) (l : {l : cell list | positive l}) (k : int) (t : int) (j : int) : {u : unit | Bigint.( <= ) 0Z (area_of l k t j) && Bigint.( <= ) (area_of l k t j) (Areas.whole l)} =
  positive_def l; area_of_def l k t j; Areas.whole_def l; match l with [] -> () | _ :: later -> area_range later k t j

let (figure_told @ total) (l : {l : cell list | positive l && Bigint.( <= ) (Areas.whole l) 1_000_000_000_000_000_000Z}) (k : int) (t : year) (j : column) : {u : unit | figure_says l k t j (figure l k t j)} = ghost_ (
  gone_is (); figure_says_def l k t j (figure l k t j); figure_def l k t j; let a = area_of l k t j in metres_def a; area_range l k t j; land_is l k 0Z; add_up_is l k t j 0Z;
  match Bigint.to_int_opt a with
  | None -> ()
  | Some a -> near_def a 10_000; let r = Rounding.divide Rounding.Nearest a 10_000 in
    Rounding.rounds_def Rounding.Nearest a 10_000 r; Rounding.Exact.nearest_def a 10_000 r; Exact.nearest_def (Bigint.of_int a) 10_000Z (Bigint.of_int r))

(* Every pixel has a score for year [t], of a kind that can be. *)
let[@def] rec all_together (l : cell list) (t : int) = match l with [] -> true | c :: later -> (match nth_score c.found t with Some s -> together s | None -> false) && all_together later t

let[@def] in_shed (c : cell) (k : int) = c.shed = k

module Sums = struct
  open Bigint
  let rec (areas_are @ total) (t : year) (l : {l : cell list | all_together l t}) (k : int) (sum : Bigint.t) :
      {u : unit | area_of l k t 1 + area_of l k t 2 + area_of l k t 3 + area_of l k t 4 = area_of l k t 14
        && area_of l k t 5 + area_of l k t 6 + area_of l k t 7 + area_of l k t 8 + area_of l k t 9 = area_of l k t 1
        && sum + area_of l k t 10 + area_of l k t 11 + area_of l k t 12 + area_of l k t 13 + area_of l k t 14 = land_of l k sum} = ghost_ (
    all_together_def l t; land_of_def l k sum;
    let column (j : column) : {u : unit | area_of l k t j = (match l with [] -> 0Z | c :: later -> (if in_shed c k && counts j (score_at c.found t) then of_int c.area else 0Z) + area_of later k t j)} =
      area_of_def l k t j; (match l with [] -> () | c :: _ -> in_shed_def c k) in
    column 1; column 2; column 3; column 4; column 5; column 6; column 7; column 8; column 9; column 10; column 11; column 12; column 13; column 14;
    match l with
    | [] -> ()
    | c :: later ->
      same_nth c.found t; in_shed_def c k; gone_is ();
      let s = score_at c.found t in
      (match s with Some s -> together_def s | None -> ());
      counts_def 1 s; counts_def 2 s; counts_def 3 s; counts_def 4 s; counts_def 5 s; counts_def 6 s; counts_def 7 s; counts_def 8 s; counts_def 9 s; counts_def 10 s; counts_def 11 s; counts_def 12 s; counts_def 13 s; counts_def 14 s;
      areas_are t later k (if in_shed c k then sum + of_int c.area else sum))

  let (parts_told @ total) (t : year) (l : {l : cell list | all_together l t}) (k : int) : {u : unit | Parts.add_to_whole l k t} = ghost_ (
    Parts.add_to_whole_def l k t; areas_are t l k 0Z;
    add_up_is l k t 1 0Z; add_up_is l k t 2 0Z; add_up_is l k t 3 0Z; add_up_is l k t 4 0Z; add_up_is l k t 5 0Z; add_up_is l k t 6 0Z; add_up_is l k t 7 0Z;
    add_up_is l k t 8 0Z; add_up_is l k t 9 0Z; add_up_is l k t 10 0Z; add_up_is l k t 11 0Z; add_up_is l k t 12 0Z; add_up_is l k t 13 0Z; add_up_is l k t 14 0Z)
end

(* {1 The lines} *)

let rec (results_are @ total) (w : int list) (n : {n : long | has_length w (3 * n)}) (t : {t : int | 1 <= t && t <= 1000}) :
    {u : unit | match results w with
      | Too_few -> false
      | Unfit -> true
      | Years l -> (match nth_score l t with
          | Some s -> t <= n && s.state = value w (3 * t - 2) && s.hold = value w (3 * t - 1) && s.again = value w (3 * t) && together s
          | None -> n < t)} = ghost_ (
  results_def w; has_length_def w (3 * n);
  match w with
  | [] -> nth_score_def [] t
  | [_] -> has_length_def [] (3 * n - 1)
  | [_; b] -> has_length_def [b] (3 * n - 1); has_length_def [] (3 * n - 2)
  | a :: b :: c :: later ->
    has_length_def (b :: c :: later) (3 * n - 1); has_length_def (c :: later) (3 * n - 2);
    results_are later (n - 1) (if t = 1 then 1 else t - 1); fits_def a b c; gone_is ();
    let i = 3 * t in
    value_def w (i - 2); value_def (b :: c :: later) (i - 3); value_def (c :: later) (i - 4);
    value_def w (i - 1); value_def (b :: c :: later) (i - 2); value_def (c :: later) (i - 3);
    value_def w i; value_def (b :: c :: later) (i - 1); value_def (c :: later) (i - 2);
    (match results w with
     | Years l -> (match results later with Years more -> nth_score_def l t; let s = { state = a; resistance = gone; resilience = gone; hold = b; again = c } in together_def s | _ -> ())
     | _ -> ()))

(* The year of a state and classes that do not go together. *)
let[@def] apart_at (w : int list) (t : int) = not (together { state = value w (3 * t - 2); resistance = 0; resilience = 0; hold = value w (3 * t - 1); again = value w (3 * t) })

let rec (unfit_at @ total) (w : int list) (n : {n : long | has_length w (3 * n) && results w === Unfit}) : {t : int | 1 <= t && t <= n && apart_at w t} =
  ghost_ (results_def w; has_length_def w (3 * n));
  match w with
  | a :: b :: c :: later ->
    ghost_ (has_length_def (b :: c :: later) (3 * n - 1); has_length_def (c :: later) (3 * n - 2); fits_def a b c; gone_is ());
    if not (fits a b c) then begin
      ghost_ (apart_at_def w 1; value_def w 1; value_def w 2; value_def w 3; value_def (b :: c :: later) 1; value_def (b :: c :: later) 2; value_def (c :: later) 1; value_def (b::c::later) 1;
        together_def { state = a; resistance = 0; resilience = 0; hold = b; again = c });
      1
    end else begin
      let t = unfit_at later (n - 1) in
      ghost_ (let i = 3 * (t + 1) in
        apart_at_def w (t + 1); apart_at_def later t;
        value_def w (i - 2); value_def (b :: c :: later) (i - 3); value_def (c :: later) (i - 4);
        value_def w (i - 1); value_def (b :: c :: later) (i - 2); value_def (c :: later) (i - 3);
        value_def w i; value_def (b :: c :: later) (i - 1); value_def (c :: later) (i - 2));
      t + 1
    end
  | _ -> 1

(* A pixel that is read and has no fault has scores that go together, for its years and no other. *)
let (scores_together @ total) (p : ready) (t : year_of) :
    {u : unit | match nth_score (scores_of p) t with Some s -> t <= p.last && together s | None -> p.last < t} = ghost_ (
  gone_is (); ranges p; same_scores p; answer_def p; woods_def p; term_def p; norm_def p; scores_from_def p 1; scores_at p 1 t;
  if t <= p.last then begin score_is p t; let s = score_of p t in score_says_def p t s; all_missing_def s; together_def s;
    figures_say_def (value p.green t) (value p.green (t + 1)) (usual_years p p.start) (usual_sum p p.start) s end else ())

let (accepted_is @ total) (sheds : int) (last : {n : int | 1 <= n && n <= 60}) (w : int list option) (t : int) :
    {u : unit | match cell_of sheds last w with Cell c -> accepted sheds last w c t | Wrong _ -> true} = ghost_ (
  cell_of_def sheds last w;
  match w, cell_of sheds last w with
  | Some (_ :: _ :: rest), Cell c ->
    accepted_def sheds last w c t; found_in_def rest;
    let y = if 1 <= t && t <= last then t else 1 in
    (match rest with
     | 1 :: words ->
       pixel_was words;
       (match read_pixel words with
        | Some p -> is_pixel_line_def rest last p c.found; same_scores p; if fault p = 0 then begin pixel_sizes_def p; scores_together p y end else ()
        | None -> ())
     | 0 :: n :: more ->
       is_result_line_def rest last c.found t; results_are more n y; value_def rest 1; value_def rest 2; value_def (n :: more) 1; has_length_def rest (2 + 3 * last); has_length_def (n :: more) (1 + 3 * last);
       let i = 3 * y in
       value_def rest i; value_def (n :: more) (i - 1); value_def rest (i + 1); value_def (n :: more) i; value_def rest (i + 2); value_def (n :: more) (i + 1)
     | _ -> ())
  | _ -> ())

let (refused_is @ total) (sheds : int) (last : int) (w : {w : int list option | match cell_of sheds last w with Cell _ -> false | Wrong _ -> true}) (p : pixel) :
    {t : int | match cell_of sheds last w with Cell _ -> false | Wrong why -> line_wrong sheds last w why t p} =
  ghost_ (cell_of_def sheds last w);
  match w with
  | Some (shed :: area :: rest) ->
    ghost_ (found_in_def rest);
    let t = (match rest with
      | 1 :: words ->
        ghost_ (pixel_was words; pixel_sizes_def p; if pixel_sizes p then pixel_back p else ());
        (match read_pixel words with Some q -> if fault q <> 0 then pixel_reason q else 1 | None -> 1)
      | 0 :: n :: more -> if 0 <= n && n <= 1000 && has_length more (3 * n) then (match results more with Unfit -> unfit_at more n | _ -> begin ghost_ (results_are more n 1); 1 end) else 1
      | _ -> 1) in
    ghost_ (match cell_of sheds last w with
      | Wrong why -> line_wrong_def sheds last w why t p; (match rest with 0 :: _ :: more -> apart_at_def more t | 1 :: words -> (match read_pixel words with Some q -> fault_range q | None -> ()) | _ -> ())
      | Cell _ -> ());
    t
  | _ -> ghost_ (match cell_of sheds last w with Wrong why -> line_wrong_def sheds last w why 1 p | Cell _ -> ()); 1

(* None of the reasons whose turn comes before that of the reason that is named holds. *)
let (first_wrong @ total) (sheds : int) (last : {n : int | 1 <= n && n <= 60}) (w : int list option) (other : int) (t : int) (p : pixel) :
    {u : unit | match cell_of sheds last w with Cell _ -> true | Wrong why -> turn why <= turn other || not (line_wrong sheds last w other t p)} = ghost_ (
  cell_of_def sheds last w; line_wrong_def sheds last w other t p; turn_def other; (match cell_of sheds last w with Wrong why -> turn_def why | Cell _ -> ());
  match w with
  | Some (_ :: _ :: rest) ->
    found_in_def rest;
    (match rest with
     | 1 :: words -> pixel_was words; (match read_pixel words with
         | Some q -> fault_range q; if fault q = 0 || other < fault q then pixel_first q other t else ()
         | None -> ())
     | 0 :: n :: more ->
       if 0 <= n && n <= 1000 && has_length more (3 * n) then begin
         let y = if 1 <= t && t <= n then t else 1 in
         results_are more n y;
         match results more with
         | Years l -> (match nth_score l y with Some s -> together_def s;
             together_def { state = value more (3 * t - 2); resistance = 0; resilience = 0; hold = value more (3 * t - 1); again = value more (3 * t) } | None -> ())
         | _ -> ()
       end else ()
     | _ -> ())
  | _ -> ())

(* An accepted line has nothing wrong. *)
let (nothing_wrong @ total) (sheds : int) (last : {n : int | 1 <= n && n <= 60}) (w : {w : int list option | match cell_of sheds last w with Cell _ -> true | Wrong _ -> false}) (why : int) (t : int) (p : pixel) :
    {u : unit | not (line_wrong sheds last w why t p)} = ghost_ (
  cell_of_def sheds last w; line_wrong_def sheds last w why t p;
  match w with
  | Some (_ :: _ :: rest) ->
    found_in_def rest;
    (match rest with
     | 1 :: words -> pixel_was words; (match read_pixel words with Some q -> pixel_first q why t | None -> ())
     | 0 :: n :: more -> results_are more n (if 1 <= t && t <= n then t else 1); (match results more with
         | Years l -> (match nth_score l (if 1 <= t && t <= n then t else 1) with Some s -> together_def s;
             together_def { state = value more (3 * t - 2); resistance = 0; resilience = 0; hold = value more (3 * t - 1); again = value more (3 * t) } | None -> ()) | _ -> ())
     | _ -> ())
  | _ -> ())

(* {1 All lines} *)

type lines = int list option list
let[@def] rec many (l : lines) (n : int) = match l with [] -> n = 0 | _ :: later -> 0 < n && many later (n - 1)
let[@def] rec nth_line (l : lines) (i : int) : int list option option = match l with [] -> None | w :: later -> if i <= 0 then Some w else nth_line later (i - 1)
let[@def] rec nth_cell (l : cell list) (i : int) : cell option = match l with [] -> None | c :: later -> if i <= 0 then Some c else nth_cell later (i - 1)
(* The first [i] lines. *)
let[@def] rec above (l : lines) (i : int) : lines = match l with [] -> [] | w :: later -> if i <= 0 then [] else w :: above later (i - 1)

type amount = {n : int | 0 <= n && n <= 1_000_000_000_000_000}
type start = {b : Bigint.t | Bigint.( <= ) 0Z b && Bigint.( <= ) b 1_000_000_000_000_000_000Z}

(* When all lines are accepted, line [i] of them is pixel [i], and there is no other. All areas together are within the limit. *)
let rec (cells_told @ total) (sheds : int) (last : {n : int | 1 <= n && n <= 60}) (l : lines) (n : {n : amount | many l n}) (line : int) (before : start) (i : amount) (t : year) :
    {u : unit | match cells sheds last l line before with
      | Bad _ -> true
      | Cells c -> (match nth_line l i, nth_cell c i with Some w, Some c -> cell_of sheds last w === Cell c | None, None -> true | _ -> false)
          && positive c && Bigint.( <= ) (Bigint.add before (Areas.whole c)) 1_000_000_000_000_000_000Z && (last < t || all_together c t)} = ghost_ (
  cells_def sheds last l line before; many_def l n; nth_line_def l i;
  match l with
  | [] -> nth_cell_def [] i; positive_def []; Areas.whole_def []; all_together_def [] t
  | w :: later ->
    match cell_of sheds last w with
    | Wrong _ -> ()
    | Cell c ->
      accepted_is sheds last w t; accepted_def sheds last w c t;
      let all = Bigint.add before (Bigint.of_int c.area) in
      if Bigint.( < ) 1_000_000_000_000_000_000Z all then () else begin
        cells_told sheds last later (n - 1) (line + 1) all (if i = 0 then 0 else i - 1) t;
        match cells sheds last later (line + 1) all with
        | Bad _ -> ()
        | Cells more -> nth_cell_def (c :: more) i; positive_def (c :: more); Areas.whole_def (c :: more); all_together_def (c :: more) t
      end)

(* When a line is refused, all above it are accepted, and it has the fault that is named, or with it the areas are above the limit. *)
let rec (bad_told @ total) (sheds : int) (last : {n : int | 1 <= n && n <= 60}) (l : lines) (n : {n : amount | many l n}) (line : {k : int | 1 <= k && k <= 2_000_000_000_000_000 - n}) (before : start) :
    {u : unit | match cells sheds last l line before with
      | Cells _ -> true
      | Bad (at, why) -> line <= at && at < line + n
          && (match nth_line l (at - line), cells sheds last (above l (at - line)) line before with
              | Some w, Cells c -> (match cell_of sheds last w with
                  | Wrong y -> why = y
                  | Cell d -> why = 24 && Bigint.( < ) 1_000_000_000_000_000_000Z (Bigint.add before (Bigint.add (Areas.whole c) (Bigint.of_int d.area))))
              | _ -> false)} = ghost_ (
  cells_def sheds last l line before; many_def l n; nth_line_def l 0; above_def l 0; cells_def sheds last [] line before; Areas.whole_def [];
  match l with
  | [] -> ()
  | w :: later ->
    match cell_of sheds last w with
    | Wrong _ -> ()
    | Cell c ->
      accepted_is sheds last w 1; accepted_def sheds last w c 1;
      let all = Bigint.add before (Bigint.of_int c.area) in
      if Bigint.( < ) 1_000_000_000_000_000_000Z all then () else begin
        bad_told sheds last later (n - 1) (line + 1) all;
        match cells sheds last later (line + 1) all with
        | Cells _ -> ()
        | Bad (at, _) ->
          let i = at - line in nth_line_def l i; above_def l i; cells_def sheds last (w :: above later (i - 1)) line before;
          (match cells sheds last (above later (i - 1)) (line + 1) all with Cells more -> Areas.whole_def (c :: more) | Bad _ -> ())
      end)

(* The areas of the first [n] lines: the second number of each. *)
let[@def] rec land_above (l : lines) (n : int) (sum : Bigint.t) : Bigint.t =
  match l with [] -> sum | w :: later -> if n <= 0 then sum else land_above later (n - 1) (match w with Some w -> Bigint.add sum (Bigint.of_int (value w 2)) | None -> sum)

let rec (land_above_is @ total) (sheds : int) (last : {n : int | 1 <= n && n <= 60}) (l : lines) (n : {n : amount | many l n}) (line : int) (before : start) (i : amount) :
    {u : unit | match cells sheds last (above l i) line before with Bad _ -> true | Cells c -> land_above l i before = Bigint.add before (Areas.whole c)} = ghost_ (
  let some = above l i in
  above_def l i; land_above_def l i before; cells_def sheds last some line before; many_def l n; Areas.whole_def [];
  match l with
  | [] -> ()
  | w :: later ->
    if i = 0 then () else
    match cell_of sheds last w with
    | Wrong _ -> ()
    | Cell c ->
      accepted_is sheds last w 1; accepted_def sheds last w c 1; (match w with Some w -> value_def w 1; value_def w 2; (match w with _ :: r -> value_def r 1 | [] -> ()) | None -> ());
      let all = Bigint.add before (Bigint.of_int c.area) in
      if Bigint.( < ) 1_000_000_000_000_000_000Z all then () else begin
        land_above_is sheds last later (n - 1) (line + 1) all (i - 1);
        match cells sheds last (above later (i - 1)) (line + 1) all with Bad _ -> () | Cells more -> Areas.whole_def (c :: more)
      end)

(* With one line more. *)
let rec (land_next @ total) (l : lines) (i : amount) (sum : Bigint.t) :
    {u : unit | land_above l (i + 1) sum = (match nth_line l i with Some (Some w) -> Bigint.add (land_above l i sum) (Bigint.of_int (value w 2)) | _ -> land_above l i sum)} =
  land_above_def l i sum; land_above_def l (i + 1) sum; nth_line_def l i;
  match l with
  | [] -> ()
  | w :: later -> let next = (match w with Some w -> Bigint.add sum (Bigint.of_int (value w 2)) | None -> sum) in land_above_def later 0 next; if i = 0 then () else land_next later (i - 1) next

(* Reason 24 is no reason of a line alone. *)
let (why_range @ total) (sheds : int) (last : int) (w : int list option) : {u : unit | match cell_of sheds last w with Wrong y -> y <> 24 | Cell _ -> true} = ghost_ (
  cell_of_def sheds last w; match w with Some (_ :: _ :: rest) -> found_in_def rest; (match rest with 1 :: words -> (match read_pixel words with Some p -> fault_range p | None -> ()) | _ -> ()) | _ -> ())

let rec (above_all @ total) (l : lines) (n : {n : amount | many l n}) : {u : unit | above l n === l} = above_def l n; many_def l n; match l with [] -> () | _ :: later -> above_all later (n - 1)
let rec (above_nth @ total) (l : lines) (n : amount) (i : {i : amount | i < n}) : {u : unit | nth_line (above l n) i === nth_line l i} =
  above_def l n; nth_line_def l i; nth_line_def (above l n) i; match l with [] -> () | _ :: later -> if i = 0 then () else above_nth later (n - 1) (i - 1)
let rec (above_many @ total) (l : lines) (n : {n : amount | many l n}) (i : {i : amount | i <= n}) : {u : unit | many (above l i) i} =
  above_def l i; many_def l n; many_def (above l i) i; match l with [] -> () | _ :: later -> if i = 0 then () else above_many later (n - 1) (i - 1)

let rec (is_there @ total) (l : lines) (n : {n : amount | many l n}) (i : {i : amount | i < n}) : {u : unit | match nth_line l i with Some _ -> true | None -> false} =
  many_def l n; nth_line_def l i; match l with [] -> () | _ :: later -> if i = 0 then () else is_there later (n - 1) (i - 1)

(* {1 The output}  For each watershed, from 1 on, a line for each year, from 1 on, of 16 numbers. *)

let[@def] rec years_of (l : cell list) (k : int) (last : int) (t : int) : Digits.text = if 1 <= t && t <= last && last <= 60 then append (joined (row l k t)) (years_of l k last (t + 1)) else []
[@@decreases let t : int = t in let n : int = last in if 1 <= t && t <= n && n <= 60 then n - t + 1 else 0]
let[@def] rec sheds_of (l : cell list) (sheds : int) (last : int) (k : int) : Digits.text = if 1 <= k && k <= sheds && sheds <= 1_000_000 then append (years_of l k last 1) (sheds_of l sheds last (k + 1)) else []
[@@decreases let k : int = k in let n : int = sheds in if 1 <= k && k <= n && n <= 1_000_000 then n - k + 1 else 0]

let rec (append_twice @ total) (a : int list) (b : int list) (c : int list) : {u : unit | append (append a b) c === append a (append b c)} =
  append_def a b; append_def a (append b c); append_def (append a b) c; match a with [] -> () | _ :: later -> append_twice later b c

let rec (rows_told @ total) (l : cell list) (sheds : {n : int | 1 <= n && n <= 1_000_000}) (last : {n : int | 1 <= n && n <= 60}) (k : {k : int | 1 <= k && k <= sheds + 1}) (t : {t : int | 1 <= t && t <= last + 1}) :
    {u : unit | rows l sheds last k t === (if k <= sheds then append (years_of l k last t) (sheds_of l sheds last (k + 1)) else [])} = ghost_ (
  rows_def l sheds last k t; years_of_def l k last t; append_def [] (sheds_of l sheds last (k + 1));
  if k <= sheds then
    if t <= last then begin rows_told l sheds last k (t + 1); append_twice (joined (row l k t)) (years_of l k last (t + 1)) (sheds_of l sheds last (k + 1)) end
    else begin rows_told l sheds last (k + 1) 1; sheds_of_def l sheds last (k + 1) end
  else ())
[@@decreases (let k : int = k in let n : int = sheds in n - k + 1), (let t : int = t in let n : int = last in n - t + 1)]

(* The numbers of a line of the output. *)
let[@def] row_says (l : cell list) (k : int) (t : int) (j : int) (w : int list) = value w 1 = k && value w 2 = t && has_length w 16 && figure_says l k t j (value w (2 + j))

let rec (figures_at @ total) (l : cell list) (k : int) (t : int) (from : {f : int | 1 <= f && f <= 15}) (j : {j : int | from <= j && j <= 15}) :
    {u : unit | has_length (figures l k t from) (15 - from) && (j = 15 || value (figures l k t from) (j - from + 1) = figure l k t j)} = ghost_ (
  let f = figures l k t from in figures_def l k t from; has_length_def f (15 - from); value_def f (j - from + 1);
  if from = 15 then () else if j = from then figures_at l k t (from + 1) 15 else figures_at l k t (from + 1) j)
[@@decreases let f : int = from in 15 - f]

let (row_told @ total) (l : {l : cell list | positive l && Bigint.( <= ) (Areas.whole l) 1_000_000_000_000_000_000Z}) (k : int) (t : year) (j : column) : {u : unit | row_says l k t j (row l k t)} = ghost_ (
  let w = row l k t in let f = figures l k t 1 in
  row_def l k t; row_says_def l k t j w; figures_at l k t 1 j; figure_told l k t j;
  value_def w 1; value_def w 2; value_def (t :: f) 1; value_def w (2 + j); value_def (t :: f) (1 + j); has_length_def w 16; has_length_def (t :: f) 15)
