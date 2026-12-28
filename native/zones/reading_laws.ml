(* What is read from an input file is what was meant. An input is said here in the words of README.md, with the lines that stand for
   it, and the reading of these lines has to give its values. And whatever is read is such an input: a file that is unreadable is
   none of them, and a file that is none of them is unreadable. Nothing here is taken from format_.ml but the reading itself. *)
open Bigint
open Decimal
open Decimal_laws
open Words
open Format_

(* {1 The value of a position}  Of a text of the form in decimal_laws.ml: a whole number times a power of 10. *)

let[@def] size_of (p : parts) = signs p.sign (number p.front * ten (long p.back) + number p.back)
let[@def] power_is (p : parts) = power_of p.power_ - long p.back
let[@def] fair (p : parts) = well p && -400Z <= power_is p && power_is p <= 400Z
(* [x] / [u] is exactly the value of [p]. *)
let[@def] is_value (u : t) (x : t) (p : parts) = let k = power_is p in if k < 0Z then x * ten (~-k) = size_of p * u else x = size_of p * ten k * u
let[@def] read_as (p : parts) : decimal = { size = size_of p; power = power_is p }

let rec (ten_adds @ total) (a : {a : t | 0Z <= a}) (b : {b : t | 0Z <= b}) : {u : unit | ten (a + b) = ten a * ten b && 0Z < ten a} =
  ghost_ (ten_def a; ten_def (a + b); if a = 0Z then () else ten_adds (a - 1Z) b)
[@@decreases if a < 0Z then 0Z else a]
let (position_is @ total) (p : {p : parts | fair p}) : {u : unit | position (text_of p) === Some (read_as p)} =
  ghost_ (fair_def p; value_is p; position_def (text_of p); read_as_def p; size_of_def p; power_is_def p)
let (over_is @ total) (p : parts) (k : {k : t | 0Z <= k && places (read_as p) <= k}) : {u : unit | is_value (ten k) (over k (read_as p)) p && 0Z < ten k} =
  ghost_ (let d = read_as p in read_as_def p; places_def d; over_def k d; is_value_def (ten k) (over k d) p; let e = power_is p in let s = size_of p in ten_adds k 0Z;
    if e < 0Z then begin ten_adds (e + k) (~-e); let _ : {u : unit | s * ten (e + k) * ten (~-e) = s * (ten (e + k) * ten (~-e))} = () in () end
    else begin ten_adds e k; let _ : {u : unit | s * (ten e * ten k) = s * ten e * ten k} = () in () end)
let (places_above @ total) (d : decimal) : {u : unit | 0Z <= places d} = ghost_ (places_def d)
let (count_read @ total) (n : {n : numeral | numeral_well n}) : {u : unit | whole (numeral_text n) === Some (numeral n) && count_of (numeral_text n) === (if 0Z <= numeral n then Some (numeral n) else None)} =
  ghost_ (numeral_read n; count_of_def (numeral_text n))
let (position_form @ total) (l : {l : text | match position l with Some _ -> true | None -> false}) : {p : parts | fair p && text_of p === l} @ ghost =
  ghost_ (position_def l; let p = form l in value_is p; fair_def p; power_is_def p; p)

(* {1 Lines}  A file is lines, each with a line feed behind it or with a return and a line feed. The last one may also stand
   without a line feed. *)

type ended = { line : text; return : bool }
type file = { ended : ended list; last : ended option }
let[@def] closed (e : ended) (rest : text) : text = join e.line (if e.return then 13 :: rest else rest)
let[@def] rec closed_all (l : ended list) (rest : text) : text = match l with [] -> rest | e :: more -> closed e (10 :: closed_all more rest)
let[@def] file_text (f : file) : text = closed_all f.ended (match f.last with None -> [] | Some e -> closed e [])
let[@def] rec lines_then (l : ended list) (rest : lines) : lines = match l with [] -> rest | e :: more -> e.line :: lines_then more rest
let[@def] file_lines (f : file) : lines = lines_then f.ended (match f.last with None -> [] | Some e -> [ e.line ])

(* No line has a line feed in it. One that ends with a return of its own has to have another one behind it. A last line without a
   line feed is not empty. *)
let[@def] rec feedless (l : text) = match l with [] -> true | c :: rest -> not (Stdlib.( = ) c 10) && feedless rest
let[@def] returned (l : text) = match l with 13 :: _ -> true | _ -> false
let[@def] ended_right (e : ended) = feedless e.line && (e.return || not (returned (backwards e.line [])))
let[@def] rec all_ended (l : ended list) = match l with [] -> true | e :: rest -> ended_right e && all_ended rest
let[@def] file_right (f : file) = all_ended f.ended && (match f.last with None -> true | Some e -> ended_right e && (e.return || (match e.line with [] -> false | _ -> true)))

let rec (turned @ total) (l : text) (onto : text) : {u : unit | backwards (backwards l onto) [] === backwards onto l} =
  ghost_ (backwards_def l onto; backwards_def onto l; match l with [] -> () | c :: rest -> turned rest (c :: onto); backwards_def (c :: onto) rest)
let rec (join_twice @ total) (a : text) (b : text) (c : text) : {u : unit | join (join a b) c === join a (join b c)} =
  ghost_ (join_def a b; join_def (join a b) c; join_def a (join b c); match a with [] -> () | _ :: rest -> join_twice rest b c)
let rec (backwards_joins @ total) (l : text) (onto : text) : {u : unit | backwards l onto === join (backwards l []) onto} =
  ghost_ (backwards_def l onto; backwards_def l []; join_def [] onto; match l with [] -> () | c :: rest ->
    backwards_joins rest (c :: onto); backwards_joins rest [ c ]; join_twice (backwards rest []) [ c ] onto; join_def [ c ] onto; join_def [] onto)
let rec (feedless_back @ total) (l : text) (onto : text) : {u : unit | Stdlib.( = ) (feedless (backwards l onto)) (feedless l && feedless onto)} =
  ghost_ (backwards_def l onto; feedless_def l; feedless_def onto; match l with [] -> () | c :: rest -> feedless_back rest (c :: onto); feedless_def (c :: onto))
let rec (over_line @ total) (x : {x : text | feedless x}) (back : text) (rest : text) : {u : unit | split (join x rest) back === split rest (backwards x back)} =
  ghost_ (feedless_def x; join_def x rest; backwards_def x back; split_def (join x rest) back; match x with [] -> () | c :: more -> over_line more (c :: back) rest)
(* What stands in front of a line feed, or of the end, is taken for the line that was written. *)
let (one_line @ total) (e : {e : ended | ended_right e}) (rest : text) :
    {u : unit | split (closed e (10 :: rest)) [] === e.line :: split rest [] && split (closed e []) [] === (if e.return || (match e.line with [] -> false | _ -> true) then [ e.line ] else [])} =
  ghost_ (ended_right_def e; let x = e.line in let b = backwards x [] in returned_def b; turned x []; backwards_def [] x; line_of_def b; line_of_def (13 :: b); backwards_def [] []; turned b []; backwards_def [] b;
    let one (tail : text) : {u : unit | split (closed e tail) [] === split tail (if e.return then 13 :: b else b)} =
      closed_def e tail; over_line x [] (if e.return then 13 :: tail else tail); split_def (13 :: tail) b in
    one (10 :: rest); one []; split_def (10 :: rest) b; split_def (10 :: rest) (13 :: b); split_def [] b; split_def [] (13 :: b))
let rec (lines_ended @ total) (l : {l : ended list | all_ended l}) (rest : text) : {u : unit | split (closed_all l rest) [] === lines_then l (split rest [])} =
  ghost_ (all_ended_def l; closed_all_def l rest; lines_then_def l (split rest []); match l with [] -> () | e :: more -> lines_ended more rest; one_line e (closed_all more rest))
let (lines_back @ total) (f : {f : file | file_right f}) : {u : unit | split (file_text f) [] === file_lines f} =
  ghost_ (file_right_def f; file_text_def f; file_lines_def f; lines_ended f.ended (match f.last with None -> [] | Some e -> closed e []); split_def [] []; match f.last with None -> () | Some e -> one_line e [])
(* Every text is such a file. *)
let (line_form @ total) (back : {b : text | feedless b}) (rest : text) : {e : ended | ended_right e && e.line === line_of back && closed e rest === backwards back rest && (e.return || not (e.line === []) || back === [])} @ ghost =
  ghost_ (line_of_def back; feedless_def back; returned_def back; backwards_def [] [];
    let e = (match back with 13 :: more -> { line = backwards more []; return = true } | _ -> { line = backwards back []; return = false }) in
    let b = (match back with 13 :: more -> more | _ -> back) in
    feedless_back b []; feedless_def []; turned b []; backwards_def [] b; ended_right_def e; closed_def e rest; backwards_def back rest; backwards_joins b (if e.return then 13 :: rest else rest); e)
let rec (file_form @ total) (l : text) (back : {b : text | feedless b}) : {f : file | file_right f && file_text f === backwards back l && file_lines f === split l back} @ ghost =
  ghost_ (split_def l back; all_ended_def [];
    match l with
    | [] ->
      let f = (match back with [] -> { ended = []; last = None } | _ -> { ended = []; last = Some (line_form back []) }) in
      backwards_def back []; file_right_def f; file_text_def f; file_lines_def f; closed_all_def [] (match f.last with None -> [] | Some e -> closed e []); lines_then_def [] (match f.last with None -> [] | Some e -> [ e.line ]); f
    | c :: rest ->
      if Stdlib.( = ) c 10 then begin
        feedless_def []; let g = file_form rest [] in let e = line_form back l in let f = { ended = e :: g.ended; last = g.last } in
        backwards_def [] rest; file_right_def f; file_right_def g; all_ended_def f.ended; file_text_def f; file_text_def g; file_lines_def f; file_lines_def g;
        closed_all_def f.ended (match f.last with None -> [] | Some e -> closed e []); lines_then_def f.ended (match f.last with None -> [] | Some e -> [ e.line ]); f end
      else begin feedless_def (c :: back); backwards_def (c :: back) rest; file_form rest (c :: back) end)

(* Neither a line feed nor a return: such lines may be written with any ending. *)
let[@def] rec clean (l : text) = match l with [] -> true | c :: rest -> not (Stdlib.( = ) c 10) && not (Stdlib.( = ) c 13) && clean rest
let[@def] rec all_clean (l : lines) = match l with [] -> true | x :: rest -> clean x && all_clean rest
let[@def] rec with_ending (returns : bool) (l : lines) : ended list = match l with [] -> [] | x :: rest -> { line = x; return = returns } :: with_ending returns rest
let rec (clean_back @ total) (l : text) (onto : text) : {u : unit | Stdlib.( = ) (clean (backwards l onto)) (clean l && clean onto) && (not (clean l) || feedless l)} =
  ghost_ (backwards_def l onto; clean_def l; clean_def onto; feedless_def l; match l with [] -> () | c :: rest -> clean_back rest (c :: onto); clean_def (c :: onto))
let rec (written_file @ total) (returns : bool) (l : {l : lines | all_clean l}) :
    {u : unit | let f = { ended = with_ending returns l; last = None } in file_right f && file_lines f === l} =
  ghost_ (all_clean_def l; with_ending_def returns l; let e = with_ending returns l in let f = { ended = e; last = None } in file_right_def f; file_lines_def f; all_ended_def e; lines_then_def e [];
    match l with
    | [] -> ()
    | x :: rest -> written_file returns rest; let g = { ended = with_ending returns rest; last = None } in file_right_def g; file_lines_def g;
      clean_back x []; clean_def []; clean_def (backwards x []); returned_def (backwards x []); ended_right_def { line = x; return = returns })

let rec (uncut_clean @ total) (w : {w : text | Print_laws.no_cut w}) : {u : unit | clean w} = ghost_ (Print_laws.no_cut_def w; clean_def w; match w with [] -> () | _ :: rest -> uncut_clean rest)
let rec (join_clean @ total) (l : {l : text | all_digits l}) (rest : text) : {u : unit | Stdlib.( = ) (clean (join l rest)) (clean rest)} =
  ghost_ (all_digits_def l; join_def l rest; clean_def (join l rest); match l with [] -> () | _ :: more -> join_clean more rest)
let (sign_clean @ total) (s : sign) (l : text) : {u : unit | Stdlib.( = ) (clean (put_sign s l)) (clean l)} = ghost_ (put_sign_def s l; clean_def (45 :: l); clean_def (43 :: l))
let (numeral_clean @ total) (n : {n : numeral | numeral_well n}) : {u : unit | clean (numeral_text n)} =
  ghost_ (numeral_well_def n; numeral_text_def n; clean_def []; join_nothing n.figures; join_clean n.figures []; sign_clean n.mark n.figures)
let (text_clean @ total) (p : {p : parts | fair p}) : {u : unit | clean (text_of p)} =
  ghost_ (fair_def p; well_def p; text_of_def p; power_well_def p.power_; power_text_def p.power_; clean_def [];
    (match p.power_ with No_power -> () | Power (e, s, k) -> join_nothing k; join_clean k []; sign_clean s k; clean_def (e :: put_sign s k));
    let tail = power_text p.power_ in join_clean p.back tail; let rest = if p.point then 46 :: join p.back tail else tail in clean_def (46 :: join p.back tail); join_clean p.front rest; sign_clean p.sign (join p.front rest))

(* {1 The words} *)

let rec (same_is @ total) (a : text) (b : text) : {u : unit | Stdlib.( = ) (same a b) (a === b)} = ghost_ (same_def a b; match a, b with _ :: a, _ :: b -> same_is a b | _ -> ())

let[@def] round_word (r : Zone_spec.round) : text = match r with Zone_spec.No_round -> w_none () | Zone_spec.Second -> w_second () | Zone_spec.Whole -> w_whole ()
let[@def] prefer_word (r : Outline_spec.prefer) : text = match r with Outline_spec.Stored -> w_stored () | Outline_spec.Shape -> w_shape ()
let[@def] partly_word (r : Window_spec.partly) : text = match r with Window_spec.Accept -> w_accept () | Window_spec.Whole -> w_whole () | Window_spec.Refuse -> w_refuse ()
let[@def] years_word (r : Maps_spec.years) : text = match r with Maps_spec.All -> w_all () | Maps_spec.But_last -> w_but_last ()
let[@def] gap_word (r : Maps_spec.gap) : text = match r with Maps_spec.Ignore -> w_ignore () | Maps_spec.Strict -> w_strict ()
(* 8 or 4, however it is spelled. *)
let[@def] join_right (r : Walk_spec.join) (n : numeral) = numeral_well n && numeral n = (match r with Walk_spec.Corner -> 8Z | Walk_spec.Side -> 4Z)
let (round_read @ total) (r : Zone_spec.round) : {u : unit | round_of (round_word r) === Some r && clean (round_word r)} =
  ghost_ (let w = round_word r in round_word_def r; round_of_def w; same_is w (w_none ()); same_is w (w_second ()); same_is w (w_whole ()); w_none_def (); w_second_def (); w_whole_def (); Print_laws.input_words (); uncut_clean w)
let (prefer_read @ total) (r : Outline_spec.prefer) : {u : unit | prefer_of (prefer_word r) === Some r && clean (prefer_word r)} =
  ghost_ (let w = prefer_word r in prefer_word_def r; prefer_of_def w; same_is w (w_stored ()); same_is w (w_shape ()); w_stored_def (); w_shape_def (); Print_laws.input_words (); uncut_clean w)
let (partly_read @ total) (r : Window_spec.partly) : {u : unit | partly_of (partly_word r) === Some r && clean (partly_word r)} =
  ghost_ (let w = partly_word r in partly_word_def r; partly_of_def w; same_is w (w_accept ()); same_is w (w_whole ()); same_is w (w_refuse ()); w_accept_def (); w_whole_def (); w_refuse_def (); Print_laws.input_words (); uncut_clean w)
let (years_read @ total) (r : Maps_spec.years) : {u : unit | years_of (years_word r) === Some r && clean (years_word r)} =
  ghost_ (let w = years_word r in years_word_def r; years_of_def w; same_is w (w_all ()); same_is w (w_but_last ()); w_all_def (); w_but_last_def (); Print_laws.input_words (); uncut_clean w)
let (gap_read @ total) (r : Maps_spec.gap) : {u : unit | gap_of (gap_word r) === Some r && clean (gap_word r)} =
  ghost_ (let w = gap_word r in gap_word_def r; gap_of_def w; same_is w (w_ignore ()); same_is w (w_strict ()); w_ignore_def (); w_strict_def (); Print_laws.input_words (); uncut_clean w)
let (join_read @ total) (r : Walk_spec.join) (n : {n : numeral | join_right r n}) : {u : unit | join_of (numeral_text n) === Some r && clean (numeral_text n)} =
  ghost_ (join_right_def r n; join_of_def (numeral_text n); numeral_read n; numeral_clean n)
(* And only these words are read. *)
let (choices_told @ total) (l : text) :
    {u : unit | (match round_of l with Some r -> l === round_word r | None -> true) && (match prefer_of l with Some r -> l === prefer_word r | None -> true) && (match partly_of l with Some r -> l === partly_word r | None -> true)
      && (match years_of l with Some r -> l === years_word r | None -> true) && (match gap_of l with Some r -> l === gap_word r | None -> true)} =
  ghost_ (round_of_def l; prefer_of_def l; partly_of_def l; years_of_def l; gap_of_def l;
    round_word_def Zone_spec.No_round; round_word_def Zone_spec.Second; round_word_def Zone_spec.Whole; prefer_word_def Outline_spec.Stored; prefer_word_def Outline_spec.Shape;
    partly_word_def Window_spec.Accept; partly_word_def Window_spec.Whole; partly_word_def Window_spec.Refuse; years_word_def Maps_spec.All; years_word_def Maps_spec.But_last; gap_word_def Maps_spec.Ignore; gap_word_def Maps_spec.Strict;
    same_is l (w_none ()); same_is l (w_second ()); same_is l (w_whole ()); same_is l (w_stored ()); same_is l (w_shape ()); same_is l (w_accept ()); same_is l (w_refuse ()); same_is l (w_all ()); same_is l (w_but_last ()); same_is l (w_ignore ()); same_is l (w_strict ()))
let (join_form @ total) (l : {l : text | match join_of l with Some _ -> true | None -> false}) : {n : numeral | numeral_text n === l && (match join_of l with Some r -> join_right r n | None -> false)} @ ghost =
  ghost_ (join_of_def l; let n = whole_form l in join_right_def Walk_spec.Corner n; join_right_def Walk_spec.Side n; n)

(* {1 Corners, rings and parts} *)

type spot = { east : parts; north : parts }
(* Each count is written before what it counts. *)
type told_ring = { corners_given : numeral; spots : spot list }
type told_part = { rings_given : numeral; told_rings : told_ring list }
type told_shape = { parts_given : numeral; told_parts : told_part list }
let[@def] rec spots_in (l : spot list) : t = match l with [] -> 0Z | _ :: rest -> 1Z + spots_in rest
let[@def] rec rings_in (l : told_ring list) : t = match l with [] -> 0Z | _ :: rest -> 1Z + rings_in rest
let[@def] rec parts_in (l : told_part list) : t = match l with [] -> 0Z | _ :: rest -> 1Z + parts_in rest
let[@def] is_count (n : numeral) (k : t) = numeral_well n && numeral n = k
let[@def] rec fair_spots (l : spot list) = match l with [] -> true | p :: rest -> fair p.east && fair p.north && fair_spots rest
let[@def] rec fair_rings (l : told_ring list) = match l with [] -> true | r :: rest -> is_count r.corners_given (spots_in r.spots) && fair_spots r.spots && fair_rings rest
let[@def] rec fair_parts (l : told_part list) = match l with [] -> true | p :: rest -> is_count p.rings_given (rings_in p.told_rings) && fair_rings p.told_rings && fair_parts rest
let[@def] fair_shape (s : told_shape) = is_count s.parts_given (parts_in s.told_parts) && fair_parts s.told_parts

(* Their lines, and then [rest]. *)
let[@def] rec spot_lines (l : spot list) (rest : lines) : lines = match l with [] -> rest | p :: more -> text_of p.east :: text_of p.north :: spot_lines more rest
let[@def] rec ring_lines (l : told_ring list) (rest : lines) : lines = match l with [] -> rest | r :: more -> numeral_text r.corners_given :: spot_lines r.spots (ring_lines more rest)
let[@def] rec part_lines (l : told_part list) (rest : lines) : lines = match l with [] -> rest | p :: more -> numeral_text p.rings_given :: ring_lines p.told_rings (part_lines more rest)
let[@def] shape_lines (s : told_shape) (rest : lines) : lines = numeral_text s.parts_given :: part_lines s.told_parts rest

(* The corners over [u] have the values that were written, one by one. *)
let[@def] rec ring_is (u : t) (l : spot list) (r : Outline_spec.ring) =
  match l, r with [], [] -> true | p :: l, q :: r -> is_value u q.x p.east && is_value u q.y p.north && ring_is u l r | _ -> false
let[@def] rec part_is (u : t) (l : told_ring list) (r : Outline_spec.part) = match l, r with [], [] -> true | p :: l, q :: r -> ring_is u p.spots q && part_is u l r | _ -> false
let[@def] rec shape_is (u : t) (l : told_part list) (r : Outline_spec.part list) = match l, r with [], [] -> true | p :: l, q :: r -> part_is u p.told_rings q && shape_is u l r | _ -> false

let[@def] rec points (l : spot list) : point list = match l with [] -> [] | p :: rest -> { px = read_as p.east; py = read_as p.north } :: points rest
let[@def] rec point_rings (l : told_ring list) : point list list = match l with [] -> [] | r :: rest -> points r.spots :: point_rings rest
let[@def] rec point_parts (l : told_part list) : raw = match l with [] -> [] | p :: rest -> point_rings p.told_rings :: point_parts rest

let rec (spots_read @ total) (l : {l : spot list | fair_spots l}) (rest : lines) :
    {u : unit | points_of (spots_in l) (spot_lines l rest) === Some { got = points l; left = rest } && 0Z <= spots_in l && Stdlib.( = ) (all_clean (spot_lines l rest)) (all_clean rest)} =
  ghost_ (spots_in_def l; fair_spots_def l; spot_lines_def l rest; points_def l; points_of_def (spots_in l) (spot_lines l rest);
    match l with
    | [] -> ()
    | p :: more -> spots_read more rest; position_is p.east; position_is p.north; text_clean p.east; text_clean p.north; let later = spot_lines more rest in
      all_clean_def (text_of p.east :: text_of p.north :: later); all_clean_def (text_of p.north :: later))
let rec (rings_read @ total) (l : {l : told_ring list | fair_rings l}) (rest : lines) :
    {u : unit | rings_of (rings_in l) (ring_lines l rest) === Some { rings = point_rings l; after_rings = rest } && 0Z <= rings_in l && Stdlib.( = ) (all_clean (ring_lines l rest)) (all_clean rest)} =
  ghost_ (rings_in_def l; fair_rings_def l; ring_lines_def l rest; point_rings_def l; rings_of_def (rings_in l) (ring_lines l rest);
    match l with
    | [] -> ()
    | r :: more -> rings_read more rest; let later = ring_lines more rest in let n = r.corners_given in is_count_def n (spots_in r.spots); spots_read r.spots later; count_read n; numeral_clean n; all_clean_def (numeral_text n :: spot_lines r.spots later))
let rec (parts_read @ total) (l : {l : told_part list | fair_parts l}) (rest : lines) :
    {u : unit | parts_of (parts_in l) (part_lines l rest) === Some { raw = point_parts l; next = rest } && 0Z <= parts_in l && Stdlib.( = ) (all_clean (part_lines l rest)) (all_clean rest)} =
  ghost_ (parts_in_def l; fair_parts_def l; part_lines_def l rest; point_parts_def l; parts_of_def (parts_in l) (part_lines l rest);
    match l with
    | [] -> ()
    | r :: more -> parts_read more rest; let later = part_lines more rest in let n = r.rings_given in is_count_def n (rings_in r.told_rings); rings_read r.told_rings later; count_read n; numeral_clean n; all_clean_def (numeral_text n :: ring_lines r.told_rings later))

(* The other way: lines of which points, rings or parts are read are the lines of some. *)
let rec (spots_form @ total) (n : {n : t | 0Z <= n}) (l : {l : lines | match points_of n l with Some _ -> true | None -> false}) :
    {s : spot list | fair_spots s && spots_in s = n && (match points_of n l with Some p -> spot_lines s p.left === l | None -> false)} @ ghost =
  ghost_ (points_of_def n l; if n = 0Z then begin fair_spots_def []; spots_in_def []; spot_lines_def [] l; [] end else match l with
    | x :: y :: rest ->
      let east = position_form x in let north = position_form y in let more = spots_form (n - 1Z) rest in let s = { east; north } :: more in
      fair_spots_def s; spots_in_def s; (match points_of n l with Some p -> spot_lines_def s p.left | None -> ()); s
    | _ -> [])
[@@decreases if n < 0Z then 0Z else n]
let (count_form @ total) (l : {l : text | match count_of l with Some _ -> true | None -> false}) : {n : numeral | numeral_well n && numeral_text n === l && 0Z <= numeral n && count_of l === Some (numeral n)} @ ghost =
  ghost_ (count_of_def l; whole_form l)
let rec (rings_form @ total) (n : {n : t | 0Z <= n}) (l : {l : lines | match rings_of n l with Some _ -> true | None -> false}) :
    {s : told_ring list | fair_rings s && rings_in s = n && (match rings_of n l with Some p -> ring_lines s p.after_rings === l | None -> false)} @ ghost =
  ghost_ (rings_of_def n l; if n = 0Z then begin fair_rings_def []; rings_in_def []; ring_lines_def [] l; [] end else match l with
    | [] -> []
    | count :: rest ->
      let c = count_form count in let spots = spots_form (numeral c) rest in
      (match points_of (numeral c) rest with
       | None -> []
       | Some p ->
         let more = rings_form (n - 1Z) p.left in let s = { corners_given = c; spots } :: more in
         is_count_def c (spots_in spots); fair_rings_def s; rings_in_def s; (match rings_of n l with Some p -> ring_lines_def s p.after_rings | None -> ()); s))
[@@decreases if n < 0Z then 0Z else n]
let rec (parts_form @ total) (n : {n : t | 0Z <= n}) (l : {l : lines | match parts_of n l with Some _ -> true | None -> false}) :
    {s : told_part list | fair_parts s && parts_in s = n && (match parts_of n l with Some p -> part_lines s p.next === l | None -> false)} @ ghost =
  ghost_ (parts_of_def n l; if n = 0Z then begin fair_parts_def []; parts_in_def []; part_lines_def [] l; [] end else match l with
    | [] -> []
    | count :: rest ->
      let c = count_form count in let told_rings = rings_form (numeral c) rest in
      (match rings_of (numeral c) rest with
       | None -> []
       | Some p ->
         let more = parts_form (n - 1Z) p.after_rings in let s = { rings_given = c; told_rings } :: more in
         is_count_def c (rings_in told_rings); fair_parts_def s; parts_in_def s; (match parts_of n l with Some p -> part_lines_def s p.next | None -> ()); s))
[@@decreases if n < 0Z then 0Z else n]

let (most_is @ total) (a : t) (b : t) : {u : unit | a <= most a b && b <= most a b} = ghost_ (most_def a b)
let rec (ring_valued @ total) (l : spot list) (k : {k : t | 0Z <= k && most_places (points l) <= k}) : {u : unit | ring_is (ten k) l (corners_of k (points l))} =
  ghost_ (points_def l; most_places_def (points l); corners_of_def k (points l); ring_is_def (ten k) l (corners_of k (points l));
    match l with
    | [] -> ()
    | p :: rest -> let a = read_as p.east in let b = read_as p.north in most_is (places a) (places b); most_is (most (places a) (places b)) (most_places (points rest));
      corner_of_def k { px = a; py = b }; over_is p.east k; over_is p.north k; ring_valued rest k)
let rec (part_valued @ total) (l : told_ring list) (k : {k : t | 0Z <= k && places_rings (point_rings l) <= k}) : {u : unit | part_is (ten k) l (rings_over k (point_rings l))} =
  ghost_ (point_rings_def l; places_rings_def (point_rings l); rings_over_def k (point_rings l); part_is_def (ten k) l (rings_over k (point_rings l));
    match l with [] -> () | r :: rest -> most_is (most_places (points r.spots)) (places_rings (point_rings rest)); ring_valued r.spots k; part_valued rest k)
let rec (shape_valued @ total) (l : told_part list) (k : {k : t | 0Z <= k && places_parts (point_parts l) <= k}) : {u : unit | shape_is (ten k) l (parts_over k (point_parts l))} =
  ghost_ (point_parts_def l; places_parts_def (point_parts l); parts_over_def k (point_parts l); shape_is_def (ten k) l (parts_over k (point_parts l));
    match l with [] -> () | r :: rest -> most_is (places_rings (point_rings r.told_rings)) (places_parts (point_parts rest)); part_valued r.told_rings k; shape_valued rest k)
let rec (places_not_below @ total) (l : raw) : {u : unit | 0Z <= places_parts l} = ghost_ (places_parts_def l; match l with [] -> () | p :: rest -> places_not_below rest; most_is (places_rings p) (places_parts rest))
let rec (most_not_below @ total) (l : point list) : {u : unit | 0Z <= most_places l} = ghost_ (most_places_def l; match l with [] -> () | p :: rest -> most_not_below rest; most_is (most (places p.px) (places p.py)) (most_places rest))

(* {1 Outlines} *)

(* For a watershed the lines 2 to 4 are any lines. A stored area is a text, or there is none. *)
type kind = Centre_only of text * text * text | With_zone of Outline_spec.prefer * text option * Zone_spec.round
type told_outline = { kind : kind; shape : told_shape }
let[@def] kind_clean (k : kind) = match k with Centre_only (a, b, c) -> clean a && clean b && clean c | With_zone (_, Some a, _) -> clean a | With_zone (_, None, _) -> true
let[@def] rec outlines_clean (l : told_outline list) = match l with [] -> true | o :: rest -> kind_clean o.kind && outlines_clean rest
let[@def] rec outlines_right (l : told_outline list) = match l with [] -> true | o :: rest -> fair_shape o.shape && outlines_right rest
let[@def] stored_line (s : text option) : text = match s with None -> [ 45 ] | Some a -> 61 :: a
(* The four lines before the shape. *)
let[@def] kind_lines (k : kind) (shape : lines) : lines =
  match k with
  | Centre_only (a, b, c) -> w_watershed () :: a :: b :: c :: shape
  | With_zone (prefer, stored, round) -> w_body () :: prefer_word prefer :: round_word round :: stored_line stored :: shape
let[@def] rec outline_lines (l : told_outline list) : lines = match l with [] -> [] | o :: rest -> kind_lines o.kind (shape_lines o.shape (outline_lines rest))
let[@def] rec outlines_in (l : told_outline list) : t = match l with [] -> 0Z | _ :: rest -> 1Z + outlines_in rest

let[@def] stored_is (s : text option) (r : Outline_spec.stored) : bool @ ghost =
  ghost_ (match s with
  | None -> r === Outline_spec.No_number
  | Some a -> (match stored_area a with None -> r === Outline_spec.No_number | Some v -> r === Outline_spec.Area v))
let[@def] wanted_is (k : kind) (w : Outline_spec.wanted) : bool @ ghost =
  ghost_ (match k, w with
  | Centre_only _, Outline_spec.Watershed -> true
  | With_zone (prefer, stored, round), Outline_spec.Body (p, s, r) -> p === prefer && stored_is stored s && r === round
  | _ -> false)
let[@def] rec outlines_are (l : told_outline list) (r : outline list) : bool @ ghost =
  ghost_ (match l, r with [], [] -> true | o :: l, q :: r -> 0Z < q.over_ && wanted_is o.kind q.wanted && shape_is q.over_ o.shape.told_parts q.parts && outlines_are l r | _ -> false)

let (stored_read @ total) (s : text option) : {u : unit | match stored_of (stored_line s) with Some r -> stored_is s r | None -> false} =
  ghost_ (stored_line_def s; stored_of_def (stored_line s); match stored_of (stored_line s) with Some r -> stored_is_def s r | None -> ())
let (kind_lines_clean @ total) (k : kind) (shape : lines) : {u : unit | Stdlib.( = ) (all_clean (kind_lines k shape)) (kind_clean k && all_clean shape)} =
  ghost_ (kind_lines_def k shape; kind_clean_def k; Print_laws.input_words (); clean_def [];
    let four (a : text) (b : text) (c : text) (d : text) : {u : unit | Stdlib.( = ) (all_clean (a :: b :: c :: d :: shape)) (clean a && clean b && clean c && clean d && all_clean shape)} =
      all_clean_def (a :: b :: c :: d :: shape); all_clean_def (b :: c :: d :: shape); all_clean_def (c :: d :: shape); all_clean_def (d :: shape) in
    match k with
    | Centre_only (a, b, c) -> uncut_clean (w_watershed ()); four (w_watershed ()) a b c
    | With_zone (prefer, stored, round) -> uncut_clean (w_body ()); prefer_read prefer; round_read round; let s = stored_line stored in stored_line_def stored; clean_def s; clean_def [ 45 ]; four (w_body ()) (prefer_word prefer) (round_word round) s)
let (body_differs @ total) () : {u : unit | not (same (w_body ()) (w_watershed ())) && same (w_body ()) (w_body ()) && same (w_watershed ()) (w_watershed ())} =
  ghost_ (same_is (w_body ()) (w_watershed ()); same_is (w_body ()) (w_body ()); same_is (w_watershed ()) (w_watershed ()); w_watershed_def (); w_body_def ())
let rec (outlines_read @ total) (l : {l : told_outline list | outlines_right l}) :
    {u : unit | (match outlines_of (outlines_in l) (outline_lines l) with Some r -> outlines_are l r | None -> false) && 0Z <= outlines_in l && Stdlib.( = ) (all_clean (outline_lines l)) (outlines_clean l)} =
  ghost_ (outlines_right_def l; outline_lines_def l; outlines_in_def l; outlines_of_def (outlines_in l) (outline_lines l); all_clean_def []; outlines_clean_def l;
    match l with
    | [] -> outlines_are_def [] []
    | o :: more ->
      outlines_read more; let later = outline_lines more in let told = o.shape.told_parts in let n = o.shape.parts_given in fair_shape_def o.shape; is_count_def n (parts_in told); parts_read told later; count_read n; numeral_clean n; shape_lines_def o.shape later;
      let shape = shape_lines o.shape later in all_clean_def shape; kind_lines_clean o.kind shape; kind_lines_def o.kind shape; body_differs ();
      let raw = point_parts told in let k = places_parts raw in places_not_below raw; shape_valued told k; ten_adds k 0Z;
      match outlines_of (outlines_in more) later with
      | None -> ()
      | Some r ->
        let done_ (wanted : {w : Outline_spec.wanted | wanted_is o.kind w}) : {u : unit | outlines_are l ({ wanted; over_ = ten k; parts = parts_over k raw } :: r)} =
          outlines_are_def l ({ wanted; over_ = ten k; parts = parts_over k raw } :: r) in
        match o.kind with
        | Centre_only _ -> wanted_is_def o.kind Outline_spec.Watershed; done_ Outline_spec.Watershed
        | With_zone (prefer, stored, round) -> prefer_read prefer; stored_read stored; round_read round;
          (match stored_of (stored_line stored) with
           | Some s -> let w = Outline_spec.Body (prefer, s, round) in wanted_is_def o.kind w; done_ w
           | None -> ()))

let rec (outlines_form @ total) (n : {n : t | 0Z <= n}) (l : {l : lines | match outlines_of n l with Some _ -> true | None -> false}) :
    {s : told_outline list | outlines_right s && outlines_in s = n && outline_lines s === l} @ ghost =
  ghost_ (outlines_of_def n l; if n = 0Z then begin outlines_right_def []; outlines_in_def []; outline_lines_def []; [] end else match l with
    | kind :: prefer :: round :: stored :: count :: rest ->
      same_is kind (w_watershed ()); same_is kind (w_body ()); choices_told prefer; choices_told round; stored_of_def stored;
      let c = count_form count in let told_parts = parts_form (numeral c) rest in let shape = { parts_given = c; told_parts } in
      let k = (if kind === w_watershed () then Centre_only (prefer, round, stored) else match prefer_of prefer, round_of round with
        | Some p, Some r -> With_zone (p, (match stored with 61 :: a -> Some a | _ -> None), r) | _ -> Centre_only (prefer, round, stored)) in
      (match parts_of (numeral c) rest with
       | None -> []
       | Some p ->
         let more = outlines_form (n - 1Z) p.next in let s = { kind = k; shape } :: more in
         stored_line_def None; (match stored with 61 :: a -> stored_line_def (Some a) | _ -> ());
         is_count_def c (parts_in told_parts); fair_shape_def shape; shape_lines_def shape p.next; kind_lines_def k (shape_lines shape p.next); outlines_right_def s; outlines_in_def s; outline_lines_def s; s)
    | _ -> [])
[@@decreases if n < 0Z then 0Z else n]

(* {1 Maps} *)

type told_maps = {
  t_rows : numeral; t_cols : numeral; t_x0 : parts; t_y0 : parts; t_dx : parts; t_dy : parts; t_years : Maps_spec.years; t_gap : Maps_spec.gap; t_join : Walk_spec.join; t_neighbours : numeral;
  t_least : numeral; t_round : Zone_spec.round; t_areas : numeral list }
let[@def] rec all_numerals (l : numeral list) = match l with [] -> true | n :: rest -> numeral_well n && all_numerals rest
let[@def] rec many_areas (l : numeral list) : t = match l with [] -> 0Z | _ :: rest -> 1Z + many_areas rest
let[@def] maps_right (m : told_maps) = fair m.t_x0 && fair m.t_y0 && fair m.t_dx && fair m.t_dy && numeral_well m.t_rows && numeral_well m.t_cols && numeral_well m.t_least && join_right m.t_join m.t_neighbours && all_numerals m.t_areas && many_areas m.t_areas <= 4_000_000_000_000_000_000Z
let[@def] rec area_lines (l : numeral list) : lines = match l with [] -> [] | a :: rest -> numeral_text a :: area_lines rest
let[@def] maps_lines (m : told_maps) : lines =
  numeral_text m.t_rows :: numeral_text m.t_cols :: text_of m.t_x0 :: text_of m.t_y0 :: text_of m.t_dx :: text_of m.t_dy :: years_word m.t_years :: gap_word m.t_gap :: numeral_text m.t_neighbours
  :: numeral_text m.t_least :: round_word m.t_round :: area_lines m.t_areas
(* A number from 0 to 10^15 is read as itself, and any other as one that is not in this range. *)
let[@def] int_is (v : t) (n : int) = if 0Z <= v && v <= 1_000_000_000_000_000Z then of_int n = v else of_int n < 0Z || 1_000_000_000_000_000Z < of_int n
let[@def] rec areas_are (l : numeral list) (r : int list) = match l, r with [], [] -> true | v :: l, n :: r -> int_is (numeral v) n && areas_are l r | _ -> false
let[@def] maps_are (m : told_maps) (h : head) : bool @ ghost =
  ghost_ (0Z < h.unit_of && int_is (numeral m.t_rows) h.rows && int_is (numeral m.t_cols) h.cols && is_value h.unit_of h.x0 m.t_x0 && is_value h.unit_of h.y0 m.t_y0 && is_value h.unit_of h.dx m.t_dx && is_value h.unit_of h.dy m.t_dy
    && h.years === m.t_years && h.gap === m.t_gap && h.join === m.t_join && h.least = numeral m.t_least && h.round === m.t_round && areas_are m.t_areas h.areas)

let (small_is @ total) (v : t) : {u : unit | int_is v (small v)} = ghost_ (int_is_def v (small v); small_def v)
let rec (areas_read @ total) (l : {l : numeral list | all_numerals l}) :
    {u : unit | (match areas_of (area_lines l) with Some r -> areas_are l r && size r = many_areas l | None -> false) && all_clean (area_lines l)} =
  ghost_ (area_lines_def l; all_numerals_def l; areas_of_def (area_lines l); many_areas_def l; all_clean_def (area_lines l);
    match l with
    | [] -> areas_are_def [] []; size_def []
    | a :: rest -> areas_read rest; numeral_read a; numeral_clean a; small_is (numeral a); (match areas_of (area_lines rest) with Some r -> areas_are_def l (small (numeral a) :: r); size_def (small (numeral a) :: r) | None -> ()))
let (maps_read @ total) (m : {m : told_maps | maps_right m}) :
    {u : unit | (match head_of (maps_lines m) with Some h -> maps_are m h | None -> false) && all_clean (maps_lines m)} =
  ghost_ (maps_right_def m; maps_lines_def m; head_of_def (maps_lines m); numeral_read m.t_rows; numeral_read m.t_cols; numeral_read m.t_least; position_is m.t_x0; position_is m.t_y0; position_is m.t_dx; position_is m.t_dy;
    years_read m.t_years; gap_read m.t_gap; join_read m.t_join m.t_neighbours; round_read m.t_round; areas_read m.t_areas; small_is (numeral m.t_rows); small_is (numeral m.t_cols);
    let a = places (read_as m.t_x0) in let b = places (read_as m.t_y0) in let c = places (read_as m.t_dx) in let d = places (read_as m.t_dy) in
    most_is a b; most_is c d; most_is (most a b) (most c d); let k = most (most a b) (most c d) in places_above (read_as m.t_x0); over_is m.t_x0 k; over_is m.t_y0 k; over_is m.t_dx k; over_is m.t_dy k;
    (match head_of (maps_lines m) with Some h -> maps_are_def m h | None -> ());
    numeral_clean m.t_rows; numeral_clean m.t_cols; numeral_clean m.t_least; text_clean m.t_x0; text_clean m.t_y0; text_clean m.t_dx; text_clean m.t_dy;
    let l11 = area_lines m.t_areas in let l10 = round_word m.t_round :: l11 in let l9 = numeral_text m.t_least :: l10 in let l8 = numeral_text m.t_neighbours :: l9 in let l7 = gap_word m.t_gap :: l8 in
    let l6 = years_word m.t_years :: l7 in let l5 = text_of m.t_dy :: l6 in let l4 = text_of m.t_dx :: l5 in let l3 = text_of m.t_y0 :: l4 in let l2 = text_of m.t_x0 :: l3 in let l1 = numeral_text m.t_cols :: l2 in
    all_clean_def (numeral_text m.t_rows :: l1); all_clean_def l1; all_clean_def l2; all_clean_def l3; all_clean_def l4; all_clean_def l5; all_clean_def l6; all_clean_def l7; all_clean_def l8; all_clean_def l9; all_clean_def l10)

let rec (areas_form @ total) (l : {l : lines | match areas_of l with Some _ -> true | None -> false}) : {a : numeral list | all_numerals a && area_lines a === l} @ ghost =
  ghost_ (areas_of_def l; match l with
    | [] -> all_numerals_def []; area_lines_def []; []
    | x :: rest -> let n = whole_form x in let more = areas_form rest in all_numerals_def (n :: more); area_lines_def (n :: more); n :: more)
let (maps_form @ total) (l : {l : lines | match head_of l with Some _ -> true | None -> false}) : {m : told_maps | maps_right m && maps_lines m === l} @ ghost =
  ghost_ (head_of_def l; match l with
    | rows :: cols :: x0 :: y0 :: dx :: dy :: years :: gap :: join :: least :: round :: rest ->
      choices_told years; choices_told gap; choices_told round;
      let t_rows = whole_form rows in let t_cols = whole_form cols in let t_least = whole_form least in let t_neighbours = join_form join in let t_areas = areas_form rest in areas_read t_areas;
      let t_x0 = position_form x0 in let t_y0 = position_form y0 in let t_dx = position_form dx in let t_dy = position_form dy in
      (match years_of years, gap_of gap, join_of join, round_of round with
       | Some t_years, Some t_gap, Some t_join, Some t_round ->
         let m = { t_rows; t_cols; t_x0; t_y0; t_dx; t_dy; t_years; t_gap; t_join; t_neighbours; t_least; t_round; t_areas } in maps_right_def m; maps_lines_def m; m
       | _ -> let m = { t_rows; t_cols; t_x0; t_y0; t_dx; t_dy; t_years = Maps_spec.All; t_gap = Maps_spec.Ignore; t_join = Walk_spec.Side; t_neighbours; t_least; t_round = Zone_spec.Whole; t_areas } in m)
    | _ -> let n = { mark = Nothing; figures = [] } in let p = { sign = Nothing; front = []; point = false; back = []; power_ = No_power } in
      { t_rows = n; t_cols = n; t_x0 = p; t_y0 = p; t_dx = p; t_dy = p; t_years = Maps_spec.All; t_gap = Maps_spec.Ignore; t_join = Walk_spec.Side; t_neighbours = n; t_least = n; t_round = Zone_spec.Whole; t_areas = [] })

(* {1 A window and a circle} *)

type told_year = Year_none | Year_is of numeral
(* A date, and beside it any line in place of a year: it is not looked at. *)
type told_end = Dated of numeral * numeral * numeral * text | Undated of told_year
let[@def] year_right (y : told_year) = match y with Year_none -> true | Year_is n -> numeral_well n
let[@def] end_right (e : told_end) = match e with Dated (y, m, d, _) -> numeral_well y && numeral_well m && numeral_well d | Undated a -> year_right a
let[@def] end_clean (e : told_end) = match e with Dated (_, _, _, a) -> clean a | Undated _ -> true
let[@def] year_line (y : told_year) : text = match y with Year_none -> w_none () | Year_is n -> numeral_text n
let[@def] end_lines (e : told_end) (rest : lines) : lines =
  match e with
  | Dated (y, m, d, a) -> numeral_text y :: numeral_text m :: numeral_text d :: a :: rest
  | Undated a -> w_none () :: w_none () :: w_none () :: year_line a :: rest
let[@def] year_is (a : told_year) (y : Window_spec.start) : bool @ ghost = ghost_ (match a, y with Year_none, Window_spec.No_year -> true | Year_is n, Window_spec.Year y -> y = numeral n | _ -> false)
let[@def] end_is (e : told_end) (r : Window_spec.end_) : bool @ ghost =
  ghost_ (match e, r.date with
    | Dated (y, m, d, _), Window_spec.Date r' -> r'.year = numeral y && r'.month = numeral m && r'.day = numeral d
    | Undated a, Window_spec.No_date -> year_is a r.in_year
    | _ -> false)
type told_circle = { t_cx : numeral; t_cy : numeral; t_area : numeral; t_how : Zone_spec.round; t_many : numeral; t_points : spot list }
let[@def] circle_lines (c : told_circle) : lines = numeral_text c.t_cx :: numeral_text c.t_cy :: numeral_text c.t_area :: round_word c.t_how :: numeral_text c.t_many :: spot_lines c.t_points []
let[@def] circle_told_right (c : told_circle) = numeral_well c.t_cx && numeral_well c.t_cy && numeral_well c.t_area && is_count c.t_many (spots_in c.t_points) && fair_spots c.t_points
let[@def] circle_is (c : told_circle) (r : circle) : bool @ ghost =
  ghost_ (r.cx = numeral c.t_cx && r.cy = numeral c.t_cy && r.area = numeral c.t_area && r.round_ === c.t_how && 0Z < r.over_points && ring_is r.over_points c.t_points r.asked)

let (none_read @ total) () : {u : unit | given (w_none ()) === Absent && clean (w_none ())} = ghost_ (given_def (w_none ()); same_is (w_none ()) (w_none ()); Print_laws.input_words (); uncut_clean (w_none ()))
let (given_read @ total) (n : {n : numeral | numeral_well n}) : {u : unit | given (numeral_text n) === Given (numeral n) && clean (numeral_text n)} =
  ghost_ (let w = numeral_text n in given_def w; numeral_read n; numeral_clean n; same_is w (w_none ()); w_none_def (); whole_def w; signed_def w; digits_def 0Z 0Z w; is_digit_def 110)
let (year_read @ total) (y : {y : told_year | year_right y}) :
    {u : unit | (match y with Year_none -> given (year_line y) === Absent | Year_is n -> given (year_line y) === Given (numeral n)) && clean (year_line y)} =
  ghost_ (year_right_def y; year_line_def y; none_read (); match y with Year_is n -> given_read n | Year_none -> ())
let (end_read @ total) (e : {e : told_end | end_right e}) (rest : lines) :
    {u : unit | (match end_lines e rest with y :: m :: d :: alone :: left -> (match end_of y m d alone with Some r -> end_is e r | None -> false) && left === rest | _ -> false) && Stdlib.( = ) (all_clean (end_lines e rest)) (end_clean e && all_clean rest)} =
  ghost_ (end_right_def e; end_clean_def e; end_lines_def e rest; none_read ();
    let told (a : text) (b : text) (c : text) (x : text) : {u : unit | match end_of a b c x with Some r -> Stdlib.( = ) (end_is e r) (match e, r.date with Dated (y, m, d, _), Window_spec.Date r' -> r'.year = numeral y && r'.month = numeral m && r'.day = numeral d | Undated a, Window_spec.No_date -> year_is a r.in_year | _ -> false) | None -> true} =
      match end_of a b c x with Some r -> end_is_def e r | None -> () in
    let four (a : text) (b : text) (c : text) (d : text) : {u : unit | Stdlib.( = ) (all_clean (a :: b :: c :: d :: rest)) (clean a && clean b && clean c && clean d && all_clean rest)} =
      all_clean_def (a :: b :: c :: d :: rest); all_clean_def (b :: c :: d :: rest); all_clean_def (c :: d :: rest); all_clean_def (d :: rest) in
    let year (a : told_year) : {u : unit | match a with Year_none -> year_is a Window_spec.No_year | Year_is n -> year_is a (Window_spec.Year (numeral n))} =
      match a with Year_none -> year_is_def a Window_spec.No_year | Year_is n -> year_is_def a (Window_spec.Year (numeral n)) in
    match e with
    | Dated (y, m, d, a) -> given_read y; given_read m; given_read d; end_of_def (numeral_text y) (numeral_text m) (numeral_text d) a; told (numeral_text y) (numeral_text m) (numeral_text d) a;
      four (numeral_text y) (numeral_text m) (numeral_text d) a
    | Undated a -> let n = w_none () in year_read a; year a; end_of_def n n n (year_line a); told n n n (year_line a); four n n n (year_line a))
let (year_form @ total) (l : {l : text | match given l with Unreadable -> false | _ -> true}) : {y : told_year | year_right y && year_line y === l} @ ghost =
  ghost_ (given_def l; same_is l (w_none ()); let y = (if same l (w_none ()) then Year_none else Year_is (whole_form l)) in year_right_def y; year_line_def y; y)
let (end_form @ total) (y : text) (m : text) (d : text) (alone : {a : text | match end_of y m d a with Some _ -> true | None -> false}) (rest : lines) : {e : told_end | end_right e && end_lines e rest === y :: m :: d :: alone :: rest} @ ghost =
  ghost_ (end_of_def y m d alone; given_def y; given_def m; given_def d; same_is y (w_none ()); same_is m (w_none ()); same_is d (w_none ());
    let e = (if same y (w_none ()) then Undated (year_form alone) else Dated (whole_form y, whole_form m, whole_form d, alone)) in end_right_def e; end_lines_def e rest; e)

(* {1 The whole file} *)

type told = Told_maps of told_maps | Told_outlines of numeral * told_outline list | Told_window of told_end * told_end * Window_spec.partly | Told_circle of told_circle
let[@def] told_right (m : told) = match m with
  | Told_maps m -> maps_right m | Told_outlines (n, l) -> is_count n (outlines_in l) && outlines_right l | Told_window (first, last, _) -> end_right first && end_right last | Told_circle c -> circle_told_right c
let[@def] told_lines (m : told) : lines =
  match m with
  | Told_maps m -> w_bodies () :: maps_lines m
  | Told_outlines (n, l) -> w_outlines () :: numeral_text n :: outline_lines l
  | Told_window (first, last, partly) -> w_window () :: end_lines first (end_lines last [ partly_word partly ])
  | Told_circle c -> w_circle () :: circle_lines c
(* The lines of which any text may stand have neither a line feed nor a return in them. *)
let[@def] told_clean (m : told) = match m with Told_outlines (_, l) -> outlines_clean l | Told_window (first, last, _) -> end_clean first && end_clean last | _ -> true
let[@def] window_is (first : told_end) (last : told_end) (partly : Window_spec.partly) (w : window) : bool @ ghost = ghost_ (end_is first w.first && end_is last w.last && w.partly === partly)
let[@def] job_is (m : told) (j : job) : bool @ ghost =
  ghost_ (match m, j with
    | Told_maps m, Bodies h -> maps_are m h
    | Told_outlines (_, l), Outlines r -> outlines_are l r
    | Told_window (first, last, partly), Window w -> window_is first last partly w
    | Told_circle c, Circle r -> circle_is c r
    | _ -> false)

let (window_read @ total) (first : {e : told_end | end_right e}) (last : {e : told_end | end_right e}) (partly : Window_spec.partly) :
    {u : unit | (match job_of (w_window () :: end_lines first (end_lines last [ partly_word partly ])) with Some (Window w) -> window_is first last partly w | _ -> false) && Stdlib.( = ) (all_clean (end_lines first (end_lines last [ partly_word partly ]))) (end_clean first && end_clean last)} =
  ghost_ (let p = [ partly_word partly ] in let b = end_lines last p in let a = end_lines first b in let w = w_window () in job_of_def (w :: a); end_read first b; end_read last p; partly_read partly; all_clean_def p; all_clean_def [];
    same_is w (w_bodies ()); same_is w (w_outlines ()); same_is w w; w_bodies_def (); w_outlines_def (); w_window_def ();
    match job_of (w :: a) with Some (Window r) -> window_is_def first last partly r | _ -> ())
let (circle_read @ total) (c : {c : told_circle | circle_told_right c}) :
    {u : unit | (match job_of (w_circle () :: circle_lines c) with Some (Circle r) -> circle_is c r | _ -> false) && all_clean (circle_lines c)} =
  ghost_ (circle_told_right_def c; is_count_def c.t_many (spots_in c.t_points);
    let w = w_circle () in let l = circle_lines c in circle_lines_def c; job_of_def (w :: l); same_is w (w_bodies ()); same_is w (w_outlines ()); same_is w (w_window ()); same_is w w; w_bodies_def (); w_outlines_def (); w_window_def (); w_circle_def ();
    numeral_read c.t_cx; numeral_read c.t_cy; numeral_read c.t_area; round_read c.t_how; spots_read c.t_points []; count_read c.t_many; let got = points c.t_points in most_not_below got; let k = most_places got in ring_valued c.t_points k; ten_adds k 0Z;
    circle_is_def c { cx = numeral c.t_cx; cy = numeral c.t_cy; area = numeral c.t_area; round_ = c.t_how; over_points = ten k; asked = corners_of k got };
    numeral_clean c.t_cx; numeral_clean c.t_cy; numeral_clean c.t_area; numeral_clean c.t_many; all_clean_def [];
    let l4 = numeral_text c.t_many :: spot_lines c.t_points [] in let l3 = round_word c.t_how :: l4 in let l2 = numeral_text c.t_area :: l3 in let l1 = numeral_text c.t_cy :: l2 in
    all_clean_def l; all_clean_def l1; all_clean_def l2; all_clean_def l3; all_clean_def l4)

(* The lines of an input are read as what it means. *)
let (lines_read @ total) (m : {m : told | told_right m}) : {u : unit | (match job_of (told_lines m) with Some j -> job_is m j | None -> false) && Stdlib.( = ) (all_clean (told_lines m)) (told_clean m)} =
  ghost_ (told_right_def m; told_clean_def m; let l = told_lines m in told_lines_def m; Print_laws.input_words ();
    (match m with
     | Told_maps m -> let w = w_bodies () in maps_read m; job_of_def l; same_is w w; uncut_clean w; all_clean_def l
     | Told_outlines (n, r) -> let w = w_outlines () in is_count_def n (outlines_in r); outlines_read r; job_of_def l; same_is w (w_bodies ()); same_is w w; w_bodies_def (); w_outlines_def (); uncut_clean w; count_read n; numeral_clean n;
       all_clean_def l; all_clean_def (numeral_text n :: outline_lines r)
     | Told_window (first, last, partly) -> window_read first last partly; uncut_clean (w_window ()); all_clean_def l
     | Told_circle c -> circle_read c; uncut_clean (w_circle ()); all_clean_def l);
    match job_of l with Some j -> job_is_def m j | None -> ())

(* Lines that are read are those of an input. *)
let (lines_form @ total) (l : {l : lines | match job_of l with Some _ -> true | None -> false}) : {m : told | told_right m && told_lines m === l} @ ghost =
  ghost_ (job_of_def l; let nothing = Told_outlines ({ mark = Nothing; figures = [] }, []) in
    match l with
    | [] -> nothing
    | kind :: rest ->
      same_is kind (w_bodies ()); same_is kind (w_outlines ()); same_is kind (w_window ()); same_is kind (w_circle ());
      if same kind (w_bodies ()) then begin let m = Told_maps (maps_form rest) in told_right_def m; told_lines_def m; m end
      else if same kind (w_outlines ()) then (match rest with
        | n :: rest -> let c = count_form n in let l = outlines_form (numeral c) rest in let m = Told_outlines (c, l) in is_count_def c (outlines_in l); told_right_def m; told_lines_def m; m
        | [] -> nothing)
      else if same kind (w_window ()) then (match rest with
        | [ y; m; d; alone; y'; m'; d'; alone'; partly ] ->
          let last = end_form y' m' d' alone' [ partly ] in let first = end_form y m d alone (y' :: m' :: d' :: alone' :: [ partly ]) in choices_told partly;
          (match partly_of partly with Some p -> let m = Told_window (first, last, p) in told_right_def m; told_lines_def m; m | None -> nothing)
        | _ -> nothing)
      else (match rest with
        | x :: y :: a :: round :: n :: rest ->
          let t_cx = whole_form x in let t_cy = whole_form y in let t_area = whole_form a in let t_many = count_form n in let t_points = spots_form (numeral t_many) rest in choices_told round;
          (match round_of round with
           | Some t_how -> let c = { t_cx; t_cy; t_area; t_how; t_many; t_points } in is_count_def t_many (spots_in t_points); circle_told_right_def c; circle_lines_def c; let m = Told_circle c in told_right_def m; told_lines_def m; m
           | None -> nothing)
        | _ -> nothing))

(* {1 Exactly these files are read}  [m] is any input and [f] any file with its lines. The file is read as what [m] means. *)
let (read_as_meant @ total) (m : {m : told | told_right m}) (f : {f : file | file_right f && file_lines f === told_lines m}) :
    {u : unit | match job_of (split (file_text f) []) with Some j -> job_is m j | None -> false} =
  ghost_ (lines_back f; lines_read m)
(* There is such a file for each input, with line feeds and with returns. *)
let (can_be_written @ total) (m : {m : told | told_right m && told_clean m}) (returns : bool) : {f : file | file_right f && file_lines f === told_lines m} @ ghost =
  ghost_ (lines_read m; written_file returns (told_lines m); { ended = with_ending returns (told_lines m); last = None })
(* What is read is such a file: of any text that is not unreadable, the input and the file. *)
type meant = { input : told; written_as : file }
let (only_meant @ total) (l : {l : text | match job_of (split l []) with Some _ -> true | None -> false}) :
    {r : meant | told_right r.input && file_right r.written_as && file_text r.written_as === l && file_lines r.written_as === told_lines r.input && (match job_of (split l []) with Some j -> job_is r.input j | None -> false)} @ ghost =
  ghost_ (feedless_def []; backwards_def [] l; let f = file_form l [] in let m = lines_form (split l []) in lines_read m; { input = m; written_as = f })
(* So an unreadable text is the file of no input. *)
let (unreadable_told @ total) (f : {f : file | file_right f && job_of (split (file_text f) []) === None}) (m : told) : {u : unit | not (told_right m && file_lines f === told_lines m)} =
  ghost_ (if told_right m && file_lines f === told_lines m then read_as_meant m f else ())
