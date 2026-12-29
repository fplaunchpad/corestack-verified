(* Section 4: the answer of class_spec.ml is right by class_plain.ml, and no other is. *)
open Bigint
open Word_spec
open Cell_spec
open Window_spec
open Class_spec
open Plain
open Common_plain
open Class_plain
open Common_laws

(* {1 The votes of the words}  A window and the zone are a span. *)

let[@def] cast (s : span) (w : word list) : vote list = votes_of (inside s.zone_ { from = s.from_; behind = s.behind_ } (images_of w))
(* The vote of the first image in the words, if it has one. *)
let (cast_first @ total) (s : span) (time : t) (v : t option) (rest : word list) :
    {u : unit | cast s (Word (Some time) :: Word v :: rest) === (match v with Some c -> if votes_at s time then { at = time; class_ = c } :: cast s rest else cast s rest | None -> cast s rest)} =
  let w = Word (Some time) :: Word v :: rest in let win = { from = s.from_; behind = s.behind_ } in cast_def s w; cast_def s rest; images_of_def w; let l = images_of w in inside_def s.zone_ win l; in_is s.zone_ win time; votes_at_def s time; votes_of_def (inside s.zone_ win l)
let (cast_none @ total) (s : span) : {u : unit | cast s [] === []} = let win = { from = s.from_; behind = s.behind_ } in cast_def s []; images_of_def []; inside_def s.zone_ win []; votes_of_def []
let[@def transparent] pairs (w : word list) : bool = Window_plain.are_pairs w
let rec (votes_up @ total) (c : t) (l : vote list) : {u : unit | 0Z <= votes_for c l && votes_for c l <= how_many l} = votes_for_def c l; how_many_def l; match l with [] -> () | _ :: r -> votes_up c r

let rec (counts_are @ total) (s : span) (c : t) (w : {w : word list | pairs w}) : {u : unit | voters s w = how_many (cast s w) && support s c w = votes_for c (cast s w)} =
  Window_plain.are_pairs_def w; voters_def s w; support_def s c w; let l = cast s w in how_many_def l; votes_for_def c l;
  match w with
  | [] -> cast_none s
  | Word (Some time) :: Word v :: rest -> cast_first s time v rest; counts_are s c rest; flag_def (votes_at s time); (match v with Some d -> flag_def (votes_at s time && d = c) | None -> ())
  | _ -> ()

(* {1 The table of all classes} *)

let rec (tally_most @ total) (l : vote list) (c : {c : t | c <= 256Z}) (d : {d : t | c <= d && d <= 255Z}) : {u : unit | votes_for d l <= most_votes (tally l c) && 0Z <= most_votes (tally l c)} =
  let r = tally l c in tally_def l c; most_votes_def r; votes_up c l; if c = d then begin (if c < 255Z then tally_most l (c + 1Z) 255Z else begin tally_def l 256Z; most_votes_def [] end) end else tally_most l (c + 1Z) d
[@@decreases 256Z - c]
let rec (leaders_are @ total) (l : vote list) (m : t) (c : t) (d : t) : {u : unit | is_among d (leaders m (tally l c)) === (c <= d && d <= 255Z && votes_for d l = m)} =
  let r = tally l c in tally_def l c; leaders_def m r; is_among_def d (leaders m r); if 255Z < c then () else leaders_are l m (c + 1Z) d
[@@decreases if 255Z < c then 0Z else 256Z - c]
(* The most votes are those of some class. *)
let rec (most_reached @ total) (l : vote list) (c : {c : t | c <= 255Z}) : {d : t | c <= d && d <= 255Z && votes_for d l = most_votes (tally l c)} =
  ghost_ (tally_def l c; most_votes_def (tally l c); votes_up c l; tally_def l 256Z; most_votes_def []);
  if c = 255Z then c else let d = most_reached l (c + 1Z) in if votes_for d l < votes_for c l then c else d
[@@decreases 256Z - c]
let rec (first_lowest @ total) (l : vote list) (m : t) (c : t) (d : t) : {u : unit | match leaders m (tally l c) with [] -> true | h :: _ -> d < c || h <= d || 255Z < d || votes_for d l <> m} =
  let r = tally l c in tally_def l c; leaders_def m r; if 255Z < c then () else first_lowest l m (c + 1Z) d
[@@decreases if 255Z < c then 0Z else 256Z - c]

(* {1 How many leaders} *)

(* How many classes from [c] on have [m] votes in [l] and a vote in [part]. *)
let[@def] rec leading_in (l : vote list) (m : t) (part : vote list) (c : t) : t = if 255Z < c then 0Z else (if votes_for c l = m && votes_for c part <> 0Z then 1Z else 0Z) + leading_in l m part (c + 1Z)
[@@decreases if 255Z < c then 0Z else 256Z - c]
let rec (one_vote_more @ total) (l : vote list) (m : t) (x : {x : vote | x.class_ <= 255Z}) (part : vote list) (c : t) :
    {u : unit | leading_in l m (x :: part) c = leading_in l m part c + (if c <= x.class_ && votes_for x.class_ l = m && votes_for x.class_ part = 0Z then 1Z else 0Z)} =
  leading_in_def l m (x :: part) c; leading_in_def l m part c; votes_for_def c (x :: part); votes_up c part; if 255Z < c then () else one_vote_more l m x part (c + 1Z)
[@@decreases if 255Z < c then 0Z else 256Z - c]
let rec (none_lead @ total) (l : vote list) (m : t) (c : t) : {u : unit | leading_in l m [] c = 0Z} = leading_in_def l m [] c; votes_for_def c []; if 255Z < c then () else none_lead l m (c + 1Z)
[@@decreases if 255Z < c then 0Z else 256Z - c]
let rec (all_lead @ total) (l : vote list) (m : {m : t | m <> 0Z}) (c : t) : {u : unit | leading_in l m l c = number_of (leaders m (tally l c))} =
  let r = tally l c in tally_def l c; leading_in_def l m l c; leaders_def m r; number_of_def (leaders m r); if 255Z < c then () else all_lead l m (c + 1Z)
[@@decreases if 255Z < c then 0Z else 256Z - c]

let[@def transparent] fine (w : word list) : bool = pairs w && not (odd_class w)
let rec (leading_is @ total) (s : span) (all : {w : word list | pairs w}) (m : t) (w : {w : word list | fine w}) : {u : unit | leading s all m w = leading_in (cast s all) m (cast s w) 0Z} =
  Window_plain.are_pairs_def w; odd_class_def w; leading_def s all m w; let l = cast s all in
  match w with
  | [] -> cast_none s; none_lead l m 0Z
  | Word (Some time) :: Word v :: rest ->
    cast_first s time v rest; leading_is s all m rest;
    (match v with
     | Some c -> outside_def 0Z c 255Z; counts_are s c all; counts_are s c rest; flag_def (votes_at s time && support s c all = m && support s c rest = 0Z); one_vote_more l m { at = time; class_ = c } (cast s rest) 0Z
     | None -> ())
  | _ -> ()

(* {1 The most votes} *)

let rec (most_is @ total) (s : span) (all : {w : word list | pairs w}) (c : {c : t | 0Z <= c && c <= 255Z && votes_for c (cast s all) = most_votes (tally (cast s all) 0Z)}) (w : {w : word list | fine w}) :
    {u : unit | let m = most_votes (tally (cast s all) 0Z) in most s all w <= m && 0Z <= most s all w && (votes_for c (cast s w) = 0Z || most s all w = m)} =
  Window_plain.are_pairs_def w; odd_class_def w; most_def s all w; let l = cast s all in votes_up c l;
  match w with
  | [] -> cast_none s; votes_for_def c []
  | Word (Some time) :: Word v :: rest ->
    cast_first s time v rest; most_is s all c rest; (match v with Some d -> outside_def 0Z d 255Z; counts_are s d all; tally_most l 0Z d; votes_for_def c ({ at = time; class_ = d } :: cast s rest) | None -> ())
  | _ -> ()

(* {1 The two ends of a tie} *)

type table = { m : t; lead : t list }
let[@def] is_table (s : span) (all : word list) (x : table) : bool @ ghost = ghost_ (pairs all && x.lead === leaders x.m (tally (cast s all) 0Z))
let (leads @ total) (s : span) (all : word list) (x : {x : table | is_table s all x}) (d : {d : t | 0Z <= d && d <= 255Z}) : {u : unit | is_among d x.lead === (support s d all = x.m)} =
  is_table_def s all x; leaders_are (cast s all) x.m 0Z d; counts_are s d all
let rec (lowest_is @ total) (s : span) (all : word list) (x : {x : table | is_table s all x && (match x.lead with [] -> false | _ -> true)}) (w : {w : word list | fine w}) :
    {u : unit | match x.lead with [] -> false | h :: _ -> not (some_lower s all x.m h w)} =
  Window_plain.are_pairs_def w; odd_class_def w; is_table_def s all x; let h = (match x.lead with [] -> 0Z | h :: _ -> h) in some_lower_def s all x.m h w;
  match w with
  | [] -> ()
  | Word (Some _) :: Word v :: rest -> lowest_is s all x rest; (match v with Some d -> outside_def 0Z d 255Z; first_lowest (cast s all) x.m 0Z d; counts_are s d all | None -> ())
  | _ -> ()

(* What is later than a later vote is later than an earlier one. *)
let rec (later_still @ total) (s : span) (all : word list) (m : t) (x : vote) (y : {y : vote | x.at < y.at || (x.at = y.at && y.class_ <= x.class_)}) (w : {w : word list | not (some_later s all m x.at x.class_ w)}) : {u : unit | not (some_later s all m y.at y.class_ w)} =
  some_later_def s all m x.at x.class_ w; some_later_def s all m y.at y.class_ w; match w with [] | [ _ ] -> () | _ :: _ :: rest -> later_still s all m x y rest
(* One of the votes in [w] is [x]. *)
let[@def] rec has_vote (s : span) (x : vote) (w : word list) : bool =
  match w with [] | [ _ ] -> false | time :: v :: rest -> (match time, v with Word (Some time), Word (Some d) -> votes_at s time && time = x.at && d = x.class_ | _ -> false) || has_vote s x rest
let rec (nothing_later @ total) (s : span) (all : word list) (x : {x : table | is_table s all x}) (y : vote) (w : {w : word list | fine w && latest x.lead (cast s w) === None}) : {u : unit | not (some_later s all x.m y.at y.class_ w)} =
  Window_plain.are_pairs_def w; odd_class_def w; let l = cast s w in latest_def x.lead l; some_later_def s all x.m y.at y.class_ w;
  match w with
  | [] -> ()
  | Word (Some time) :: Word v :: rest -> cast_first s time v rest; (match v with Some c -> outside_def 0Z c 255Z; leads s all x c | None -> ()); nothing_later s all x y rest
  | _ -> ()
let rec (latest_is @ total) (s : span) (all : word list) (x : {x : table | is_table s all x}) (w : {w : word list | fine w}) :
    {u : unit | match latest x.lead (cast s w) with
      | Some y -> has_vote s y w && not (some_later s all x.m y.at y.class_ w) && support s y.class_ all = x.m
      | None -> true} =
  Window_plain.are_pairs_def w; odd_class_def w; let l = cast s w in latest_def x.lead l; let r = latest x.lead l in (match r with Some y -> has_vote_def s y w; some_later_def s all x.m y.at y.class_ w | None -> ());
  match w with
  | [] -> cast_none s
  | Word (Some time) :: Word v :: rest ->
    cast_first s time v rest; latest_is s all x rest;
    (match v with
     | Some c -> outside_def 0Z c 255Z; leads s all x c; let new_ = { at = time; class_ = c } in
       (match latest x.lead (cast s rest) with Some y -> later_of_def new_ y; if votes_at s time && is_among c x.lead then (match r with Some z -> later_still s all x.m y z rest | None -> ()) else () | None -> nothing_later s all x new_ rest)
     | None -> ())
  | _ -> ()
let rec (latest_some @ total) (lead : t list) (l : vote list) (c : {c : t | is_among c lead && votes_for c l <> 0Z}) : {u : unit | match latest lead l with Some _ -> true | None -> false} =
  latest_def lead l; votes_for_def c l; match l with [] -> () | x :: rest -> if x.class_ = c then () else latest_some lead rest c
let rec (vote_said @ total) (s : span) (all : word list) (m : t) (y : {y : vote | not (some_later s all m y.at y.class_ all)}) (w : {w : word list | has_vote s y w}) : {u : unit | said_last s all m y.class_ w} =
  has_vote_def s y w; said_last_def s all m y.class_ w; match w with [] | [ _ ] -> () | _ :: _ :: rest -> if has_vote s y rest then vote_said s all m y rest else ()

(* {1 The answer} *)

let (some_vote @ total) (l : {l : vote list | match l with [] -> false | _ -> true}) : {u : unit | match l with [] -> false | x :: _ -> 1Z <= votes_for x.class_ l && 1Z <= how_many l} =
  how_many_def l; match l with [] -> () | x :: r -> votes_for_def x.class_ l; votes_up x.class_ r
let rec (classes_fine @ total) (w : {w : word list | pairs w}) : {u : unit | are_classes (images_of w) === not (odd_class w)} =
  Window_plain.are_pairs_def w; odd_class_def w; images_of_def w; are_classes_def (images_of w); match w with Word (Some _) :: Word v :: rest -> classes_fine rest; (match v with Some c -> range_is 0Z c 255Z | None -> ()) | _ -> ()
let rec (first_fine @ total) (s : span) (w : {w : word list | fine w}) : {u : unit | match cast s w with [] -> true | x :: _ -> 0Z <= x.class_ && x.class_ <= 255Z} =
  Window_plain.are_pairs_def w; odd_class_def w; match w with [] -> cast_none s | Word (Some time) :: Word v :: rest -> cast_first s time v rest; first_fine s rest; (match v with Some c -> outside_def 0Z c 255Z | None -> ()) | _ -> ()
let (number_up @ total) (l : t list) : {u : unit | match l with [] -> number_of l = 0Z | _ :: r -> number_of l = 1Z + number_of r} = number_of_def l
let rec (number_0 @ total) (l : t list) : {u : unit | 0Z <= number_of l} = number_of_def l; match l with [] -> () | _ :: r -> number_0 r

(* Without a vote all counts are 0. *)
let rec (no_votes @ total) (s : span) (all : word list) (m : t) (w : {w : word list | fine w && voters s w = 0Z}) : {u : unit | most s all w = 0Z && leading s all m w = 0Z} =
  Window_plain.are_pairs_def w; odd_class_def w; voters_def s w; most_def s all w; leading_def s all m w;
  match w with
  | [] -> ()
  | Word (Some time) :: Word v :: rest -> flag_def (votes_at s time); counts_are s 0Z rest; votes_up 0Z (cast s rest); no_votes s all m rest; (match v with Some c -> flag_def (votes_at s time && support s c all = m && support s c rest = 0Z) | None -> ())
  | _ -> ()

let rec (latest_among @ total) (lead : t list) (l : vote list) : {u : unit | match latest lead l with Some y -> is_among y.class_ lead | None -> true} =
  latest_def lead l; match l with [] -> () | x :: rest -> latest_among lead rest; (match latest lead rest with Some y -> later_of_def x y | None -> ())
let (found_told @ total) (l : word list) (a : {a : t option list | let s = { from_ = number_at l 1Z; behind_ = number_at l 2Z; zone_ = number_at l 3Z } in let w = words_from l 6Z in fine w && 0Z <= number_at l 4Z && number_at l 4Z <= 2Z
      && a === Some 0Z :: class_answer (number_at l 4Z) (inside s.zone_ { from = s.from_; behind = s.behind_ } (images_of w))}) : {u : unit | class_say l a} =
  let w = words_from l 6Z in let tie = number_at l 4Z in let s = { from_ = number_at l 1Z; behind_ = number_at l 2Z; zone_ = number_at l 3Z } in let found = inside s.zone_ { from = s.from_; behind = s.behind_ } (images_of w) in
  let v = cast s w in cast_def s w; class_answer_def tie found; class_say_def l a; Window_laws.inside_are s.zone_ { from = s.from_; behind = s.behind_ } w; many_def found; votes_of_def []; counts_are s 0Z w; how_many_def v;
  shows_def (Some 0Z) 0Z; shows_def (Some 1Z) 1Z; shows_def (Some 2Z) 2Z; shows_def (Some 3Z) 3Z;
  match found, v with
  | [], _ -> no_votes s w (most s w w) w
  | _, [] -> (match found with [] -> () | _ :: r -> Window_laws.many_up r); no_votes s w (most s w w) w
  | _ ->
    (match found with [] -> () | _ :: r -> Window_laws.many_up r);
    let all = tally v 0Z in let m = most_votes all in let lead = leaders m all in let x = { m; lead } in is_table_def s w x; some_vote v; first_fine s w;
    (match v with [] -> () | y :: _ -> tally_most v 0Z y.class_);
    let c = most_reached v 0Z in most_is s w c w; leads s w x c; counts_are s c w; leading_is s w m w; all_lead v m 0Z; number_up lead; is_among_def c lead;
    shows_def (Some m) m; shows_def (Some (how_many v)) (how_many v); shows_def (Some (number_of lead)) (number_of lead); winner_def tie lead v; latest_some lead v c; latest_is s w x w; lowest_is s w x w;
    (match latest lead v with Some y -> vote_said s w m y w | None -> ());
    (match lead with
     | [] -> ()
     | h :: rest ->
       number_up rest; is_among_def h lead; leaders_are v m 0Z h; counts_are s h w;
       (match rest with
        | [] -> (match latest lead v with Some y -> leaders_are v m 0Z y.class_; counts_are s y.class_ w; is_among_def y.class_ lead; is_among_def y.class_ []; latest_among lead v | None -> ())
        | _ :: more -> number_0 more))

let (all_five @ total) (l : word list) : {u : unit | all_numbers l 1Z 5Z === (is_number l 1Z && is_number l 2Z && is_number l 3Z && is_number l 4Z && is_number l 5Z)} =
  all_numbers_def l 1Z 5Z; all_numbers_def l 2Z 4Z; all_numbers_def l 3Z 3Z; all_numbers_def l 4Z 2Z; all_numbers_def l 5Z 1Z; all_numbers_def l 6Z 0Z
let (checks_told @ total) (l : word list) : {u : unit | let w = words_from l 6Z in first_reason (class_checks l) =
    (if no_window (number_at l 1Z) (number_at l 2Z) then 11Z else if no_zone (number_at l 3Z) then 12Z else if 100_001Z <= number_at l 5Z then 13Z else if Window_plain.odd_time w then 14Z else if odd_class w then 18Z else 0Z)} =
  let w = words_from l 6Z in class_checks_def l; let c1 = { code = 11Z; holds_ = no_window (number_at l 1Z) (number_at l 2Z) } in let c2 = { code = 12Z; holds_ = no_zone (number_at l 3Z) } in let c3 = { code = 13Z; holds_ = 100_001Z <= number_at l 5Z } in
  let c4 = { code = 14Z; holds_ = Window_plain.odd_time w } in let c5 = { code = 18Z; holds_ = odd_class w } in
  first_reason_def [ c1; c2; c3; c4; c5 ]; first_reason_def [ c2; c3; c4; c5 ]; first_reason_def [ c3; c4; c5 ]; first_reason_def [ c4; c5 ]; first_reason_def [ c5 ]; first_reason_def []
let (class_told @ total) (l : word list) : {u : unit | class_right l (class_reply l)} =
  let a = class_reply l in class_right_def l a; class_reply_def l; class_question_def l; all_five l; checks_told l; ends_right_def (class_question l) (class_checks l) (class_say l a) a;
  alone_told 2Z; alone_told 11Z; alone_told 12Z; alone_told 13Z; alone_told 14Z; alone_told 18Z; words_from_def l 0Z; words_up l; amount_from l (if 6Z <= amount l then 6Z else 0Z); range_is 0Z (number_at l 4Z) 2Z; from_to_def 0Z (number_at l 4Z) 2Z;
  word_on l 0Z; word_on l 1Z; word_on l 2Z; word_on l 3Z; word_on l 4Z; word_on l 5Z;
  match l with
  | _ :: Word (Some from) :: Word (Some behind) :: Word (Some zone) :: Word (Some tie) :: Word (Some _) :: rest ->
    let win = { from; behind } in window_is win; zone_is zone; Window_laws.images_are rest;
    if pairs rest then begin Window_laws.times_are rest; classes_fine rest; let r = class_answer tie (inside zone win (images_of rest)) in begins_told r; if class_question l && first_reason (class_checks l) = 0Z then found_told l a else () end else ()
  | _ -> ()

(* {1 No other answer} *)

let (most_some @ total) (s : span) (w : {w : word list | fine w && voters s w <> 0Z}) : {u : unit | 1Z <= most s w w} =
  let v = cast s w in counts_are s 0Z w; first_fine s w; how_many_def v; let c = most_reached v 0Z in most_is s w c w; match v with [] -> () | y :: _ -> some_vote v; tally_most v 0Z y.class_
let rec (lower_found @ total) (s : span) (all : word list) (c : t) (d : {d : t | d < c}) (w : {w : word list | support s d w <> 0Z}) : {u : unit | some_lower s all (support s d all) c w} =
  support_def s d w; some_lower_def s all (support s d all) c w; match w with [] | [ _ ] -> () | time :: v :: rest -> (match time, v with Word (Some time), Word (Some e) -> flag_def (votes_at s time && e = d) | _ -> ()); if support s d rest <> 0Z then lower_found s all c d rest else ()
let rec (last_vote @ total) (s : span) (all : word list) (m : t) (c : t) (w : {w : word list | said_last s all m c w}) : {y : vote | y.class_ = c && has_vote s y w && not (some_later s all m y.at c all)} =
  ghost_ (said_last_def s all m c w);
  match w with
  | [] | [ _ ] -> { at = 0Z; class_ = c }
  | time :: v :: rest ->
    if said_last s all m c rest then begin let y = last_vote s all m c rest in ghost_ (has_vote_def s y w); y end
    else (match time, v with Word (Some time), Word (Some _) -> let y = { at = time; class_ = c } in ghost_ (has_vote_def s y w); y | _ -> { at = 0Z; class_ = c })
let rec (not_later @ total) (s : span) (all : word list) (m : t) (x : vote) (y : {y : vote | support s y.class_ all = m}) (w : {w : word list | has_vote s y w && not (some_later s all m x.at x.class_ w)}) :
    {u : unit | y.at < x.at || (y.at = x.at && x.class_ <= y.class_)} =
  has_vote_def s y w; some_later_def s all m x.at x.class_ w; match w with [] | [ _ ] -> () | _ :: _ :: rest -> if has_vote s y rest then not_later s all m x y rest else ()
let (shows_same @ total) (v : t option) (w : t option) (x : {x : t | shows v x && shows w x}) : {u : unit | v === w} = shows_def v x; shows_def w x
let (class_one @ total) (l : word list) (a : {a : t option list | class_right l a}) (b : {b : t option list | class_right l b}) : {u : unit | a === b} =
  class_right_def l a; class_right_def l b; checks_told l; class_question_def l;
  ends_one (class_question l) (class_checks l) a b (class_say l a) (class_say l b) (fun _ ->
    Window_laws.first_same a b; class_say_def l a; class_say_def l b;
    let w = words_from l 6Z in let tie = number_at l 4Z in let s = { from_ = number_at l 1Z; behind_ = number_at l 2Z; zone_ = number_at l 3Z } in
    let n = Window_plain.number_in_window s.from_ s.behind_ s.zone_ w in let k = voters s w in let m = most s w w in let several = leading s w m w in
    let reason = if n = 0Z then 1Z else if k = 0Z then 2Z else if 2Z <= several && tie = 2Z then 3Z else 0Z in
    match a, b with
    | [ _; c; why; votes; known; lead ], [ _; c'; why'; votes'; known'; lead' ] ->
      shows_same why why' reason; shows_same votes votes' m; shows_same known known' k; shows_same lead lead' several;
      (match c, c' with
       | Some c, Some d ->
         most_some s w;
         if tie = 1Z then begin let x = last_vote s w m c w in let y = last_vote s w m d w in not_later s w m x y w; not_later s w m y x w end
         else if c < d then lower_found s w d c w else if d < c then lower_found s w c d w else ()
       | _ -> ())
    | _ -> ())
