(* Section 5: the answer of centre_spec.ml is right by centre_plain.ml, and no other is. *)
open Bigint
open Word_spec
open Cell_spec
open Window_spec
open Row_spec
open Centre_spec
open Plain
open Common_plain
open Row_plain
open Centre_plain
open Common_laws
open Row_laws

(* {1 One centre} *)

let rec (dates_are @ total) (l : word list) (i : t) (p : t) (n : {n : t | 0Z <= n}) :
    {u : unit | let x = values_at l i n in let v = values_at l p n in covers x v === no_hole l i p n && squares_of x v = apart_by l i p n && Figure_spec.long_ (Figure_spec.known_values x) = known_in l i n} =
  let x = values_at l i n in let v = values_at l p n in values_at_def l i n; values_at_def l p n; covers_def x v; no_hole_def l i p n; squares_of_def x v; apart_by_def l i p n; known_in_def l i n; Figure_spec.known_values_def x; Figure_spec.long__def (Figure_spec.known_values x);
  value_at_def l i; value_at_def l p; flag_def (is_number l i);
  if n = 0Z then () else begin dates_are l (i + 1Z) (p + 1Z) (n - 1Z); let _ : {u : unit | let a = number_at l i in let b = number_at l p in (a - b) * (a - b) = (b - a) * (b - a)} = () in () end
[@@decreases n]
let[@def] is_table (l : word list) : bool = 0Z <= number_at l 1Z && 0Z <= number_at l 3Z && all_numbers l (5Z + number_at l 1Z) (number_at l 3Z)
let[@def] left_out (l : word list) (but : t option) : t list = let leave = numbers_of (number_at l 3Z) (words_from l (5Z + number_at l 1Z)) in match but with None -> leave | Some c -> c :: leave
let[@def] centre_at (l : word list) (p : t) : centre = { kind = number_at l p; at_dates = values_at l (p + 1Z) (number_at l 1Z) }
let[@def] series_of (l : word list) : t option list = values_at l 5Z (number_at l 1Z)
let (usable_is @ total) (l : {l : word list | is_table l}) (but : t option) (p : {p : t | is_number l p}) :
    {u : unit | in_use (series_of l) (left_out l but) (centre_at l p) === usable l but p && squares_of (series_of l) (centre_at l p).at_dates = far_from l p} =
  is_table_def l; let n = number_at l 1Z in let c = centre_at l p in series_of_def l; centre_at_def l p; left_out_def l but; in_use_def (series_of l) (left_out l but) c; usable_def l but p; far_from_def l p; dates_are l 5Z (p + 1Z) n;
  numbers_say l (5Z + n) (number_at l 3Z) 0Z 0Z (number_at l p); is_value_def but (number_at l p); match but with None -> () | Some _ -> Class_spec.is_among_def (number_at l p) (left_out l but)

(* {1 The centres} *)

let rec (centres_are @ total) (l : word list) (p : {p : t | 0Z <= p && p <= amount l}) (m : {m : t | 0Z <= m && 0Z <= number_at l 1Z}) : {u : unit | are_centres (number_at l 1Z) m (words_from l p) === centres_there l p m} =
  let n = number_at l 1Z in let w = words_from l p in are_centres_def n m w; centres_there_def l p m; place_is l p; Step_laws.nothing_left l p;
  if m = 0Z then () else begin figures_are l (p + 1Z) n; past_is l (p + 1Z) n; if is_number l p && all_words l (p + 1Z) n then begin words_enough l (p + 1Z) n; centres_are l (p + n + 1Z) (m - 1Z) end else () end
[@@decreases m]
let (centre_first @ total) (l : word list) (p : {p : t | 0Z <= p}) (m : {m : t | 1Z <= m && 0Z <= number_at l 1Z && centres_there l p m}) :
    {u : unit | let n = number_at l 1Z in is_number l p && centres_there l (p + n + 1Z) (m - 1Z) && centres_of n m (words_from l p) === centre_at l p :: centres_of n (m - 1Z) (words_from l (p + n + 1Z))} =
  let n = number_at l 1Z in centres_there_def l p m; centres_of_def n m (words_from l p); place_is l p; figures_are l (p + 1Z) n; past_is l (p + 1Z) n; centre_at_def l p
let rec (centres_fine @ total) (l : word list) (p : {p : t | 0Z <= p}) (m : {m : t | 0Z <= m && 0Z <= number_at l 1Z && centres_there l p m}) :
    {u : unit | let c = centres_of (number_at l 1Z) m (words_from l p) in good_kinds c === not (odd_kind l p m) && good_values c === not (odd_values l p m)} =
  let n = number_at l 1Z in let c = centres_of n m (words_from l p) in good_kinds_def c; good_values_def c; odd_kind_def l p m; odd_values_def l p m; centres_of_def n m (words_from l p);
  if m = 0Z then () else begin
    centre_first l p m; centre_at_def l p; centres_fine l (p + n + 1Z) (m - 1Z); let a = values_at l (p + 1Z) n in all_near_def a; all_between_is l (p + 1Z) n (-1_000_000Z) 1_000_000Z; is_label_def (number_at l p); range_is 0Z (number_at l p) 255Z end
[@@decreases m]

(* {1 The nearest} *)

let rec (nearer_still @ total) (l : word list) (but : t option) (d : t) (e : {e : t | e <= d}) (p : t) (m : {m : t | none_nearer l but d p m}) : {u : unit | none_nearer l but e p m} =
  none_nearer_def l but d p m; none_nearer_def l but e p m; if m <= 0Z then () else nearer_still l but d e (p + number_at l 1Z + 1Z) (m - 1Z)
[@@decreases if m < 0Z then 0Z else m]
let rec (none_at_all @ total) (l : word list) (but : t option) (d : t) (p : t) (m : {m : t | none_usable l but p m}) : {u : unit | none_nearer l but d p m} =
  none_usable_def l but p m; none_nearer_def l but d p m; if m <= 0Z then () else none_at_all l but d (p + number_at l 1Z + 1Z) (m - 1Z)
[@@decreases if m < 0Z then 0Z else m]
let rec (nearest_is @ total) (l : {l : word list | is_table l}) (but : t option) (p : {p : t | 0Z <= p}) (m : {m : t | 0Z <= m && centres_there l p m}) (i : t) :
    {u : unit | match nearest_in (series_of l) (left_out l but) i (centres_of (number_at l 1Z) m (words_from l p)) with
      | None -> none_usable l but p m
      | Some f -> not (none_usable l but p m) && none_nearer l but f.far p m && first_so_far l but f.far p m i f.its_kind (Some f.at_place)} =
  is_table_def l; let n = number_at l 1Z in let c = centres_of n m (words_from l p) in nearest_in_def (series_of l) (left_out l but) i c; none_usable_def l but p m; centres_of_def n m (words_from l p);
  if m = 0Z then ()
  else begin
    centre_first l p m; usable_is l but p; centre_at_def l p; let q = p + n + 1Z in nearest_is l but q (m - 1Z) (i + 1Z); let d = far_from l p in
    match nearest_in (series_of l) (left_out l but) (i + 1Z) (centres_of n (m - 1Z) (words_from l q)) with
    | None -> none_at_all l but d q (m - 1Z); none_nearer_def l but d p m; first_so_far_def l but d p m i (number_at l p) (Some i)
    | Some f ->
      none_nearer_def l but f.far p m; first_so_far_def l but f.far p m i f.its_kind (Some f.at_place);
      if d <= f.far then begin nearer_still l but f.far d q (m - 1Z); none_nearer_def l but d p m; first_so_far_def l but d p m i (number_at l p) (Some i) end else () end
[@@decreases m]
let rec (any_place @ total) (l : word list) (but : t option) (d : t) (p : t) (m : t) (i : t) (c : t) (q : {q : t option | first_so_far l but d p m i c q}) : {u : unit | first_so_far l but d p m i c None} =
  first_so_far_def l but d p m i c q; first_so_far_def l but d p m i c None; if usable l but p && far_from l p = d then () else any_place l but d (p + number_at l 1Z + 1Z) (m - 1Z) (i + 1Z) c q
[@@decreases if m < 0Z then 0Z else m]

(* {1 The answer} *)

let (nearest_told @ total) (l : {l : word list | is_table l && centres_there l (first_centre l) (number_at l 2Z) && 0Z <= number_at l 2Z})
    (a : {a : t option list | a === Some 0Z :: nearest_answer (series_of l) (left_out l None) (number_at l 4Z) (centres_of (number_at l 1Z) (number_at l 2Z) (words_from l (first_centre l)))}) : {u : unit | nearest_say l a} =
  let n = number_at l 1Z in let m = number_at l 2Z in let least = number_at l 4Z in let p = first_centre l in is_table_def l; first_centre_def l; nearest_say_def l a; let c = centres_of n m (words_from l p) in nearest_answer_def (series_of l) (left_out l None) least c;
  series_of_def l; dates_are l 5Z 5Z n; let k = known_in l 5Z n in some_told k; some_told 0Z; some_told 1Z; some_told 2Z;
  if k < least then ()
  else begin
    nearest_is l None p m 1Z;
    match nearest_in (series_of l) (left_out l None) 1Z c with
    | None -> ()
    | Some f ->
      let but = Some f.its_kind in left_out_def l None; left_out_def l but; nearest_is l but p m 1Z;
      (match nearest_in (series_of l) (left_out l but) 1Z c with None -> () | Some g -> any_place l but g.far p m 1Z g.its_kind (Some g.at_place)) end

(* {1 No other answer} *)

let rec (not_beyond @ total) (l : word list) (but : t option) (d : t) (e : t) (p : t) (m : {m : t | none_nearer l but d p m}) (i : t) (c : t) (q : {q : t option | first_so_far l but e p m i c q}) : {u : unit | d <= e && not (none_usable l but p m)} =
  none_nearer_def l but d p m; first_so_far_def l but e p m i c q; none_usable_def l but p m; if usable l but p && far_from l p = e then () else not_beyond l but d e (p + number_at l 1Z + 1Z) (m - 1Z) (i + 1Z) c q
[@@decreases if m < 0Z then 0Z else m]
let rec (one_first @ total) (l : word list) (but : t option) (d : t) (p : t) (m : t) (i : t) (c : t) (q : {q : t option | first_so_far l but d p m i c q}) (c' : t) (q' : {q' : t option | first_so_far l but d p m i c' q'}) :
    {u : unit | c = c' && (match q, q' with Some q, Some q' -> q = q' | _ -> true)} =
  first_so_far_def l but d p m i c q; first_so_far_def l but d p m i c' q'; if usable l but p && far_from l p = d then () else one_first l but d (p + number_at l 1Z + 1Z) (m - 1Z) (i + 1Z) c q c' q'
[@@decreases if m < 0Z then 0Z else m]
let (says_one @ total) (l : word list) (a : {a : t option list | gives a 0Z 0Z && nearest_say l a}) (b : {b : t option list | gives b 0Z 0Z && nearest_say l b}) : {u : unit | a === b} =
  Window_laws.first_same a b; nearest_say_def l a; nearest_say_def l b; let k = known_in l 5Z (number_at l 1Z) in let p = first_centre l in let m = number_at l 2Z in
  match a, b with
  | [ _; c; why; place; d; next; next_d; dates ], [ _; c'; why'; place'; d'; next'; next_d'; dates' ] ->
    value_same dates dates' k;
    if k < number_at l 4Z || none_usable l None p m then begin value_same why why' (if k < number_at l 4Z then 1Z else 2Z); gone_same c c'; gone_same place place'; gone_same d d'; gone_same next next'; gone_same next_d next_d' end
    else begin
      value_same why why' 0Z;
      match c, d, c', d' with
      | Some x, Some e, Some x', Some e' ->
        not_beyond l None e e' p m 1Z x' place'; not_beyond l None e' e p m 1Z x place; one_first l None e p m 1Z x place x' place';
        (match next, next_d, next', next_d' with
         | Some y, Some f, Some y', Some f' -> not_beyond l c f f' p m 1Z y' None; not_beyond l c f' f p m 1Z y None; one_first l c f p m 1Z y None y' None
         | Some y, Some f, None, None -> not_beyond l c f f p m 1Z y None
         | None, None, Some y', Some f' -> not_beyond l c f' f' p m 1Z y' None
         | _ -> ())
      | _ -> () end
  | _ -> ()

(* {1 The question} *)

let (nearest_checks_told @ total) (l : word list) : {u : unit | let n = number_at l 1Z in let m = number_at l 2Z in let j = number_at l 3Z in let p = first_centre l in first_reason (nearest_checks l) =
    (if outside 1Z n 1_000Z || 1_001Z <= m || 257Z <= j then 13Z else if some_wrong l (5Z + n) j 0Z 255Z || odd_kind l p m then 18Z else if some_wrong l 5Z n (-1_000_000Z) 1_000_000Z || odd_values l p m then 15Z else if outside 1Z (number_at l 4Z) n then 20Z else 0Z)} =
  let n = number_at l 1Z in let m = number_at l 2Z in let j = number_at l 3Z in let p = first_centre l in nearest_checks_def l;
  Step_laws.four_checks { code = 13Z; holds_ = outside 1Z n 1_000Z || 1_001Z <= m || 257Z <= j } { code = 18Z; holds_ = some_wrong l (5Z + n) j 0Z 255Z || odd_kind l p m } { code = 15Z; holds_ = some_wrong l 5Z n (-1_000_000Z) 1_000_000Z || odd_values l p m } { code = 20Z; holds_ = outside 1Z (number_at l 4Z) n }
let (nearest_reply_told @ total) (l : word list) : {u : unit | nearest_right l (nearest_reply l)} =
  let a = nearest_reply l in nearest_right_def l a; nearest_reply_def l; nearest_question_def l; Window_laws.all_four l; nearest_checks_told l; ends_right_def (nearest_question l) (nearest_checks l) (nearest_say l a) a;
  alone_told 2Z; alone_told 13Z; alone_told 18Z; alone_told 15Z; alone_told 20Z; words_from_def l 0Z; words_up l; place_is l 0Z; place_is l 1Z; place_is l 2Z; place_is l 3Z; place_is l 4Z; first_centre_def l;
  let n = number_at l 1Z in let m = number_at l 2Z in let j = number_at l 3Z in let p = first_centre l in
  match l with
  | _ :: Word (Some _) :: Word (Some _) :: Word (Some _) :: Word (Some least) :: rest ->
    if 0Z <= n && 0Z <= m && 0Z <= j then begin
      figures_are l 5Z n; past_is l 5Z n; numbers_are l (5Z + n) j; past_is l (5Z + n) j;
      if all_words l 5Z n && all_numbers l (5Z + n) j then begin
        words_enough l 5Z n; words_enough l (5Z + n) j; centres_are l p m;
        if centres_there l p m then begin
          centres_fine l p m; numbers_say l (5Z + n) j 0Z 255Z 0Z; all_between_is l 5Z n (-1_000_000Z) 1_000_000Z; all_near_def (values_at l 5Z n); range_is 1Z n 1_000Z; range_is 1Z least n; is_table_def l; series_of_def l; left_out_def l None;
          let r = nearest_answer (series_of l) (left_out l None) least (centres_of n m (words_from l p)) in begins_told r; nearest_told l (Some 0Z :: r) end else () end else () end else ()
  | _ -> ()
let (nearest_reply_one @ total) (l : word list) (a : {a : t option list | nearest_right l a}) (b : {b : t option list | nearest_right l b}) : {u : unit | a === b} =
  nearest_right_def l a; nearest_right_def l b; ends_one (nearest_question l) (nearest_checks l) a b (nearest_say l a) (nearest_say l b) (fun _ -> says_one l a b)
