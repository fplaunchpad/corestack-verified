(* Section 10, the reading: the second statement reads the same pieces, numbers and forms as the definition, and finds the same fault. *)
open Bigint
open Basic_spec
open Profile_spec
open Plain
open Plain_laws
open Plain_profile

(* {1 Pieces} *)

let rec (behind_short @ total) (l : letters) : {u : unit | match behind_comma l with None -> true | Some r -> amount r < amount l && 0Z <= amount r} =
  behind_comma_def l; amount_def l; match l with [] -> () | _ :: rest -> behind_short rest; amount_is rest
let rec (cut_up_is @ total) (n : t) (l : {l : letters | amount l <= n}) : {u : unit | cut_up n l === pieces l} =
  cut_up_def n l; pieces_def l; before_comma_def l; behind_comma_def l; amount_def l; amount_is l;
  match l with [] -> () | c :: rest ->
    amount_is rest; behind_short rest; cut_up_is n rest; cut_up_def n rest;
    if c = 44Z then begin cut_up_is (n - 1Z) rest end else ()
[@@decreases amount l]
let (pieces_are @ total) (l : letters) : {u : unit | all_pieces l === pieces l} = all_pieces_def l; cut_up_is (amount l) l

(* {1 Blanks} *)

let rec (skip_is @ total) (l : letters) : {u : unit | skip_blanks l === no_front l} = skip_blanks_def l; no_front_def l; match l with [] -> () | _ :: rest -> skip_is rest
(* Blanks at the end are those at the beginning when a text is turned round. *)
let rec (skip_more @ total) (l : letters) (c : t) : {u : unit | skip_blanks (follow l [ c ]) === (match skip_blanks l with [] -> if c = 32Z then [] else [ c ] | r -> follow r [ c ])} =
  skip_blanks_def l; follow_def l [ c ]; skip_blanks_def (follow l [ c ]); skip_blanks_def []; follow_def [] [ c ]; match l with [] -> () | _ :: rest -> skip_more rest c
let rec (turned_split @ total) (l : letters) (behind : letters) : {u : unit | turned_onto l behind === follow (turned_onto l []) behind} =
  turned_onto_def l behind; turned_onto_def l []; follow_def [] behind;
  match l with [] -> () | c :: rest -> turned_split rest (c :: behind); turned_split rest [ c ]; follow_join (turned_onto rest []) [ c ] behind; follow_def [ c ] behind
let (turned_first @ total) (c : t) (l : letters) : {u : unit | turned_round (c :: l) === follow (turned_round l) [ c ]} = turned_round_def (c :: l); turned_round_def l; turned_onto_def (c :: l) []; turned_split l [ c ]
let rec (turned_last @ total) (l : letters) (c : t) : {u : unit | turned_round (follow l [ c ]) === c :: turned_round l} =
  follow_def l [ c ]; turned_round_def [ c ]; turned_round_def []; turned_onto_def [ c ] []; turned_onto_def [ ] [ c ]; turned_onto_def [] [];
  match l with [] -> () | d :: rest -> turned_last rest c; turned_first d (follow rest [ c ]); turned_first d rest; follow_def (c :: turned_round rest) [ d ]
(* Only an empty text is empty when it is turned round. *)
let (empty_turned @ total) (l : letters) : {u : unit | (match turned_round l with [] -> true | _ -> false) === (match l with [] -> true | _ -> false)} =
  turned_round_def []; turned_onto_def [] []; match l with [] -> () | c :: rest -> turned_first c rest; follow_def (turned_round rest) [ c ]
let rec (back_is @ total) (l : letters) : {u : unit | back_trimmed l === no_back l} =
  back_trimmed_def l; no_back_def l; turned_round_def []; turned_onto_def [] []; skip_blanks_def [];
  match l with [] -> () | c :: rest ->
    back_is rest; back_trimmed_def rest; turned_first c rest; skip_more (turned_round rest) c; turned_last (skip_blanks (turned_round rest)) c; turned_round_def [ c ]; turned_onto_def [ c ] []; turned_onto_def [] [ c ];
    empty_turned (skip_blanks (turned_round rest))

(* {1 Numbers} *)

let (digit_told @ total) (c : t) : {u : unit | is_figure_ c === is_figure c} =
  is_figure__def c; is_figure_def c; one_of_def c [ 48Z; 49Z; 50Z; 51Z; 52Z; 53Z; 54Z; 55Z; 56Z; 57Z ]; one_of_def c [ 49Z; 50Z; 51Z; 52Z; 53Z; 54Z; 55Z; 56Z; 57Z ]; one_of_def c [ 50Z; 51Z; 52Z; 53Z; 54Z; 55Z; 56Z; 57Z ];
  one_of_def c [ 51Z; 52Z; 53Z; 54Z; 55Z; 56Z; 57Z ]; one_of_def c [ 52Z; 53Z; 54Z; 55Z; 56Z; 57Z ]; one_of_def c [ 53Z; 54Z; 55Z; 56Z; 57Z ]; one_of_def c [ 54Z; 55Z; 56Z; 57Z ]; one_of_def c [ 55Z; 56Z; 57Z ]; one_of_def c [ 56Z; 57Z ]; one_of_def c [ 57Z ]; one_of_def c []
let rec (ten_up @ total) (n : t) : {u : unit | 0Z < ten_to n} = ten_to_def n; if n <= 0Z then () else ten_up (n - 1Z)
[@@decreases if n <= 0Z then 0Z else n]
(* Digits one after the other, where [v] came before them, are [v] moved by their number and what they are by their places. *)
(* [unit_] is what the next digit behind the point counts for: a power of ten that is 10^(left - 1), and 0 when no more digit may come. *)
let[@def transparent] unit_of (left : t) : t = if left <= 0Z then 0Z else ten_to (left - 1Z)
let (tenth @ total) (left : {n : t | 1Z <= n}) : {u : unit | unit_of left / 10Z = unit_of (left - 1Z) && 0Z < unit_of left} =
  ten_to_def (left - 1Z); ten_up (left - 1Z); if left = 1Z then () else begin let p = ghost_ (ten_to (left - 2Z)) in let _ : {u : unit | (p * 10Z) / 10Z = p} = () in () end
let rec (ten_sum @ total) (a : {a : t | 0Z <= a}) (b : {b : t | 0Z <= b}) : {u : unit | ten_to (a + b) = ten_to a * ten_to b} =
  ten_to_def a; ten_to_def (a + b); if a = 0Z then () else begin ten_sum (a - 1Z) b; let x = ghost_ (ten_to (a - 1Z)) in let y = ghost_ (ten_to b) in let _ : {u : unit | (x * y) * 10Z = (x * 10Z) * y} = () in () end
[@@decreases a]
let (behind_step @ total) (v : t) (d : t) (n : {n : t | 0Z <= n}) (left : {k : t | n + 1Z <= k}) (r : t) :
    {u : unit | (v + ten_to (left - 1Z) * d) + r * ten_to (left - 1Z - n) = v + (d * ten_to n + r) * ten_to (left - (n + 1Z))} =
  ten_sum n (left - 1Z - n); let x = ghost_ (ten_to n) in let y = ghost_ (ten_to (left - 1Z - n)) in let _ : {u : unit | (d * x + r) * y = (x * y) * d + r * y} = () in ()
let rec (behind_is @ total) (left : {n : t | 0Z <= n && n <= 6Z}) (v : t) (w : letters) :
    {u : unit | behind_point (unit_of left) v w === (if amount w <= left && figures_only w then Some (v + by_place w * ten_to (left - amount w)) else None)} =
  behind_point_def (unit_of left) v w; amount_def w; figures_only_def w; by_place_def w; amount_is w;
  match w with [] -> () | c :: rest ->
    amount_is rest; digit_told c;
    if left = 0Z then () else begin
      tenth left; let next = v + unit_of left * (c - 48Z) in behind_is (left - 1Z) next rest;
      if amount rest <= left - 1Z then behind_step v (c - 48Z) (amount rest) left (by_place rest) else () end
let (six_places @ total) (u : unit) : {u : unit | unit_of 6Z = 100_000Z} = ten_to_def 5Z; ten_to_def 4Z; ten_to_def 3Z; ten_to_def 2Z; ten_to_def 1Z; ten_to_def 0Z
let (whole_step @ total) (v : t) (d : t) (s : t) (r : t) : {u : unit | 1_000_000Z * ((10Z * v + d) * s + r) = 1_000_000Z * (v * (s * 10Z) + (d * s + r))} = ()
let rec (before_is @ total) (v : t) (w : letters) :
    {u : unit | before_point v w === (let a = before_the_point w in if not (figures_only a) then None else let whole = 1_000_000Z * (v * ten_to (amount a) + by_place a) in
      match behind_the_point w with None -> Some whole | Some b -> if out 1Z (amount b) 6Z || not (figures_only b) then None else Some (whole + by_place b * ten_to (6Z - amount b)))} =
  before_point_def v w; before_the_point_def w; behind_the_point_def w; let a = before_the_point w in amount_def a; figures_only_def a; by_place_def a; ten_to_def (amount a);
  match w with [] -> () | c :: rest ->
    digit_told c; is_figure_def c; before_is (10Z * v + (c - 48Z)) rest;
    if c = 46Z then begin six_places (); behind_is 6Z (1_000_000Z * v) rest; amount_is rest; amount_def rest; out_def 1Z (amount rest) 6Z; (match rest with [] -> () | _ :: more -> amount_is more) end
    else begin let b = before_the_point rest in amount_is b; whole_step v (c - 48Z) (ten_to (amount b)) (by_place b) end
let (unsigned_is @ total) (w : letters) : {u : unit | without_sign w === unsigned w} =
  without_sign_def w; unsigned_def w; before_is 0Z w; before_the_point_def w; let a = before_the_point w in amount_def a; figures_only_def a;
  match w with [] -> () | c :: rest -> digit_told c; is_figure_def c; amount_is (before_the_point rest)
let (read_number_is @ total) (w : letters) : {u : unit | number_said w === read_number w} =
  number_said_def w; read_number_def w; begins_with_def 45Z w; behind_first_def w; unsigned_is w; unsigned_def w; match w with [] -> () | _ :: rest -> unsigned_is rest; minus_of_def (without_sign rest)

(* {1 Forms} *)

let rec (minus_is @ total) (p : letters) : {u : unit | halves true p === (match past_minus p with None -> Whole_piece | Some b -> Halves (to_minus p, b))} =
  halves_def true p; past_minus_def p; to_minus_def p; match p with [] -> () | _ :: rest -> minus_is rest
let rec (halves_are @ total) (p : letters) : {u : unit | halves false p === (match right_of_it p with None -> Whole_piece | Some b -> Halves (left_of_it p, b))} =
  halves_def false p; right_of_it_def p; left_of_it_def p; match p with [] -> () | c :: rest -> digit_told c; if is_figure c then minus_is rest else halves_are rest
let (range_is @ total) (p : letters) : {u : unit | range_said p === form_of p} =
  range_said_def p; form_of_def p; trimmed_def p; skip_is p; back_is (no_front p); let q = no_back (no_front p) in
  begins_with_def 60Z q; begins_with_def 62Z q; behind_first_def q; halves_are q; read_number_is q; right_of_it_def q;
  (match q with [] -> number_said_def []; without_sign_def []; before_the_point_def []; begins_with_def 45Z []; amount_def ([] : t list) | _ :: rest -> skip_is rest; read_number_is (no_front rest));
  match right_of_it q with None -> () | Some b -> back_is (left_of_it q); read_number_is (no_back (left_of_it q)); skip_is b; read_number_is (no_front b)
let rec (ranges_are @ total) (l : letters list) : {u : unit | ranges_said l === forms l} = ranges_said_def l; forms_def l; match l with [] -> () | p :: rest -> range_is p; ranges_are rest
let (profile_forms @ total) (text : letters) : {u : unit | ranges_said (all_pieces text) === forms (pieces text)} = pieces_are text; ranges_are (pieces text)

(* {1 Faults} *)

let (far_is @ total) (v : t) : {u : unit | too_far v === is_far v} = too_far_def v; is_far_def v; out_def (-1_000_000_000_000_000Z) v 1_000_000_000_000_000Z
let (fault_is @ total) (f : form) : {u : unit | fault_said f = fault f && 0Z <= fault f} =
  fault_said_def f; fault_def f; match f with Unread -> () | Below a | From a | Alone a -> far_is a | Span (a, b) -> far_is a; far_is b
let rec (first_is @ total) (i : t) (l : form list) :
    {u : unit | let k = sound_ones l in 0Z <= k && k <= amount l && first_fault i l === (if k < amount l then Faulty (fault_at l (k + 1Z), i + k) else Sound)} =
  first_fault_def i l; sound_ones_def l; amount_def l; fault_at_def l (sound_ones l + 1Z); amount_is l;
  match l with [] -> () | f :: rest -> fault_is f; first_is (i + 1Z) rest; amount_is rest
let (profile_refused @ total) (text : letters) : {u : unit | first_reason (profile_reasons text) === Question_spec.profile_refusal text} =
  profile_reasons_def text; Question_spec.profile_refusal_def text; reasons_end (); profile_forms text; let l = forms (pieces text) in first_is 1Z l; amount_is text;
  let place = sound_ones l + 1Z in let r = { given_out = [ 100Z + fault_at l place; place ]; holds_ = place <= amount l } in first_reason_def [ r ]; first_reason_def (profile_reasons text)
