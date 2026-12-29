(* The words of a stored text count as plain_stored.ml says: the numbers by the places of their digits, and the names by their places in the list. *)
open Bigint
open Text_spec
open Asked_spec
open Stored_spec
open Plain_stored

let (digit_told @ total) (c : int) : {u : unit | Text_laws.sort_of c === (if is_numeral c then Text_laws.Digit (numeral c) else Text_laws.sort_of c) && (is_numeral c || (match Text_laws.sort_of c with Text_laws.Digit _ -> false | _ -> true))} =
  Text_laws.sorts c; is_numeral_def c; numeral_def c; Text_spec.is_digit_def c; Text_spec.digit_def c
let rec (places_some @ total) (w : signs) : {u : unit | 1Z <= Text_laws.places w} = Text_laws.places_def w; match w with [] -> () | _ :: r -> places_some r
let (longer @ total) (v : t) (d : t) (m : t) (u : t) (e : t) : {x : unit | ((10Z * v + d) * m + u) * e = (v * (m * 10Z) + (u + m * d)) * e} = ()

(* A number with [v] in front of the digits [w]. *)
let[@def] in_front (v : t) (w : signs) (e : t) : t option = match Text_laws.value w with Some u -> Some ((v * Text_laws.places w + u) * e) | None -> None
let (front_step @ total) (v : t) (c : int) (r : signs) (e : t) : {u : unit | in_front v (c :: r) e === (if is_numeral c then in_front (10Z * v + numeral c) r e else None)} =
  digit_told c; Text_laws.value_def (c :: r); Text_laws.places_def (c :: r); in_front_def v (c :: r) e; in_front_def (10Z * v + numeral c) r e;
  match Text_laws.value r with Some u -> longer v (numeral c) (Text_laws.places r) u e | None -> ()
let (front_none @ total) (v : t) (e : t) : {u : unit | in_front v [] e === Some (v * e)} = in_front_def v [] e; Text_laws.value_def []; Text_laws.places_def []

let rec (behind_is @ total) (p : {p : t | 0Z <= p}) (v : t) (w : signs) : {u : unit | behind_point p v w === (if many w <= p then in_front v w (tens (p - many w)) else None)} =
  behind_point_def p v w; Reading_laws.many_none w;
  match w with
  | [] -> front_none v (tens p)
  | c :: r -> Reading_laws.many_step c r; if is_numeral c && 0Z < p then begin behind_is (p - 1Z) (10Z * v + numeral c) r; front_step v c r (tens (p - many w)) end else front_step v c r (tens (p - many w))

let (front_gone @ total) (v : t) (c : {c : int | not (is_numeral c)}) (r : signs) (e : t) : {u : unit | in_front v (c :: r) e === None} = front_step v c r e
(* The digits before the point and those behind it, as one number. *)
let rec (front_joins @ total) (v : t) (a : signs) (b : signs) (e : t) : {u : unit | in_front v (Text_laws.append a b) e === (match in_front v a 1Z with Some u -> in_front u b e | None -> None)} =
  Text_laws.append_def a b; match a with [] -> front_none v 1Z | c :: r -> front_step v c (Text_laws.append r b) e; front_step v c r 1Z; if is_numeral c then front_joins (10Z * v + numeral c) r b e else ()

let[@def] split_number (p : t) (v : t) (w : signs) : t option =
  let whole = until 46 w in
  match beyond 46 w with None -> in_front v whole (tens p) | Some part -> let n = many part in if has_some part && n <= p then in_front v (Text_laws.append whole part) (tens (p - n)) else None
let rec (before_is @ total) (p : {p : t | 0Z <= p}) (v : t) (w : signs) : {u : unit | before_point p v w === split_number p v w} =
  before_point_def p v w; split_number_def p v w; until_def 46 w; beyond_def 46 w;
  match w with
  | [] -> front_none v (tens p)
  | c :: r ->
    is_def c 46; is_numeral_def c;
    if is_numeral c then begin
      let u = 10Z * v + numeral c in before_is p u r; split_number_def p u r; let whole = until 46 r in
      match beyond 46 r with
      | None -> front_step v c whole (tens p)
      | Some part -> let n = many part in Text_laws.append_def (c :: whole) part; front_step v c (Text_laws.append whole part) (tens (p - n))
    end else if is c 46 then begin has_some_def r; Text_laws.append_def [] r; match r with [] -> () | _ :: _ -> behind_is p v r end
    else begin
      let whole = until 46 r in
      match beyond 46 r with
      | None -> front_gone v c whole (tens p)
      | Some part -> let n = many part in Text_laws.append_def (c :: whole) part; front_gone v c (Text_laws.append whole part) (tens (p - n))
    end
let (from_none @ total) (p : t) (w : signs) : {u : unit | in_front 0Z w (tens p) === times_tens p w} = in_front_def 0Z w (tens p); times_tens_def p w
let (unsigned_is @ total) (p : {p : t | 0Z <= p}) (w : signs) : {u : unit | unsigned p w === plain_unsigned p w} =
  unsigned_def p w; plain_unsigned_def p w; starts_with_digit_def w; until_def 46 w; beyond_def 46 w; before_is p 0Z w; split_number_def p 0Z w; let whole = until 46 w in has_some_def whole;
  (match beyond 46 w with None -> from_none p whole | Some part -> from_none (p - many part) (Text_laws.append whole part));
  match w with
  | [] -> ()
  | c :: r ->
    is_def c 46; is_numeral_def c;
    if is_numeral c || is c 46 then ()
    else match beyond 46 w with
      | None -> front_gone 0Z c (until 46 r) (tens p)
      | Some part -> Text_laws.append_def whole part; front_gone 0Z c (Text_laws.append (until 46 r) part) (tens (p - many part))
let (decimal_is @ total) (p : {p : t | 0Z <= p}) (w : signs) : {u : unit | decimal p w === plain_decimal p w} = decimal_def p w; plain_decimal_def p w; unsigned_is p w; match w with [] -> () | _ :: r -> unsigned_is p r

let rec (loose_from_is @ total) (seen : bool) (point : bool) (w : signs) :
    {u : unit | loose_from seen point w === (digits_and_points w && how_many 46 w <= (if point then 0Z else 1Z) && (seen || how_many 46 w < many w)) && 0Z <= how_many 46 w && how_many 46 w <= many w} =
  loose_from_def seen point w; digits_and_points_def w; how_many_def 46 w; Reading_laws.many_none w;
  match w with [] -> () | c :: r -> is_def c 46; is_numeral_def c; Reading_laws.many_step c r; loose_from_is true point r; loose_from_is seen true r
let (loose_is @ total) (w : signs) : {u : unit | is_loose w === plain_loose w} = is_loose_def w; plain_loose_def w; loose_from_is false false w

let rec (place_told @ total) (k : t) (l : signs list) (w : signs) : {u : unit | match place_among k l w with Some n -> k <= n && n < k + many l && name_at (n - k) l === Some w | None -> true} =
  place_among_def k l w; Reading_laws.many_none l; match l with [] -> () | v :: r -> Word_laws.same_is v w; Reading_laws.many_step v r; place_told (k + 1Z) r w; (match place_among k l w with Some n -> name_at_def (n - k) l | None -> ())
let (name_told @ total) (w : signs) : {u : unit | match feature_of w with Some n -> 0Z <= n && n < many (names ()) && name_at n (names ()) === Some w | None -> true} = feature_of_def w; place_told 0Z (names ()) w
