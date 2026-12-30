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

(* {1 The 26 names}  All of them are found, each at its own place. *)

let (letter @ total) (c : {c : int | not (c === 32) && not (c === 10)}) (r : {r : signs | is_word r}) : {w : signs | w === c :: r && is_word w} = is_def c 32; is_def c 10; is_word_def (c :: r); c :: r
let (no_letters @ total) (u : unit) : {w : signs | w === [] && is_word w} = is_word_def []; []
let (among_step @ total) (k : t) (v : signs) (r : signs list) (w : signs) : {u : unit | place_among k (v :: r) w === (if v === w then Some k else place_among (k + 1Z) r w)} = place_among_def k (v :: r) w; Word_laws.same_is v w
let (at_step @ total) (k : t) (v : signs) (r : signs list) : {u : unit | name_at k (v :: r) === (if k = 0Z then Some v else name_at (k - 1Z) r)} = name_at_def k (v :: r)
(* What the first 26 steps through a list of 26 names say. *)
let (among_all @ total) (n0 : signs) (n1 : signs) (n2 : signs) (n3 : signs) (n4 : signs) (n5 : signs) (n6 : signs) (n7 : signs) (n8 : signs) (n9 : signs) (n10 : signs) (n11 : signs) (n12 : signs) (n13 : signs) (n14 : signs) (n15 : signs) (n16 : signs) (n17 : signs) (n18 : signs) (n19 : signs) (n20 : signs) (n21 : signs) (n22 : signs) (n23 : signs) (n24 : signs) (n25 : signs) (w : signs) :
    {u : unit | place_among 0Z [n0; n1; n2; n3; n4; n5; n6; n7; n8; n9; n10; n11; n12; n13; n14; n15; n16; n17; n18; n19; n20; n21; n22; n23; n24; n25] w === (if n0 === w then Some 0Z else if n1 === w then Some 1Z else if n2 === w then Some 2Z else if n3 === w then Some 3Z else if n4 === w then Some 4Z else if n5 === w then Some 5Z else if n6 === w then Some 6Z else if n7 === w then Some 7Z else if n8 === w then Some 8Z else if n9 === w then Some 9Z else if n10 === w then Some 10Z else if n11 === w then Some 11Z else if n12 === w then Some 12Z else if n13 === w then Some 13Z else if n14 === w then Some 14Z else if n15 === w then Some 15Z else if n16 === w then Some 16Z else if n17 === w then Some 17Z else if n18 === w then Some 18Z else if n19 === w then Some 19Z else if n20 === w then Some 20Z else if n21 === w then Some 21Z else if n22 === w then Some 22Z else if n23 === w then Some 23Z else if n24 === w then Some 24Z else if n25 === w then Some 25Z else None)} =
  among_step 0Z n0 [n1; n2; n3; n4; n5; n6; n7; n8; n9; n10; n11; n12; n13; n14; n15; n16; n17; n18; n19; n20; n21; n22; n23; n24; n25] w; among_step 1Z n1 [n2; n3; n4; n5; n6; n7; n8; n9; n10; n11; n12; n13; n14; n15; n16; n17; n18; n19; n20; n21; n22; n23; n24; n25] w; among_step 2Z n2 [n3; n4; n5; n6; n7; n8; n9; n10; n11; n12; n13; n14; n15; n16; n17; n18; n19; n20; n21; n22; n23; n24; n25] w; among_step 3Z n3 [n4; n5; n6; n7; n8; n9; n10; n11; n12; n13; n14; n15; n16; n17; n18; n19; n20; n21; n22; n23; n24; n25] w; among_step 4Z n4 [n5; n6; n7; n8; n9; n10; n11; n12; n13; n14; n15; n16; n17; n18; n19; n20; n21; n22; n23; n24; n25] w; among_step 5Z n5 [n6; n7; n8; n9; n10; n11; n12; n13; n14; n15; n16; n17; n18; n19; n20; n21; n22; n23; n24; n25] w; among_step 6Z n6 [n7; n8; n9; n10; n11; n12; n13; n14; n15; n16; n17; n18; n19; n20; n21; n22; n23; n24; n25] w; among_step 7Z n7 [n8; n9; n10; n11; n12; n13; n14; n15; n16; n17; n18; n19; n20; n21; n22; n23; n24; n25] w; among_step 8Z n8 [n9; n10; n11; n12; n13; n14; n15; n16; n17; n18; n19; n20; n21; n22; n23; n24; n25] w; among_step 9Z n9 [n10; n11; n12; n13; n14; n15; n16; n17; n18; n19; n20; n21; n22; n23; n24; n25] w; among_step 10Z n10 [n11; n12; n13; n14; n15; n16; n17; n18; n19; n20; n21; n22; n23; n24; n25] w; among_step 11Z n11 [n12; n13; n14; n15; n16; n17; n18; n19; n20; n21; n22; n23; n24; n25] w; among_step 12Z n12 [n13; n14; n15; n16; n17; n18; n19; n20; n21; n22; n23; n24; n25] w; among_step 13Z n13 [n14; n15; n16; n17; n18; n19; n20; n21; n22; n23; n24; n25] w; among_step 14Z n14 [n15; n16; n17; n18; n19; n20; n21; n22; n23; n24; n25] w; among_step 15Z n15 [n16; n17; n18; n19; n20; n21; n22; n23; n24; n25] w; among_step 16Z n16 [n17; n18; n19; n20; n21; n22; n23; n24; n25] w; among_step 17Z n17 [n18; n19; n20; n21; n22; n23; n24; n25] w; among_step 18Z n18 [n19; n20; n21; n22; n23; n24; n25] w; among_step 19Z n19 [n20; n21; n22; n23; n24; n25] w; among_step 20Z n20 [n21; n22; n23; n24; n25] w; among_step 21Z n21 [n22; n23; n24; n25] w; among_step 22Z n22 [n23; n24; n25] w; among_step 23Z n23 [n24; n25] w; among_step 24Z n24 [n25] w; among_step 25Z n25 [] w; place_among_def 26Z [] w
let (at_all @ total) (n0 : signs) (n1 : signs) (n2 : signs) (n3 : signs) (n4 : signs) (n5 : signs) (n6 : signs) (n7 : signs) (n8 : signs) (n9 : signs) (n10 : signs) (n11 : signs) (n12 : signs) (n13 : signs) (n14 : signs) (n15 : signs) (n16 : signs) (n17 : signs) (n18 : signs) (n19 : signs) (n20 : signs) (n21 : signs) (n22 : signs) (n23 : signs) (n24 : signs) (n25 : signs) (k : t) :
    {u : unit | name_at k [n0; n1; n2; n3; n4; n5; n6; n7; n8; n9; n10; n11; n12; n13; n14; n15; n16; n17; n18; n19; n20; n21; n22; n23; n24; n25] === (if k = 0Z then Some n0 else if k = 1Z then Some n1 else if k = 2Z then Some n2 else if k = 3Z then Some n3 else if k = 4Z then Some n4 else if k = 5Z then Some n5 else if k = 6Z then Some n6 else if k = 7Z then Some n7 else if k = 8Z then Some n8 else if k = 9Z then Some n9 else if k = 10Z then Some n10 else if k = 11Z then Some n11 else if k = 12Z then Some n12 else if k = 13Z then Some n13 else if k = 14Z then Some n14 else if k = 15Z then Some n15 else if k = 16Z then Some n16 else if k = 17Z then Some n17 else if k = 18Z then Some n18 else if k = 19Z then Some n19 else if k = 20Z then Some n20 else if k = 21Z then Some n21 else if k = 22Z then Some n22 else if k = 23Z then Some n23 else if k = 24Z then Some n24 else if k = 25Z then Some n25 else None)} =
  at_step (k - 0Z) n0 [n1; n2; n3; n4; n5; n6; n7; n8; n9; n10; n11; n12; n13; n14; n15; n16; n17; n18; n19; n20; n21; n22; n23; n24; n25]; at_step (k - 1Z) n1 [n2; n3; n4; n5; n6; n7; n8; n9; n10; n11; n12; n13; n14; n15; n16; n17; n18; n19; n20; n21; n22; n23; n24; n25]; at_step (k - 2Z) n2 [n3; n4; n5; n6; n7; n8; n9; n10; n11; n12; n13; n14; n15; n16; n17; n18; n19; n20; n21; n22; n23; n24; n25]; at_step (k - 3Z) n3 [n4; n5; n6; n7; n8; n9; n10; n11; n12; n13; n14; n15; n16; n17; n18; n19; n20; n21; n22; n23; n24; n25]; at_step (k - 4Z) n4 [n5; n6; n7; n8; n9; n10; n11; n12; n13; n14; n15; n16; n17; n18; n19; n20; n21; n22; n23; n24; n25]; at_step (k - 5Z) n5 [n6; n7; n8; n9; n10; n11; n12; n13; n14; n15; n16; n17; n18; n19; n20; n21; n22; n23; n24; n25]; at_step (k - 6Z) n6 [n7; n8; n9; n10; n11; n12; n13; n14; n15; n16; n17; n18; n19; n20; n21; n22; n23; n24; n25]; at_step (k - 7Z) n7 [n8; n9; n10; n11; n12; n13; n14; n15; n16; n17; n18; n19; n20; n21; n22; n23; n24; n25]; at_step (k - 8Z) n8 [n9; n10; n11; n12; n13; n14; n15; n16; n17; n18; n19; n20; n21; n22; n23; n24; n25]; at_step (k - 9Z) n9 [n10; n11; n12; n13; n14; n15; n16; n17; n18; n19; n20; n21; n22; n23; n24; n25]; at_step (k - 10Z) n10 [n11; n12; n13; n14; n15; n16; n17; n18; n19; n20; n21; n22; n23; n24; n25]; at_step (k - 11Z) n11 [n12; n13; n14; n15; n16; n17; n18; n19; n20; n21; n22; n23; n24; n25]; at_step (k - 12Z) n12 [n13; n14; n15; n16; n17; n18; n19; n20; n21; n22; n23; n24; n25]; at_step (k - 13Z) n13 [n14; n15; n16; n17; n18; n19; n20; n21; n22; n23; n24; n25]; at_step (k - 14Z) n14 [n15; n16; n17; n18; n19; n20; n21; n22; n23; n24; n25]; at_step (k - 15Z) n15 [n16; n17; n18; n19; n20; n21; n22; n23; n24; n25]; at_step (k - 16Z) n16 [n17; n18; n19; n20; n21; n22; n23; n24; n25]; at_step (k - 17Z) n17 [n18; n19; n20; n21; n22; n23; n24; n25]; at_step (k - 18Z) n18 [n19; n20; n21; n22; n23; n24; n25]; at_step (k - 19Z) n19 [n20; n21; n22; n23; n24; n25]; at_step (k - 20Z) n20 [n21; n22; n23; n24; n25]; at_step (k - 21Z) n21 [n22; n23; n24; n25]; at_step (k - 22Z) n22 [n23; n24; n25]; at_step (k - 23Z) n23 [n24; n25]; at_step (k - 24Z) n24 [n25]; at_step (k - 25Z) n25 []; name_at_def (k - 26Z) []
let (all_found @ total) (n : t) (w : signs) : {u : unit | (feature_of w === Some n) === (name_at n (names ()) === Some w)} =
  let e = no_letters () in
  let n0 = letter 77 (letter 83 (letter 65 (letter 86 (letter 73 e)))) in
  let n1 = letter 78 (letter 68 (letter 77 (letter 73 e))) in
  let n2 = letter 78 (letter 68 (letter 86 (letter 73 e))) in
  let n3 = letter 78 (letter 68 (letter 87 (letter 73 e))) in
  let n4 = letter 83 (letter 65 (letter 86 (letter 73 e))) in
  let n5 = letter 78 (letter 68 (letter 66 (letter 73 e))) in
  let n6 = letter 78 (letter 68 (letter 73 (letter 73 (letter 66 (letter 55 e))))) in
  let n7 = letter 65 (letter 108 (letter 98 (letter 101 (letter 100 (letter 111 e))))) in
  let n8 = letter 76 (letter 83 (letter 84 e)) in
  let n9 = letter 82 (letter 97 (letter 105 (letter 110 (letter 102 (letter 95 (letter 116 (letter 97 (letter 118 (letter 103 e))))))))) in
  let n10 = letter 82 (letter 111 (letter 111 (letter 116 (letter 77 (letter 111 (letter 105 (letter 115 (letter 116 (letter 95 (letter 105 (letter 110 (letter 115 (letter 116 e))))))))))))) in
  let n11 = letter 83 (letter 111 (letter 105 (letter 108 (letter 77 (letter 111 (letter 105 (letter 48 (letter 95 (letter 49 (letter 48 (letter 99 (letter 109 (letter 95 (letter 105 (letter 110 (letter 115 (letter 116 e))))))))))))))))) in
  let n12 = letter 67 (letter 97 (letter 110 (letter 111 (letter 112 (letter 73 (letter 110 (letter 116 (letter 95 (letter 105 (letter 110 (letter 115 (letter 116 e)))))))))))) in
  let n13 = letter 65 (letter 118 (letter 103 (letter 83 (letter 117 (letter 114 (letter 102 (letter 84 (letter 95 (letter 105 (letter 110 (letter 115 (letter 116 e)))))))))))) in
  let n14 = letter 81 (letter 97 (letter 105 (letter 114 (letter 95 (letter 102 (letter 95 (letter 105 (letter 110 (letter 115 (letter 116 e)))))))))) in
  let n15 = letter 87 (letter 105 (letter 110 (letter 100 (letter 95 (letter 102 (letter 95 (letter 105 (letter 110 (letter 115 (letter 116 e)))))))))) in
  let n16 = letter 80 (letter 115 (letter 117 (letter 114 (letter 102 (letter 95 (letter 102 (letter 95 (letter 105 (letter 110 (letter 115 (letter 116 e))))))))))) in
  let n17 = letter 83 (letter 111 (letter 105 (letter 108 (letter 84 (letter 77 (letter 80 (letter 48 (letter 95 (letter 49 (letter 48 (letter 99 (letter 109 (letter 95 (letter 105 (letter 110 (letter 115 (letter 116 e))))))))))))))))) in
  let n18 = letter 81 (letter 115 (letter 98 (letter 95 (letter 97 (letter 99 (letter 99 e)))))) in
  let n19 = letter 83 (letter 119 (letter 110 (letter 101 (letter 116 (letter 95 (letter 116 (letter 97 (letter 118 (letter 103 e))))))))) in
  let n20 = letter 76 (letter 119 (letter 110 (letter 101 (letter 116 (letter 95 (letter 116 (letter 97 (letter 118 (letter 103 e))))))))) in
  let n21 = letter 81 (letter 103 (letter 95 (letter 116 (letter 97 (letter 118 (letter 103 e)))))) in
  let n22 = letter 81 (letter 104 (letter 95 (letter 116 (letter 97 (letter 118 (letter 103 e)))))) in
  let n23 = letter 81 (letter 108 (letter 101 (letter 95 (letter 116 (letter 97 (letter 118 (letter 103 e))))))) in
  let n24 = letter 83 (letter 87 (letter 100 (letter 111 (letter 119 (letter 110 (letter 95 (letter 102 (letter 95 (letter 116 (letter 97 (letter 118 (letter 103 e)))))))))))) in
  let n25 = letter 84 (letter 97 (letter 105 (letter 114 (letter 95 (letter 102 (letter 95 (letter 105 (letter 110 (letter 115 (letter 116 e)))))))))) in
  names_def (); feature_of_def w; among_all n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14 n15 n16 n17 n18 n19 n20 n21 n22 n23 n24 n25 w; at_all n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14 n15 n16 n17 n18 n19 n20 n21 n22 n23 n24 n25 n
