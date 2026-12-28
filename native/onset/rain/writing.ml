(* Long numbers are written 18 digits at a time, so that there is one long division for 18 digits. The characters are those of [Digits]. *)

let[@def] rec power (k : int) : Bigint.t = if 0 < k then Bigint.mul 10Z (power (k - 1)) else 1Z
[@@decreases let k : int = k in if 0 < k then k else 0]

let[@def] last (v : Bigint.t) = 48 + (match Bigint.to_int_opt (Bigint.modulo v 10Z) with Some d -> d | None -> 0)

(* The last [k] digits of [r], with zeros in front, and then [rest]. *)
let[@def] rec padded (k : int) (r : Bigint.t) (rest : Digits.text) : Digits.text = if 0 < k then padded (k - 1) (Bigint.div r 10Z) (last r :: rest) else rest
[@@decreases let k : int = k in if 0 < k then k else 0]
let rec (pad @ total) (k : int) (r : {r : int | 0 <= r}) (rest : Digits.text) : {t : Digits.text | t === padded k (Bigint.of_int r) rest} =
  ghost_ (padded_def k (Bigint.of_int r) rest; last_def (Bigint.of_int r));
  if 0 < k then pad (k - 1) (Int.Refined.div r 10) ((48 + Int.Refined.rem r 10) :: rest) else rest
[@@decreases let k : int = k in if 0 < k then k else 0]

let rec (power_up @ total) (k : {k : int | 0 <= k}) : {u : unit | Bigint.( <= ) 1Z (power k)} = power_def k; if 0 < k then power_up (k - 1) else ()
[@@decreases let k : int = k in k]

let rec (in_two @ total) (k : {k : int | 0 <= k}) (q : {q : Bigint.t | Bigint.( < ) 0Z q}) (r : {r : Bigint.t | Bigint.( <= ) 0Z r && Bigint.( < ) r (power k)}) (rest : Digits.text) :
    {u : unit | Digits.digits (Bigint.add (Bigint.mul q (power k)) r) rest === Digits.digits q (padded k r rest) && Bigint.( <= ) 1Z (power k)} =
  power_def k; padded_def k r rest;
  if 0 < k then begin
    let p = power (k - 1) in let v = Bigint.add (Bigint.mul q (Bigint.mul 10Z p)) r in
    power_up (k - 1);
    in_two (k - 1) q (Bigint.div r 10Z) (last r :: rest);
    let turn (q : Bigint.t) (p : Bigint.t) : {u : unit | Bigint.mul q (Bigint.mul 10Z p) = Bigint.mul 10Z (Bigint.mul q p)} = () in
    let more (q : {q : Bigint.t | Bigint.( < ) 0Z q}) (p : {p : Bigint.t | Bigint.( <= ) 1Z p}) : {u : unit | Bigint.( <= ) 1Z (Bigint.mul q p)} = () in
    turn q p; more q p; last_def r; Digits.digits_def v rest
  end else ()
[@@decreases let k : int = k in k]

let (eighteen @ total) () : {u : unit | power 18 = 1_000_000_000_000_000_000Z} =
  power_def 18; power_def 17; power_def 16; power_def 15; power_def 14; power_def 13; power_def 12; power_def 11; power_def 10; power_def 9; power_def 8; power_def 7; power_def 6; power_def 5; power_def 4; power_def 3;
  power_def 2; power_def 1; power_def 0

let rec (digits @ total) (v : {v : Bigint.t | Bigint.( <= ) 0Z v}) (rest : Digits.text) : {t : Digits.text | t === Digits.digits v rest} =
  let big = 1_000_000_000_000_000_000Z in
  if Bigint.( < ) v big then (match Bigint.to_int_opt v with Some n -> Digits.small_digits n rest | None -> Digits.digits v rest)
  else begin
    let q = Bigint.div v big in let r = Bigint.sub v (Bigint.mul q big) in
    ghost_ (eighteen (); in_two 18 q r rest);
    match Bigint.to_int_opt r with
    | Some r -> digits q (pad 18 r rest)
    | None -> digits q (padded 18 r rest)
  end
[@@decreases if Bigint.( < ) v 0Z then 0Z else v]

let (write @ total) (v : Bigint.t) (rest : Digits.text) : {t : Digits.text | t === Digits.written v rest} =
  ghost_ (Digits.written_def v rest);
  if Bigint.( < ) v 0Z then begin let l = digits (Bigint.neg v) rest in 45 :: l end else digits v rest
