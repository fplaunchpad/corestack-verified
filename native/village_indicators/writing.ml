(* The numbers of a line written with machine numbers where they are small. *)
open Text_spec

let[@def] small (n : int) : bool = 0 <= n && n <= 1_000_000_000_000_000
let[@def] tenth (n : int) : int = Int.Refined.div n 10
let[@def] unit_of (n : int) : int = Int.Refined.rem n 10
let (tens @ total) (n : {n : int | small n}) : {u : unit | let q = tenth n in let r = unit_of n in
    small q && (10 <= n || q = 0) && q <= n && (n = 0 || q < n) && 0 <= r && r <= 9 && Bigint.of_int q = Bigint.div (Bigint.of_int n) 10Z && Bigint.of_int r = Bigint.modulo (Bigint.of_int n) 10Z} =
  small_def n; small_def (tenth n); tenth_def n; unit_of_def n
let rec (small_digits @ total) (n : {n : int | small n}) (rest : text) : {t : text | t === digits (Bigint.of_int n) rest} =
  ghost_ (digits_def (Bigint.of_int n) rest; last_digit_def (Bigint.of_int n); tens n; small_def n);
  let r = unit_of n in
  if n < 10 then 48 + r :: rest else small_digits (tenth n) (48 + r :: rest)
[@@decreases let n : int = n in if n < 0 then 0 else n]
let (number @ total) (v : Bigint.t) (rest : text) : {t : text | t === written v rest} =
  ghost_ (written_def v rest);
  if Bigint.( <= ) 0Z v && Bigint.( <= ) v 1_000_000_000_000_000Z then
    (match Bigint.to_int_opt v with Some n -> ghost_ (small_def n); small_digits n rest | None -> written v rest)
  else if Bigint.( <= ) (-1_000_000_000_000_000Z) v && Bigint.( < ) v 0Z then
    (match Bigint.to_int_opt (Bigint.neg v) with Some n -> ghost_ (small_def n); 45 :: small_digits n rest | None -> written v rest)
  else written v rest
let rec (line @ total) (l : Bigint.t list) : {t : text | t === line_text l} =
  ghost_ (line_text_def l); match l with [] -> [ 10 ] | v :: later -> (match later with [] -> number v [ 10 ] | _ -> number v (32 :: line later))
