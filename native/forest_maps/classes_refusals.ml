(* Program B: what is refused, a second time. An accepted file has no fault, a refused one has one of the kind that is said and none of a lower
   rank. *)
open Bytes_spec
open Bytes_laws
open Classes_spec
open Classes
open Classes_program
open Classes_laws

module Fault = struct
  type fault =
    | Short             (* fewer than four numbers *)
    | Bad_number of int (* the number at this place of the four *)
    | Bad_length
    | Bad_risk of int   (* the pixel *)
    | Bad_use of int
    | Over of int       (* a risk in use above a top that is given *)
    | Nothing of int    (* this pixel has a known risk and is used, and no such risk is above 0, and there is no top *)

  let[@def] fits (b : bytes) (k : int) =
    let v = Says.first b k in let within (lo : Bigint.t) (hi : Bigint.t) = Bigint.( <= ) lo v && Bigint.( <= ) v hi in
    if k = 0 then within 1Z 1_000_000_000Z else if k = 1 then Bigint.equal v (Says.first b 0) else if k = 2 then within 1Z 60Z else within 0Z 1_000_000_000Z
  (* How many pixels there are by the first number, or 0 when it is none that is allowed. *)
  let[@def] many (b : bytes) = if fits b 0 then (match Bigint.to_int_opt (Says.first b 0) with Some n -> n | None -> 0) else 0
  let[@def] on (b : bytes) (i : int) = 0 <= i && i < many b
  (* The number of used risks above 0 among pixel [i] and those after it. *)
  let[@def] rec above_zero (b : bytes) (n : int) (i : int) : Bigint.t = if 0 <= i && i < n then Bigint.add (if in_use b n i && 0 < risk_at b i then 1Z else 0Z) (above_zero b n (i + 1)) else 0Z
  [@@decreases let i : int = i in let n : int = n in if 0 <= i && i < n then n - i else 0]
  let[@def] wrong (b : bytes) (f : fault) =
    if Iarray.length b < 32 then (match f with Short -> true | _ -> false)
    else match f with
      | Short -> false
      | Bad_number k -> 0 <= k && k <= 3 && not (fits b k)
      | Bad_length -> not (Bigint.equal (Bigint.of_int (Iarray.length b)) (Bigint.( + ) 32Z (Bigint.( * ) 8Z (Says.first b 0))))
      | Bad_risk i -> on b i && not (-2 < risk_at b i && risk_at b i < 1_000_000_001)
      | Bad_use i -> on b i && not (-1 < use_at b (many b) i && use_at b (many b) i < 2)
      | Over i -> on b i && in_use b (many b) i && Bigint.( < ) 0Z (Says.first b 3) && Bigint.( < ) (Says.first b 3) (Bigint.of_int (risk_at b i))
      | Nothing i -> on b i && in_use b (many b) i && Bigint.equal (Says.first b 3) 0Z && Bigint.equal (above_zero b (many b) 0) 0Z
  let[@def] rank (f : fault) = match f with Short -> 0 | Bad_number k -> 1 + k | Bad_length -> 5 | Bad_risk _ -> 6 | Bad_use _ -> 7 | Over _ -> 8 | Nothing _ -> 9
  let[@def] rank_said (why : reason) = match why with Short -> 0 | Pixels -> 1 | Lengths -> 2 | Classes -> 3 | Top -> 4 | Length -> 5 | Risk -> 6 | Use -> 7 | Above -> 8 | Zero -> 9
end
open Fault

let (number_fits @ total) (b : {b : bytes | 32 <= Iarray.length b}) :
    {u : unit | fits b 0 = (1 <= risks b && risks b <= 1_000_000_000) && (not (fits b 0) || fits b 1 = (uses b = risks b)) && fits b 2 = (1 <= classes b && classes b <= 60) && fits b 3 = (0 <= top b && top b <= 1_000_000_000)
      && (not (fits b 0) || (many b = risks b && Says.first b 0 = Bigint.of_int (risks b))) && (not (fits b 3) || Says.first b 3 = Bigint.of_int (top b))} =
  fits_def b 0; fits_def b 1; fits_def b 2; fits_def b 3; many_def b; risks_def b; uses_def b; classes_def b; top_def b; head_is b 0; head_is b 1; head_is b 2; head_is b 3;
  held_def (Says.first b 0); held_def (Says.first b 1); held_def (Says.first b 2); held_def (Says.first b 3)

let rec (count_from @ total) (b : bytes) (n : int) (i : {i : int | 0 <= i}) : {u : unit | Bigint.( <= ) 0Z (above_zero b n i)} = above_zero_def b n i; if i < n then count_from b n (i + 1) else ()
[@@decreases let i : int = i in let n : int = n in if 0 <= i && i < n then n - i else 0]
let rec (counted @ total) (b : bytes) (n : int) (i : {i : int | 0 <= i && i < n && in_use b n i && 0 < risk_at b i}) (k : {k : int | 0 <= k && k <= i}) : {u : unit | Bigint.( < ) 0Z (above_zero b n k)} =
  above_zero_def b n k; count_from b n (k + 1); if k = i then () else counted b n i (k + 1)
[@@decreases let k : int = k in let i : int = i in if k < i then i - k else 0]
let rec (none_counted @ total) (b : laid) (k : {k : int | 0 <= k && k <= risks b && largest b (risks b) = 0}) : {u : unit | above_zero b (risks b) k = 0Z} =
  above_zero_def b (risks b) k; if k < risks b then begin pixel_is b k; (if counts b k then none_larger b (risks b) k else ()); none_counted b (k + 1) end else ()
[@@decreases let k : int = k in let n : int = risks b in if 0 <= k && k < n then n - k else 0]
let rec (bad_risk @ total) (b : bytes) (n : {n : int | not (risks_right b n)}) : {i : int | 0 <= i && i < n && not (-1 <= risk b i && risk b i <= 1_000_000_000)} =
  risks_right_def b n; if n <= 0 then 0 else if -1 <= risk b (n - 1) && risk b (n - 1) <= 1_000_000_000 then bad_risk b (n - 1) else n - 1
[@@decreases let n : int = n in if 0 < n then n else 0]
let rec (bad_use @ total) (b : bytes) (n : {n : int | not (uses_right b n)}) : {i : int | 0 <= i && i < n && not (use b i = 0 || use b i = 1)} =
  uses_right_def b n; if n <= 0 then 0 else if use b (n - 1) = 0 || use b (n - 1) = 1 then bad_use b (n - 1) else n - 1
[@@decreases let n : int = n in if 0 < n then n else 0]

let (nothing_wrong @ total) (b : accepted) (f : fault) : {u : unit | not (wrong b f)} =
  accepted b; number_fits b; wrong_def b f;
  match f with
  | Bad_risk i -> on_def b i; if on b i then begin pixel_is b i; each_risk b (risks b) i end else ()
  | Bad_use i -> on_def b i; if on b i then begin pixel_is b i; each_use b (risks b) i end else ()
  | Over i -> on_def b i; if on b i && in_use b (many b) i then begin pixel_is b i; none_larger b (risks b) i end else ()
  | Nothing i -> on_def b i; if on b i && in_use b (many b) i then begin
      pixel_is b i; none_larger b (risks b) i; counts_def b i; if top b = 0 then begin let k = largest_place b (risks b) in pixel_is b k; counted b (risks b) k 0 end else () end else ()
  | _ -> ()

let (something_wrong @ total) (b : bytes) (why : {w : reason | refused b === Some w}) : {f : fault | wrong b f && rank f = rank_said why} =
  refused_def b; rank_said_def why;
  let yes (f : {f : fault | wrong b f && rank f = rank_said why}) : {f : fault | wrong b f && rank f = rank_said why} = f in
  if Iarray.length b < 32 then begin wrong_def b Short; rank_def Short; yes Short end
  else begin
    number_fits b; let number (k : {k : int | 0 <= k && k <= 3 && not (fits b k)}) : {f : fault | wrong b f && rank f = 1 + k} = wrong_def b (Bad_number k); rank_def (Bad_number k); Bad_number k in
    if not (fits b 0) then number 0 else if not (fits b 1) then number 1 else if not (fits b 2) then number 2 else if not (fits b 3) then number 3
    else begin
      let n = risks b in
      if Iarray.length b <> 32 + 8 * n then begin wrong_def b Bad_length; rank_def Bad_length; Bad_length end
      else if not (risks_right b n) then begin let i = bad_risk b n in let f = Bad_risk i in pixel_is b i; on_def b i; wrong_def b f; rank_def f; f end
      else if not (uses_right b n) then begin let i = bad_use b n in let f = Bad_use i in pixel_is b i; on_def b i; wrong_def b f; rank_def f; f end
      else begin
        let i = largest_place b n in pixel_is b i; on_def b i;
        if top b <> 0 then begin let f = Over i in wrong_def b f; rank_def f; f end
        else begin let f = Nothing i in none_counted b 0; wrong_def b f; rank_def f; f end end end end

let (first_told @ total) (b : bytes) (why : {w : reason | refused b === Some w}) (f : {f : fault | wrong b f}) : {u : unit | rank_said why <= rank f} =
  refused_def b; rank_said_def why; rank_def f; wrong_def b f;
  if 32 <= Iarray.length b then begin
    number_fits b;
    match f with
    | Bad_risk i -> on_def b i; if fits b 0 && Iarray.length b = 32 + 8 * risks b && risks_right b (risks b) then begin pixel_is b i; each_risk b (risks b) i end else ()
    | Bad_use i -> on_def b i; if fits b 0 && Iarray.length b = 32 + 8 * risks b && uses_right b (risks b) then begin pixel_is b i; each_use b (risks b) i end else ()
    | Over i -> on_def b i; if fits b 0 && Iarray.length b = 32 + 8 * risks b then begin pixel_is b i; none_larger b (risks b) i end else ()
    | _ -> () end
  else ()
