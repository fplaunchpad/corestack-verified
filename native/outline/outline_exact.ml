(* The numbers of the files as whole numbers, without rounding.

   A file has a coordinate as a binary number m * 2^e (shapefile, GeoTIFF) or as a decimal
   n / 10^k (GeoJSON). Both are whole multiples of one unit, 1 / (2^100 * 5^20) of a
   degree. A number that is not a multiple of it is refused, and never rounded. *)
open Bigint
open Outline_spec

type exponent = {k : int | of_int k >= 0Z && of_int k <= 300Z}

let[@def] rec power (b : number) (k : int) : number =
  if Stdlib.( < ) 0 k then b * power b (Stdlib.( - ) k 1) else 1Z
[@@decreases let k : int = k in if Stdlib.( < ) 0 k then k else 0]

(* How many units a degree has. *)
let[@def] degree (u : unit) = power 2Z 100 * power 5Z 20

let rec (powers @ total) (b : number) (i : exponent) (j : exponent) :
    {u : unit | power b (Stdlib.( + ) i j) = power b i * power b j} =
  power_def b i; power_def b (Stdlib.( + ) i j);
  if Stdlib.( < ) 0 i then begin
    let i1 = Stdlib.( - ) i 1 in
    powers b i1 j;
    let regroup (b : number) (p : number) (q : number) : {u : unit | b * (p * q) = (b * p) * q} = () in
    regroup b (power b i1) (power b j)
  end else ()
[@@decreases let i : int = i in i]

let rec (tens @ total) (k : exponent) : {u : unit | power 10Z k = power 2Z k * power 5Z k} =
  power_def 10Z k; power_def 2Z k; power_def 5Z k;
  if Stdlib.( < ) 0 k then begin
    let k1 = Stdlib.( - ) k 1 in
    tens k1;
    let regroup (p : number) (q : number) : {u : unit | 10Z * (p * q) = (2Z * p) * (5Z * q)} = () in
    regroup (power 2Z k1) (power 5Z k1)
  end else ()
[@@decreases let k : int = k in k]

(* [v] units are m * 2^e degrees. *)
let[@def] is_binary (m : int) (e : int) (v : number) =
  if Stdlib.( < ) e 0 then v * power 2Z (Stdlib.( ~- ) e) = of_int m * degree ()
  else v = of_int m * power 2Z e * degree ()

(* [v] units are n / 10^k degrees. *)
let[@def] is_decimal (n : int) (k : int) (v : number) = v * power 10Z k = of_int n * degree ()

let (of_binary @ total) (m : int) (e : int) :
    {o : number option | match o with
      | Some v -> is_binary m e v
      | None -> of_int e < -100Z || of_int e > 100Z} =
  if Stdlib.( || ) (Stdlib.( < ) e (-100)) (Stdlib.( < ) 100 e) then None
  else if Stdlib.( < ) e 0 then begin
    let i : exponent = Stdlib.( + ) 100 e in let j : exponent = ghost_ (Stdlib.( ~- ) e) in
    let v = of_int m * power 2Z i * power 5Z 20 in
    ghost_ (is_binary_def m e v; degree_def (); powers 2Z i j;
            let regroup (m : number) (p : number) (q : number) (f : number) :
                {u : unit | (m * p * f) * q = m * ((p * q) * f)} = () in
            regroup (of_int m) (power 2Z i) (power 2Z j) (power 5Z 20));
    Some v
  end else begin
    let v = of_int m * power 2Z e * degree () in ghost_ (is_binary_def m e v); Some v
  end

let (of_decimal @ total) (n : int) (k : int) :
    {o : number option | match o with
      | Some v -> is_decimal n k v
      | None -> of_int k < 0Z || of_int k > 20Z} =
  if Stdlib.( || ) (Stdlib.( < ) k 0) (Stdlib.( < ) 20 k) then None
  else begin
    let k : exponent = k in
    let i : exponent = Stdlib.( - ) 100 k in let j : exponent = Stdlib.( - ) 20 k in
    let v = of_int n * power 2Z i * power 5Z j in
    ghost_ (is_decimal_def n k v; degree_def (); powers 2Z i k; powers 5Z j k; tens k;
            let regroup (n : number) (p : number) (q : number) (a : number) (b : number) :
                {u : unit | (n * p * q) * (a * b) = n * ((p * a) * (q * b))} = () in
            regroup (of_int n) (power 2Z i) (power 5Z j) (power 2Z k) (power 5Z k));
    Some v
  end

(* One number in two forms has one value. *)
let (same_value @ total) (m : int) (e : {e : int | of_int e >= -300Z}) (v : {v : number | is_binary m e v}) (w : {w : number | is_binary m e w}) :
    {u : unit | v = w} =
  is_binary_def m e v; is_binary_def m e w;
  if Stdlib.( < ) e 0 then begin
    let k : exponent = Stdlib.( ~- ) e in
    let rec positive (k : exponent) : {u : unit | power 2Z k > 0Z} =
      power_def 2Z k; if Stdlib.( < ) 0 k then positive (Stdlib.( - ) k 1) else ()
    [@@decreases let k : int = k in k] in
    positive k;
    Outline_laws.signs (v - w) (power 2Z k);
    let share (v : number) (w : number) (p : number) : {u : unit | (v - w) * p = v * p - w * p} = () in
    share v w (power 2Z k)
  end else ()

(* {1 The two forms} *)

(* n degrees are n times [degree ()] units in both forms. *)
let (whole_degrees @ total) (n : int) (v : number) :
    {u : unit | is_binary n 0 v === (v = of_int n * degree ()) && is_decimal n 0 v === (v = of_int n * degree ())} =
  is_binary_def n 0 v; is_decimal_def n 0 v; power_def 2Z 0; power_def 10Z 0

(* The same digits with one more decimal place are a tenth of the number. *)
let (one_place_more @ total) (n : int) (k : {k : int | of_int k >= 0Z && of_int k < 20Z}) (v : number) :
    {u : unit | is_decimal n (Stdlib.( + ) k 1) v === is_decimal n k (10Z * v)} =
  let j = Stdlib.( + ) k 1 in
  is_decimal_def n j v; is_decimal_def n k (10Z * v); power_def 10Z j;
  let regroup (v : number) (p : number) : {u : unit | v * (10Z * p) = (10Z * v) * p} = () in
  regroup v (power 10Z k)

(* An exponent one lower is half of the number. *)
let (one_step_finer @ total) (m : int) (e : {e : int | of_int e > -300Z && of_int e <= 300Z}) (v : number) :
    {u : unit | is_binary m (Stdlib.( - ) e 1) v === is_binary m e (2Z * v)} =
  let d = Stdlib.( - ) e 1 in
  is_binary_def m d v; is_binary_def m e (2Z * v);
  if Stdlib.( <= ) e 0 then begin
    let regroup (v : number) (p : number) : {u : unit | v * (2Z * p) = (2Z * v) * p} = () in
    power_def 2Z 0; power_def 2Z (Stdlib.( ~- ) d); regroup v (power 2Z (Stdlib.( ~- ) e))
  end else begin
    let regroup (m : number) (p : number) (d : number) : {u : unit | m * (2Z * p) * d = 2Z * (m * p * d)} = () in
    power_def 2Z e; regroup (of_int m) (power 2Z d) (degree ())
  end

(* Neither is refused with an exponent from -100 to 100, or with up to 20 places. *)
let (taken @ total) (m : int) (e : {e : int | of_int e >= -100Z && of_int e <= 100Z})
    (n : int) (k : {k : int | of_int k >= 0Z && of_int k <= 20Z}) : {b : bool | b} =
  match of_binary m e, of_decimal n k with
  | Some _, Some _ -> true
  | _ -> (let _never : {u : unit | false} = () in false)
