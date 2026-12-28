(* Section 5: the class of every whole distance below N, once, with exact powers. Each pixel then
   looks its class up. d^29 has up to 482 bits, so the powers are [Bigint]. *)
open Risk_spec

let[@def] limit (far : int) (i : int) : Bigint.t = Bigint.mul (power (Bigint.of_int far) (29 - i)) (power 25Z i)

(* The right sides of the comparison for the limits [i] to 29. *)
let[@def] rec limits (far : int) (i : int) : Bigint.t list = if i <= 29 then limit far i :: limits far (i + 1) else []
[@@decreases let i : int = i in -1 - i]

let rec (raise @ total) (x : Bigint.t) (e : {e : int | 0 <= e}) : {p : Bigint.t | p = power x e} =
  ghost_ (power_def x e);
  if e = 0 then 1Z else Bigint.mul x (raise x (e - 1))
[@@decreases let e : int = e in e]

let rec (make_limits @ total) (far : int) (i : {i : int | 1 <= i && i <= 30}) : {l : Bigint.t list | l === limits far i} =
  ghost_ (limits_def far i);
  if i = 30 then []
  else begin
    ghost_ (limit_def far i);
    Bigint.mul (raise (Bigint.of_int far) (29 - i)) (raise 25Z i) :: make_limits far (i + 1)
  end
[@@decreases let i : int = i in 30 - i]

let rec (walk @ total) (far : int) (d : int) (p : {p : Bigint.t | p = power (Bigint.of_int d) 29}) (i : {i : int | 1 <= i && i <= 29})
    (l : {l : Bigint.t list | l === limits far i}) : {j : int | j = first_limit far d i} =
  ghost_ (first_limit_def far d i; limits_def far i; reaches_def far i d; limit_def far i);
  match l with
  | [] -> 29
  | h :: t -> if i = 29 then 29 else if p >= h then i else walk far d p (i + 1) t
[@@decreases let i : int = i in 30 - i]

let[@def] class_is : int -> (int -> int -> bool) @ total stateless = fun far d c -> c = class_of far d

type distances = {far : int | 0 <= far && far <= 200_000}

(* The classes of the distances 0 to [far - 1]. [t] gives an array of the wanted length. *)
let (classes @ total) (far : distances) (t : {t : column | Iarray.length t = far}) :
    {c : column | Iarray.length c = far && Fill.every (class_is far) c 0 far} =
  let l = make_limits far 1 in
  Fill.tabulate (class_is far) far (fun d ->
    let c = walk far d (raise (Bigint.of_int d) 29) 1 l + 1 in
    ghost_ (class_is_def far d c; class_of_def far d);
    c) t

let[@inline] (class_at @ total) (far : distances) (c : {c : column | Iarray.length c = far && Fill.every (class_is far) c 0 far})
    (d : {d : int | 0 <= d}) : {k : int | k = class_of far d} =
  if d >= far then begin ghost_ (class_of_def far d); 1 end
  else begin
    let k = Iarray.Refined.get c d in
    ghost_ (Fill.every_at (class_is far) c d 0 far; class_is_def far d k);
    k
  end

(* {1 Laws} *)

let rec (first_limit_range @ total) (far : int) (d : int) (i : {i : int | 1 <= i && i <= 29}) :
    {u : unit | i <= first_limit far d i && first_limit far d i <= 29} =
  ghost_ (first_limit_def far d i; if i = 29 then () else first_limit_range far d (i + 1))
[@@decreases let i : int = i in 30 - i]

let (class_range @ total) (far : int) (d : int) : {u : unit | 1 <= class_of far d && class_of far d <= 30} =
  ghost_ (class_of_def far d; first_limit_range far d 1)

let rec (power_grows @ total) (x : {x : Bigint.t | 0Z <= x}) (y : {y : Bigint.t | x <= y}) (e : {e : int | 0 <= e}) :
    {u : unit | 0Z <= power x e && power x e <= power y e} =
  ghost_ (power_def x e; power_def y e;
    if e = 0 then () else begin
      power_grows x y (e - 1);
      let p = power x (e - 1) in
      let q = power y (e - 1) in
      let _ : {u : unit | Bigint.mul x p <= Bigint.mul x q} = () in
      let _ : {u : unit | Bigint.mul x q <= Bigint.mul y q} = () in
      ()
    end)
[@@decreases let e : int = e in e]

let (reaches_grows @ total) (far : int) (i : int) (d : {d : int | 0 <= d}) (e : {e : int | d <= e}) :
    {u : unit | not (reaches far i d) || reaches far i e} =
  ghost_ (reaches_def far i d; reaches_def far i e; power_grows (Bigint.of_int d) (Bigint.of_int e) 29)

let rec (first_limit_falls @ total) (far : int) (d : {d : int | 0 <= d}) (e : {e : int | d <= e}) (i : {i : int | 1 <= i && i <= 29}) :
    {u : unit | first_limit far e i <= first_limit far d i} =
  ghost_ (first_limit_def far d i; first_limit_def far e i; first_limit_range far d i; reaches_grows far i d e;
    if i = 29 then () else first_limit_falls far d e (i + 1))
[@@decreases let i : int = i in 30 - i]

(* The class never grows with the distance. *)
let (class_falls @ total) (far : int) (d : {d : int | 0 <= d}) (e : {e : int | d <= e}) : {u : unit | class_of far e <= class_of far d} =
  ghost_ (class_of_def far d; class_of_def far e; class_range far d; first_limit_falls far d e 1)

(* From 25 m on every distance reaches limit 29, so there is always a class whose limit is reached. *)
let (last_limit @ total) (far : int) (d : {d : int | 25 <= d}) : {u : unit | reaches far 29 d} =
  ghost_ (reaches_def far 29 d; power_def (Bigint.of_int far) 0; power_grows 25Z (Bigint.of_int d) 29)

let rec (first_limit_first @ total) (far : int) (d : {d : int | 25 <= d}) (i : {i : int | 1 <= i && i <= 29}) (j : {j : int | i <= j && j <= 29}) :
    {u : unit | reaches far (first_limit far d i) d && (if j < first_limit far d i then not (reaches far j d) else true)} =
  ghost_ (first_limit_def far d i; last_limit far d;
    if i = 29 || reaches far i d then () else first_limit_first far d (i + 1) (if j = i then 29 else j))
[@@decreases let i : int = i in 30 - i]

(* Class i + 1 below N: the distance reaches limit i, and no limit j before it. *)
let (class_is_first @ total) (far : int) (d : {d : int | 25 <= d && d < far}) (j : {j : int | 1 <= j && j <= 29}) :
    {u : unit | 2 <= class_of far d && reaches far (class_of far d - 1) d && (if j < class_of far d - 1 then not (reaches far j d) else true)} =
  ghost_ (class_of_def far d; first_limit_range far d 1; first_limit_first far d 1 j)

(* {2 The limits in the words of the rule}  Limit 0 is N, limit 29 is 25, and each limit is the same
   fraction of the one before. Together they leave no other limits. *)

let rec (power_rises @ total) (x : {x : Bigint.t | 0Z <= x}) (y : {y : Bigint.t | x < y}) (e : {e : int | 1 <= e}) :
    {u : unit | 0Z <= power x e && power x e < power y e} =
  ghost_ (power_def x e; power_def y e;
    if e = 1 then begin power_def x 0; power_def y 0 end else begin
      power_rises x y (e - 1);
      let p = power x (e - 1) in
      let q = power y (e - 1) in
      let _ : {u : unit | Bigint.mul x p <= Bigint.mul x q} = () in
      let _ : {u : unit | Bigint.mul x q < Bigint.mul y q} = () in
      ()
    end)
[@@decreases let e : int = e in e]

let (both_ends @ total) (far : {far : int | 0 <= far}) (d : {d : int | 0 <= d}) :
    {u : unit | reaches far 0 d = (far <= d) && reaches far 29 d = (25 <= d)} =
  ghost_ (reaches_def far 0 d; reaches_def far 29 d; power_def 25Z 0; power_def (Bigint.of_int far) 0;
    let x = Bigint.of_int d in
    let n = Bigint.of_int far in
    (if far <= d then power_grows n x 29 else power_rises x n 29);
    if 25 <= d then power_grows 25Z x 29 else power_rises x 25Z 29)

(* What d^29 is compared with, so the 29th power of a limit: from one limit to the next it changes by
   the factor 25 / N, for every limit. *)
let (even_steps @ total) (far : int) (d : int) (i : {i : int | 0 <= i && i <= 28}) :
    {u : unit | reaches far i d = (power (Bigint.of_int d) 29 >= limit far i)
      && Bigint.mul (limit far (i + 1)) (Bigint.of_int far) = Bigint.mul (limit far i) 25Z} =
  ghost_ (reaches_def far i d; limit_def far i; limit_def far (i + 1);
    let n = Bigint.of_int far in
    power_def n (29 - i); power_def 25Z (i + 1);
    let p = power n (28 - i) in
    let q = power 25Z i in
    let _ : {u : unit | limit far i = Bigint.mul (Bigint.mul n p) q} = () in
    let _ : {u : unit | limit far (i + 1) = Bigint.mul p (Bigint.mul 25Z q)} = () in
    ())
