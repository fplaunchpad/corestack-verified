(* A question about groups: where its numbers stand, from the front in the definition and from the end in the second statement. *)
open Number_spec
open Asked_spec
open Plain
open Plain_groups
open Layout_laws
open Figure_laws

let[@def] counted (b : bytes) : bool = 9 <= count b && counts_right b
(* The two ways to multiply are exact for the numbers of a question. *)
let (times_told @ total) (v : {v : int | 0 <= v && v <= 1_002}) (n : {n : int | 0 <= n && n <= 10_000_000}) :
    {u : unit | Bigint.equal (Bigint.of_int (times v n)) (Bigint.mul (Bigint.of_int v) (Bigint.of_int n)) && stretch v n = times v n && 0 <= times v n && times v n <= 10_020_000_000} =
  times_def v n; stretch_def v n; let u = Bigint.mul (Bigint.of_int v) (Bigint.of_int n) in let _ : {u_ : unit | Bigint.( <= ) 0Z u && Bigint.( <= ) u 10_020_000_000Z} = () in as_int_def u
let (counts_told @ total) (b : {b : bytes | counted b}) :
    {u : unit | many b = pixels b && sorts b = groups b && dates b = images b && 0 <= many b && many b <= 10_000_000 && 1 <= sorts b && sorts b <= 300 && 0 <= dates b && dates b <= 1_000 && 0 <= times (images b) (pixels b) && times (images b) (pixels b) <= 1_000_000_000 && Bigint.equal (Bigint.of_int (times (images b) (pixels b))) (Bigint.mul (whole b 3) (whole b 1))
      && Bigint.equal (whole b 1) (Bigint.of_int (many b)) && Bigint.equal (whole b 2) (Bigint.of_int (sorts b)) && Bigint.equal (whole b 3) (Bigint.of_int (dates b))} =
  counted_def b; counts_right_def b; many_def b; sorts_def b; dates_def b; pixels_def b; groups_def b; images_def b; near_def 0; near_def 1; near_def 10_000_000; near_def 300; near_def 1_000;
  outside_told b 1 0 10_000_000; outside_told b 2 1 300; outside_told b 3 0 1_000; big_def (images b); big_def (pixels b); times_told (images b) (pixels b)
let (wrong_count_told @ total) (b : {b : bytes | 9 <= count b}) : {u : unit | wrong_count b = not (counts_right b)} =
  counts_right_def b; wrong_count_def b; big_def (images b); big_def (pixels b); pixels_def b; groups_def b; images_def b; near_def 0; near_def 1; near_def 10_000_000; near_def 300; near_def 1_000;
  outside_told b 1 0 10_000_000; outside_told b 2 1 300; outside_told b 3 0 1_000

(* {1 The lengths of the lists} *)

let (list_told @ total) (b : {b : bytes | counted b && 9 + groups b <= count b}) (j : {j : int | 0 <= j && j < groups b}) :
    {u : unit | let n = list_length b j in is_all b j = (n = -1) && outside 1Z (whole b (9 + j)) 256Z = not (1 <= n && n <= 256) && (not (n = -1 || (1 <= n && n <= 256)) || Bigint.equal (entries b j) (Bigint.of_int (if n < 0 then 0 else n)))} =
  counts_told b; list_length_def b j; is_all_def b j; entries_def b j; near_def 1; near_def 256; outside_told b (9 + j) 1 256; Number_laws.number_is b (9 + j)
let rec (wrong_list_told @ total) (b : {b : bytes | counted b && 9 + groups b <= count b}) (j : {j : int | 0 <= j && j <= groups b}) : {u : unit | wrong_list b j = not (lengths_right b j)} =
  counts_told b; wrong_list_def b j; lengths_right_def b j; if 0 < j then begin list_told b (j - 1); wrong_list_told b (j - 1) end else ()
[@@decreases let j : int = j in if 0 < j then j else 0]
let[@def] measured (b : bytes) : bool = counted b && 9 + groups b <= count b && lengths_right b (groups b)
let (measured_told @ total) (b : {b : bytes | measured b}) : {u : unit | counted b && 9 + groups b <= count b && lengths_right b (groups b) && 9 + groups b <= weights_start b && weights_start b <= 77_109} =
  measured_def b; counts_told b; weights_start_def b; start_range b (groups b)
let rec (behind_told @ total) (b : {b : bytes | measured b}) (j : {j : int | 0 <= j && j <= groups b}) :
    {u : unit | Bigint.equal (entries_behind b j) (Bigint.of_int (weights_start b - list_start b j)) && as_int (entries_behind b j) = weights_start b - list_start b j && 9 + groups b <= list_start b j && list_start b j <= weights_start b} =
  measured_told b; counts_told b; entries_behind_def b j; weights_start_def b; as_int_def (entries_behind b j);
  if j < groups b then begin list_told b j; length_told b (groups b) j; start_grows b (groups b) j; list_start_def b (j + 1); behind_told b (j + 1) end else ()
[@@decreases let j : int = j in let n : int = groups b in if 0 <= j && j < n then n - j else 0]
let (needed_told @ total) (b : {b : bytes | measured b}) : {u : unit | Bigint.equal (needed b) (Bigint.of_int (image_start b (images b))) && 0 <= image_start b (images b) && image_start b (images b) <= 2_000_000_000} =
  measured_told b; counts_told b; behind_told b 0; list_start_def b 0; needed_def b; image_start_def b (images b)

(* {1 Pixels, classes and images} *)

let[@def] shaped (b : bytes) : bool = measured b && Iarray.length b = 8 * image_start b (images b)
let (shaped_told @ total) (b : {b : bytes | shaped b}) :
    {u : unit | let n = pixels b in let t = images b in let c = count b in let all = times t n in measured b && c = weights_start b + 2 * n + all && classes_start b = weights_start b + n && image_start b 0 = weights_start b + 2 * n
      && many b = n && dates b = t && sorts b = groups b && 0 <= n && n <= 10_000_000 && 0 <= t && t <= 1_000 && 0 <= all && all <= 1_000_000_000 && 10 <= weights_start b && weights_start b <= 77_109} =
  shaped_def b; measured_told b; counts_told b; needed_told b; count_def b; image_start_def b (images b); image_start_def b 0; classes_start_def b; times_told 0 (pixels b); times_told (images b) (pixels b)
(* [t] of [all] images, each of [n] numbers. *)
let (times_less @ total) (t : {t : int | 0 <= t && t <= 1_002}) (all : {a : int | t <= a && a <= 1_002}) (n : {n : int | 0 <= n && n <= 10_000_000}) : {u : unit | times (all - t) n = times all n - times t n && 0 <= times t n && times t n <= times all n} =
  times_told t n; times_told all n; times_told (all - t) n
let (one_time @ total) (n : {n : int | 0 <= n && n <= 10_000_000}) : {u : unit | times 1 n = n && times 2 n = 2 * n} = times_told 1 n; times_told 2 n
let (weight_place @ total) (b : {b : bytes | shaped b}) (i : {i : int | 0 <= i && i < pixels b}) : {u : unit | let k = weights_start b + i in weight_at b i = whole b k && 0 <= k && k < count b} =
  shaped_told b; weight_at_def b i; let t = images b in let n = pixels b in times_less t (t + 2) n; one_time n; times_told (t + 2) n
let (class_place @ total) (b : {b : bytes | shaped b}) (i : {i : int | 0 <= i && i < pixels b}) : {u : unit | let k = classes_start b + i in class_at b i = whole b k && 0 <= k && k < count b} =
  shaped_told b; class_at_def b i; let t = images b in let n = pixels b in times_less t (t + 1) n; one_time n; times_told (t + 1) n
let (value_place @ total) (b : {b : bytes | shaped b}) (t : {t : int | 0 <= t && t < images b}) (i : {i : int | 0 <= i && i < pixels b}) :
    {u : unit | let k = image_start b t + i in let past = times t (pixels b) + i in value_at b t i = whole b k && 0 <= k && k < count b && k - image_start b 0 = past && 0 <= past && past < times (images b) (pixels b)} =
  shaped_told b; value_at_def b t i; image_start_def b t; let a = images b in let n = pixels b in times_less t a n; times_told (a - t) n; times_less (t + 1) a n; times_less t (t + 1) n; one_time n
let (entry_place @ total) (b : {b : bytes | shaped b}) (j : {j : int | 0 <= j && j < groups b}) (e : {e : int | 0 <= e && e < list_length b j}) : {u : unit | let k = list_start b j + e in entry_at b j e = whole b k && 9 + groups b <= k && k < weights_start b && weights_start b <= count b} =
  shaped_told b; measured_told b; counts_told b; behind_told b j; entry_at_def b j e; length_told b (groups b) j; start_grows b (groups b) j; weights_start_def b;
  let t = images b in let n = pixels b in times_less t (t + 2) n; one_time n; times_told (t + 2) n
