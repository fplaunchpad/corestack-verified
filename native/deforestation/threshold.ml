(* Sections 2 to 4: the check of the inputs, the losses and the threshold. *)
open Values
open Risk_spec

type natural = {n : int | 0 <= n}

(* {1 The inputs} *)

let[@inline] (year_ok @ total) (state : int) (distance : int) : {b : bool | b = year_fits state distance} =
  ghost_ (year_fits_def state distance);
  if state = 1 then 25 <= distance && distance <= 100_000 else if state = 0 then distance = 0 else state = -1

let[@inline] (pixel_ok @ total) (m : maps) (i : int) (v : int) : {b : bool | b = pixel_fits m i v} =
  ghost_ (pixel_fits_def m i v);
  v = 0
  || (v = 1 && (let g = get m.division i in 0 <= g && g <= 999)
      && year_ok (get m.s1 i) (get m.d1 i) && year_ok (get m.s2 i) (get m.d2 i) && year_ok (get m.s3 i) (get m.d3 i))

(* From the last pixel to the first. *)
let rec (pixels_ok @ total) (m : maps) (i : {i : int | 0 <= i && i <= size m && Fill.every (pixel_fits m) m.inside i (size m)}) :
    {b : bool | b = Fill.every (pixel_fits m) m.inside 0 (size m)} =
  if i = 0 then true
  else begin
    let v = Iarray.Refined.get m.inside (i - 1) in
    ghost_ (Fill.every_def (pixel_fits m) m.inside (i - 1) (size m); Vox_iarray.at_get m.inside (i - 1));
    if pixel_ok m (i - 1) v then pixels_ok m (i - 1)
    else begin
      ghost_ (if Fill.every (pixel_fits m) m.inside 0 (size m) then Fill.every_at (pixel_fits m) m.inside (i - 1) 0 (size m) else ());
      false
    end
  end
[@@decreases let i : int = i in i]

let (years_ok @ total) (a : Bigint.t) (b : Bigint.t) (c : Bigint.t) : {r : bool | r = years_fit a b c} =
  ghost_ (years_fit_def a b c);
  a < b && b < c && Bigint.sub c a <= 100Z

let (is_valid @ total) (m : maps) : {b : bool | b = valid m} =
  ghost_ (valid_def m; Fill.every_def (pixel_fits m) m.inside (size m) (size m));
  1 <= Iarray.length m.inside && Iarray.length m.inside <= 16_777_216
  && years_ok m.year1 m.year2 m.year3
  && 0 <= m.gap && m.gap <= 2 && 1 <= m.ahead && m.ahead <= 100
  && pixels_ok m (Iarray.length m.inside)

(* What is known of one pixel of a valid map. *)
let (fits @ total) (m : {m : maps | valid m}) (i : {i : int | 0 <= i && i < size m}) : {u : unit | pixel_fits m i (item m.inside i)} =
  ghost_ (valid_def m; Fill.every_at (pixel_fits m) m.inside i 0 (size m); item_def m.inside i)

(* {1 Losses} *)

let[@inline] (is_lost @ total) (inside : column) (before : column) (after : column) (i : int) :
    {b : bool | b = lost inside before after i} =
  ghost_ (lost_def inside before after i; counted_def inside before after i);
  get inside i = 1 && get after i = 0 && get before i = 1

let rec (losses_range @ total) (inside : column) (before : column) (after : column) (n : natural) :
    {u : unit | 0 <= losses inside before after n && losses inside before after n <= n} =
  ghost_ (losses_def inside before after n; if n = 0 then () else losses_range inside before after (n - 1))
[@@decreases let n : int = n in n]

type found = { all : int; later : int; smallest : int }

(* One pass for the losses of two periods and the smallest distance. *)
let rec (look @ total) (m : maps) (i : {i : int | 0 <= i && i <= size m})
    (a : {a : int | a = losses m.inside m.s1 m.s3 i}) (b : {b : int | b = losses m.inside m.s2 m.s3 i}) (c : {c : int | c = least m i}) :
    {f : found | f.all = losses m.inside m.s1 m.s3 (size m) && f.later = losses m.inside m.s2 m.s3 (size m) && f.smallest = least m (size m)} =
  if i = Iarray.length m.inside then { all = a; later = b; smallest = c }
  else begin
    ghost_ (losses_def m.inside m.s1 m.s3 (i + 1); losses_def m.inside m.s2 m.s3 (i + 1); least_def m (i + 1); lost_in_all_def m i);
    let b = if is_lost m.inside m.s2 m.s3 i then b + 1 else b in
    if is_lost m.inside m.s1 m.s3 i then begin
      let d = get m.d1 i in
      look m (i + 1) (a + 1) b (if a = 0 || d < c then d else c)
    end else look m (i + 1) a b c
  end
[@@decreases let i : int = i in size m - i]

let (look_at @ total) (m : maps) :
    {f : found | f.all = losses m.inside m.s1 m.s3 (size m) && f.later = losses m.inside m.s2 m.s3 (size m) && f.smallest = least m (size m)} =
  ghost_ (losses_def m.inside m.s1 m.s3 0; losses_def m.inside m.s2 m.s3 0; least_def m 0);
  look m 0 0 0 0

(* {1 The smallest distance} *)

let (lost_distance @ total) (m : {m : maps | valid m}) (i : {i : int | 0 <= i && i < size m && lost_in_all m i}) :
    {u : unit | 25 <= item m.d1 i && item m.d1 i <= 100_000} =
  ghost_ (fits m i; pixel_fits_def m i (item m.inside i); lost_in_all_def m i; lost_def m.inside m.s1 m.s3 i;
          counted_def m.inside m.s1 m.s3 i; year_fits_def (item m.s1 i) (item m.d1 i))

let rec (least_below @ total) (m : maps) (n : natural) (i : {i : int | 0 <= i && i < n && lost_in_all m i}) :
    {u : unit | least m n <= item m.d1 i && 1 <= losses m.inside m.s1 m.s3 n} =
  ghost_ (least_def m n; losses_def m.inside m.s1 m.s3 n; losses_range m.inside m.s1 m.s3 (n - 1); lost_in_all_def m (n - 1);
    if i = n - 1 then () else least_below m (n - 1) i)
[@@decreases let n : int = n in n]

let rec (least_range @ total) (m : {m : maps | valid m}) (n : {n : int | 0 <= n && n <= size m && 1 <= losses m.inside m.s1 m.s3 n}) :
    {u : unit | 25 <= least m n && least m n <= 100_000} =
  ghost_ (least_def m n; losses_def m.inside m.s1 m.s3 n; losses_range m.inside m.s1 m.s3 n; lost_in_all_def m (n - 1);
    if n = 0 then () else begin
      losses_range m.inside m.s1 m.s3 (n - 1);
      (if lost_in_all m (n - 1) then lost_distance m (n - 1) else ());
      if 1 <= losses m.inside m.s1 m.s3 (n - 1) then least_range m (n - 1) else ()
    end)
[@@decreases let n : int = n in n]

(* {1 Bins} *)

let[@inline] (bin_at @ total) (m : maps) (low : int) (i : int) : {k : int | k = ((bin m) low) i} =
  ghost_ (bin_def m low i; lost_in_all_def m i);
  if is_lost m.inside m.s1 m.s3 i then Int.Refined.div (get m.d1 i - low) 25 else -1

(* [v] is the number of losses in bin [k] among the first [n] pixels. *)
let[@def] bin_is : maps @ immutable total -> (int -> (int -> (int -> int -> bool) @ total) @ total stateless) @ total stateless = fun m low n k v ->
  v = By_key.sum ((bin m) low) By_key.one k n

(* The bins 0 to 3,999 hold all losses. *)
let rec (all_in_bins @ total) (m : {m : maps | valid m}) (low : {low : int | 25 <= low && low = least m (size m)}) (n : {n : int | 0 <= n && n <= size m}) :
    {u : unit | By_key.with_key ((bin m) low) By_key.one 4_000 n = losses m.inside m.s1 m.s3 n} =
  ghost_ (By_key.with_key_def ((bin m) low) By_key.one 4_000 n; losses_def m.inside m.s1 m.s3 n;
    if n = 0 then () else begin
      By_key.one_def (n - 1); bin_def m low (n - 1); lost_in_all_def m (n - 1);
      (if lost_in_all m (n - 1) then begin lost_distance m (n - 1); least_below m (size m) (n - 1) end else ());
      all_in_bins m low (n - 1)
    end)
[@@decreases let n : int = n in n]

(* [sum] is the number of losses in the bins before [k], and none of those bins is enough. *)
let rec (search @ total) (m : {m : maps | valid m}) (all : {a : int | a = losses m.inside m.s1 m.s3 (size m) && 1 <= a})
    (low : {low : int | 25 <= low && low <= 100_000 && low = least m (size m)})
    (counts : {c : column | Iarray.length c = 4_000 && Fill.every (((bin_is m) low) (size m)) c 0 4_000})
    (k : {k : int | 0 <= k && k <= 4_000 && none_before m low k}) (sum : {s : int | s = By_key.all_keys ((bin m) low) By_key.one k (size m)}) :
    {t : threshold | is_threshold m t && t.k < 4_000} =
  ghost_ (valid_def m; none_before_def m low k; enough_def m low (k - 1); up_to_def m low (k - 1); losses_range m.inside m.s1 m.s3 (size m);
          if k = 4_000 then begin all_in_bins m low (size m); By_key.kept ((bin m) low) By_key.one 4_000 (size m) end else ());
  let c = Iarray.Refined.get counts k in
  ghost_ (Fill.every_at (((bin_is m) low) (size m)) counts k 0 4_000; bin_is_def m low (size m) k c);
  let sum = sum + c in
  ghost_ (By_key.all_keys_def ((bin m) low) By_key.one (k + 1) (size m); up_to_def m low k; enough_def m low k; none_before_def m low (k + 1));
  if 1000 * sum >= 995 * all then begin
    let t = { low; k; far = low + 25 * k + 12 } in
    ghost_ (is_threshold_def m t);
    t
  end else search m all low counts (k + 1) sum
[@@decreases let k : int = k in 4_000 - k]

(* [t] gives an array of 4,000 places. *)
let (find @ total) (m : {m : maps | valid m}) (all : {a : int | a = losses m.inside m.s1 m.s3 (size m) && 1 <= a})
    (low : {low : int | low = least m (size m)}) (t : {t : column | Iarray.length t = 4_000}) :
    {t : threshold | is_threshold m t && t.k < 4_000 && 37 <= t.far && t.far <= 200_000} =
  ghost_ (least_range m (size m));
  let counts = Lines.sums ((bin_is m) low) ((bin m) low) By_key.one (fun n k v -> bin_is_def m low n k v) (Iarray.length m.inside) (fun i -> bin_at m low i) (fun i -> ghost_ (By_key.one_def i); 1) t in
  ghost_ (none_before_def m low 0; By_key.all_keys_def ((bin m) low) By_key.one 0 (size m));
  let r = search m all low counts 0 0 in
  ghost_ (is_threshold_def m r);
  r
