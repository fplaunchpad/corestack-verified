(* The results against the columns of the map: how many pixels the lists hold together, that every
   pixel is in the region of its own distance and division, from which class a rate may come, and
   the two amounts. These laws name the columns and the years themselves. What they say
   does not use [counted], [lost], [test_stage] or [application_stage]. *)
open Values
open Risk_spec
open Tables

(* How many of the first [n] pixels are inside, with the state [u] in the year [a] and [v] in [b]. *)
let[@def] rec both (inside : column) (a : column) (u : int) (b : column) (v : int) (n : int) =
  if 0 < n then both inside a u b v (n - 1) + (if item inside (n - 1) = 1 && item a (n - 1) = u && item b (n - 1) = v then 1 else 0) else 0
[@@decreases let n : int = n in if 0 < n then n else 0]

let rec (losses_are @ total) (inside : column) (a : column) (b : column) (n : {n : int | 0 <= n}) :
    {u : unit | losses inside a b n = both inside a 1 b 0 n} =
  ghost_ (losses_def inside a b n; both_def inside a 1 b 0 n;
    if n = 0 then () else begin lost_def inside a b (n - 1); counted_def inside a b (n - 1); losses_are inside a b (n - 1) end)
[@@decreases let n : int = n in n]

(* {1 What the lists hold together} *)

let[@def] rec table_all (l : entry list) = match l with [] -> 0 | h :: t -> h.counted + table_all t
let[@def] rec table_lost (l : entry list) = match l with [] -> 0 | h :: t -> h.losses + table_lost t
let[@def] rec spots_all (l : spot list) = match l with [] -> 0 | h :: t -> h.pixels + spots_all t

let rec (table_sums @ total) (s : ready) (r : {r : int | 0 <= r && r <= 30_000}) :
    {u : unit | (let n = Iarray.length s.within in
      table_all (table s r) = By_key.all_keys (learnt s) By_key.one 30_000 n - By_key.all_keys (learnt s) By_key.one r n
      && table_lost (table s r) = By_key.all_keys (learnt s) (loss s) 30_000 n - By_key.all_keys (learnt s) (loss s) r n)} =
  ghost_ (let n = Iarray.length s.within in
    table_def s r; table_all_def (table s r); table_lost_def (table s r);
    if r = 30_000 then () else begin
      By_key.all_keys_def (learnt s) By_key.one (r + 1) n; By_key.all_keys_def (learnt s) (loss s) (r + 1) n;
      all_of_def s r; lost_of_def s r; By_key.count_def (learnt s) r n; region_range s r; table_sums s (r + 1)
    end)
[@@decreases let r : int = r in 30_000 - r]

let rec (spots_sums @ total) (s : ready) (r : {r : int | 0 <= r && r <= 30_000}) :
    {u : unit | (let n = Iarray.length s.within in
      spots_all (spots s r) = By_key.all_keys (place s) By_key.one 30_000 n - By_key.all_keys (place s) By_key.one r n)} =
  ghost_ (let n = Iarray.length s.within in
    spots_def s r; spots_all_def (spots s r);
    if r = 30_000 then () else begin
      By_key.all_keys_def (place s) By_key.one (r + 1) n; pixels_of_def s r; By_key.count_def (place s) r n; region_range s r; spots_sums s (r + 1)
    end)
[@@decreases let r : int = r in 30_000 - r]

(* The region of a counted pixel is one of the 30,000. *)
let (learnt_range @ total) (s : ready) (i : {i : int | 0 <= i && i < Iarray.length s.within}) :
    {u : unit | learnt s i < 30_000 && (0 <= learnt s i) = counted s.within s.before s.after i} =
  ghost_ (learnt_def s i; ready_def s; clean_at s (Iarray.length s.within) i; clean_def s i; counted_def s.within s.before s.after i;
    Classes.class_range s.limit (item s.near i); number_def (class_of s.limit (item s.near i)) (item s.part i))

let rec (with_regions @ total) (s : ready) (n : {n : int | 0 <= n && n <= Iarray.length s.within}) :
    {u : unit | By_key.with_key (learnt s) By_key.one 30_000 n = both s.within s.before 1 s.after 0 n + both s.within s.before 1 s.after 1 n
      && By_key.with_key (learnt s) (loss s) 30_000 n = both s.within s.before 1 s.after 0 n
      && By_key.with_key (place s) By_key.one 30_000 n = both s.within s.now 1 s.now 1 n} =
  ghost_ (By_key.with_key_def (learnt s) By_key.one 30_000 n; By_key.with_key_def (learnt s) (loss s) 30_000 n; By_key.with_key_def (place s) By_key.one 30_000 n;
    both_def s.within s.before 1 s.after 0 n; both_def s.within s.before 1 s.after 1 n; both_def s.within s.now 1 s.now 1 n;
    if n = 0 then () else begin
      let i = n - 1 in
      By_key.one_def i; loss_def s i; learnt_range s i; Stage.place_range s i;
      lost_def s.within s.before s.after i; counted_def s.within s.before s.after i; with_regions s i
    end)
[@@decreases let n : int = n in n]

let (stage_totals @ total) (s : ready) :
    {u : unit | (let n = Iarray.length s.within in
      table_all (table s 0) = both s.within s.before 1 s.after 0 n + both s.within s.before 1 s.after 1 n
      && table_lost (table s 0) = both s.within s.before 1 s.after 0 n
      && spots_all (spots s 0) = both s.within s.now 1 s.now 1 n)} =
  ghost_ (let n = Iarray.length s.within in
    table_sums s 0; spots_sums s 0; with_regions s n;
    By_key.all_keys_def (learnt s) By_key.one 0 n; By_key.all_keys_def (learnt s) (loss s) 0 n; By_key.all_keys_def (place s) By_key.one 0 n;
    By_key.kept (learnt s) By_key.one 30_000 n; By_key.kept (learnt s) (loss s) 30_000 n; By_key.kept (place s) By_key.one 30_000 n)

(* {1 The rate of a class}  The sums over the divisions are counts of pixels, whatever the division. *)

let[@def] rec class_counted (s : stage) (c : int) (n : int) =
  if 0 < n then class_counted s c (n - 1)
    + (if item s.within (n - 1) = 1 && item s.before (n - 1) = 1 && (item s.after (n - 1) = 0 || item s.after (n - 1) = 1)
          && class_of s.limit (item s.near (n - 1)) = c then 1 else 0)
  else 0
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] rec class_gone (s : stage) (c : int) (n : int) =
  if 0 < n then class_gone s c (n - 1)
    + (if item s.within (n - 1) = 1 && item s.before (n - 1) = 1 && item s.after (n - 1) = 0 && class_of s.limit (item s.near (n - 1)) = c then 1 else 0)
  else 0
[@@decreases let n : int = n in if 0 < n then n else 0]

(* The division of a counted pixel of class [c], and a number outside 0 to 999 for all others. *)
let[@def] in_class : stage @ immutable total -> (int -> (int -> int) @ total stateless) @ total stateless = fun s c i -> learnt s i - 1000 * (c - 1)

let rec (moved @ total) (s : stage) (c : int) (value : (int -> int) @ total stateless) (g : int) (n : {n : int | 0 <= n}) :
    {u : unit | By_key.sum ((in_class s) c) value g n = By_key.sum (learnt s) value (number c g) n} =
  ghost_ (By_key.sum_def ((in_class s) c) value g n; By_key.sum_def (learnt s) value (number c g) n; number_def c g;
    if n = 0 then () else begin in_class_def s c (n - 1); moved s c value g (n - 1) end)
[@@decreases let n : int = n in n]

let rec (by_division @ total) (s : stage) (c : int) (g : {g : int | 0 <= g && g <= 1000}) :
    {u : unit | class_all s c g = By_key.all_keys ((in_class s) c) By_key.one g (Iarray.length s.within)
      && class_lost s c g = By_key.all_keys ((in_class s) c) (loss s) g (Iarray.length s.within)} =
  ghost_ (let n = Iarray.length s.within in
    class_all_def s c g; class_lost_def s c g; By_key.all_keys_def ((in_class s) c) By_key.one g n; By_key.all_keys_def ((in_class s) c) (loss s) g n;
    if g = 0 then () else begin
      let r = number c (g - 1) in
      all_of_def s r; lost_of_def s r; By_key.count_def (learnt s) r n;
      moved s c By_key.one (g - 1) n; moved s c (loss s) (g - 1) n; by_division s c (g - 1)
    end)
[@@decreases let g : int = g in g]

let rec (by_pixel @ total) (s : ready) (c : cls) (n : {n : int | 0 <= n && n <= Iarray.length s.within}) :
    {u : unit | By_key.with_key ((in_class s) c) By_key.one 1000 n = class_counted s c n && By_key.with_key ((in_class s) c) (loss s) 1000 n = class_gone s c n} =
  ghost_ (By_key.with_key_def ((in_class s) c) By_key.one 1000 n; By_key.with_key_def ((in_class s) c) (loss s) 1000 n; class_counted_def s c n; class_gone_def s c n;
    if n = 0 then () else begin
      let i = n - 1 in
      By_key.one_def i; loss_def s i; in_class_def s c i; learnt_def s i; lost_def s.within s.before s.after i; counted_def s.within s.before s.after i;
      ready_def s; clean_at s (Iarray.length s.within) i; clean_def s i;
      let d = class_of s.limit (item s.near i) in
      Classes.class_range s.limit (item s.near i); number_def d (item s.part i); by_pixel s c i
    end)
[@@decreases let n : int = n in n]

let (class_total @ total) (s : ready) (c : cls) :
    {u : unit | class_all s c 1000 = class_counted s c (Iarray.length s.within) && class_lost s c 1000 = class_gone s c (Iarray.length s.within)} =
  ghost_ (let n = Iarray.length s.within in
    by_division s c 1000; by_pixel s c n; By_key.kept ((in_class s) c) By_key.one 1000 n; By_key.kept ((in_class s) c) (loss s) 1000 n)

(* The steps of the rule for a region: its own rate, or that of its class, or that of the class that
   stands in, and none only when there is no such class. *)
let (rate_steps @ total) (s : ready) (r : region) :
    {u : unit | (let n = Iarray.length s.within in
      let c = class_in r in
      match rate_of s r with
      | Some f ->
        if 1 <= all_of s r then f.origin = c && f.hit = lost_of s r && f.out_of = all_of s r
        else
          f.origin = (if 1 <= class_counted s c n then c else instead s c)
          && 1 <= class_counted s f.origin n && f.out_of = class_counted s f.origin n && f.hit = class_gone s f.origin n
      | None -> all_of s r = 0 && class_counted s c n = 0 && instead s c = 0)} =
  ghost_ (let c = class_in r in
    rate_of_def s r; region_range s r; region_back r; class_total s c; in_table_def s c; class_sums s c 1000;
    instead_def s c; upwards_is s (c + 1) 0; downwards_is s (c - 1) 0;
    let e = instead s c in
    if e = 0 then () else begin class_total s e; in_table_def s e end)

(* {1 Every pixel is in its region} *)

let[@def] rec has_entry (c : int) (g : int) (l : entry list) = match l with [] -> false | h :: t -> (h.cls = c && h.div = g) || has_entry c g t
let[@def] rec has_spot (c : int) (g : int) (l : spot list) = match l with [] -> false | h :: t -> (h.in_class = c && h.in_division = g) || has_spot c g t

let rec (entry_there @ total) (s : stage) (r : {r : int | 0 <= r && r <= 30_000}) (q : {q : region | r <= q && 1 <= all_of s q}) :
    {u : unit | has_entry (class_in q) (division_in q) (table s r)} =
  ghost_ (table_def s r; has_entry_def (class_in q) (division_in q) (table s r); if r = q then () else entry_there s (r + 1) q)
[@@decreases let r : int = r in 30_000 - r]

let rec (spot_there @ total) (s : stage) (r : {r : int | 0 <= r && r <= 30_000}) (q : {q : region | r <= q && 1 <= pixels_of s q}) :
    {u : unit | has_spot (class_in q) (division_in q) (spots s r)} =
  ghost_ (spots_def s r; has_spot_def (class_in q) (division_in q) (spots s r); if r = q then () else spot_there s (r + 1) q)
[@@decreases let r : int = r in 30_000 - r]

let rec (is_learnt @ total) (s : stage) (i : int) (n : {n : int | 0 <= i && i < n}) : {u : unit | 1 <= By_key.sum (learnt s) By_key.one (learnt s i) n} =
  ghost_ (let r = learnt s i in
    By_key.sum_def (learnt s) By_key.one r n; By_key.one_def (n - 1);
    By_key.count_def (learnt s) r (n - 1); By_key.count_range (learnt s) r (n - 1);
    if i = n - 1 then () else is_learnt s i (n - 1))
[@@decreases let n : int = n in if 0 < n then n else 0]

let (own_region @ total) (s : ready) (i : {i : int | 0 <= i && i < Iarray.length s.within}) :
    {u : unit | (if item s.within i = 1 && item s.before i = 1 && (item s.after i = 0 || item s.after i = 1)
                 then has_entry (class_of s.limit (item s.near i)) (item s.part i) (table s 0) else true)
      && (if item s.within i = 1 && item s.now i = 1 then has_spot (class_of s.limit (item s.near_now i)) (item s.part i) (spots s 0) else true)} =
  ghost_ (let n = Iarray.length s.within in
    ready_def s; clean_at s n i; clean_def s i; counted_def s.within s.before s.after i;
    (if counted s.within s.before s.after i then begin
      let c = class_of s.limit (item s.near i) in
      let q = learnt s i in
      learnt_def s i; learnt_range s i; number_def c (item s.part i); class_in_def q; division_in_def q;
      Classes.class_range s.limit (item s.near i); is_learnt s i n; all_of_def s q; By_key.count_def (learnt s) q n; entry_there s 0 q
    end else ());
    if item s.within i = 1 && item s.now i = 1 then begin
      let c = class_of s.limit (item s.near_now i) in
      let q = place s i in
      place_def s i; Stage.place_range s i; number_def c (item s.part i); class_in_def q; division_in_def q;
      Classes.class_range s.limit (item s.near_now i); Stage.has_pixel s i; spot_there s 0 q
    end else ())

(* {1 Which class a rate may come from}  Read off the result, for the argument [gap] of the map. *)

(* Class [e] stands in for [c] although the table has class [j]. *)
let[@def] may_stand_in (gap : int) (c : int) (e : int) (j : int) =
  let far_e = if e < c then c - e else e - c in
  let far_j = if j < c then c - j else j - c in
  j <> c && (if gap = 1 then far_e < far_j || (far_e = far_j && j <= e) else gap = 2 && (if c < j then c < e && e <= j else c < e || j <= e))

(* Each line has its own class, or one that may stand in although the table has class [j]. *)
let[@def] rec origins_fit (gap : int) (j : int) (l : outcome list) =
  match l with [] -> true | h :: t -> (h.o_origin = h.o_class || may_stand_in gap h.o_class h.o_origin j) && origins_fit gap j t

let[@def] rec class_listed (j : int) (l : entry list) = match l with [] -> false | h :: t -> h.cls = j || class_listed j t

let rec (listed_in_table @ total) (s : ready) (j : int) (r : {r : int | 0 <= r && r <= 30_000 && class_listed j (table s r)}) :
    {u : unit | 1 <= j && j <= 30 && in_table s j} =
  ghost_ (table_def s r; class_listed_def j (table s r);
    if r = 30_000 then () else begin
      region_back r;
      if 1 <= all_of s r && class_in r = j then begin Meaning.one_division s j 1000 (division_in r); in_table_def s j end
      else listed_in_table s j (r + 1)
    end)
[@@decreases let r : int = r in 30_000 - r]

let (origin_fits @ total) (s : ready) (j : {j : cls | in_table s j}) (r : region) :
    {u : unit | match rate_of s r with
      | Some f -> f.origin = class_in r || may_stand_in s.choice (class_in r) f.origin j
      | None -> s.choice = 0} =
  ghost_ (let c = class_in r in
    region_back r; rate_of_def s r; ready_def s;
    if 1 <= all_of s r || in_table s c then () else begin
      may_stand_in_def s.choice c (instead s c) j;
      if s.choice = 1 then Meaning.nearest s c j else if s.choice = 2 then Meaning.next_higher s c j else Meaning.refused s c
    end)

let rec (all_origins_fit @ total) (s : ready) (x : Real.t) (j : {j : cls | in_table s j}) (r : {r : int | 0 <= r && r <= 30_000})
    (l : {l : outcome list | are_outcomes s x r l}) : {u : unit | origins_fit s.choice j l} =
  ghost_ (are_outcomes_def s x r l; origins_fit_def s.choice j l;
    if r = 30_000 then ()
    else if 1 <= pixels_of s r then begin
      origin_fits s j r;
      match l with h :: t -> all_origins_fit s x j (r + 1) t | [] -> ()
    end else all_origins_fit s x j (r + 1) l)
[@@decreases let r : int = r in 30_000 - r]

let rec (never_refused @ total) (s : {s : ready | s.choice <> 0}) (j : {j : cls | in_table s j}) (r : {r : int | 0 <= r && r <= 30_000}) : {u : unit | not (no_rate s r)} =
  ghost_ (no_rate_def s r; if r = 30_000 then () else begin origin_fits s j r; never_refused s j (r + 1) end)
[@@decreases let r : int = r in 30_000 - r]

(* With the class [j] in the fitted table: status 3 only for [gap] = 0, and the lines are right. *)
let[@def] stands_in (gap : int) (j : int) (r : stage_result) =
  if class_listed j r.fitted then (match r.answer with No_rate -> gap = 0 | No_room -> true | Spread p -> origins_fit gap j p.outcomes) else true

let (stage_stands_in @ total) (s : ready) (r : {r : stage_result | is_stage s r}) (j : int) : {u : unit | stands_in s.choice j r} =
  ghost_ (is_stage_def s r; stands_in_def s.choice j r;
    if class_listed j r.fitted then begin
      listed_in_table s j 0;
      match r.answer with
      | No_rate -> if s.choice = 0 then () else never_refused s j 0
      | No_room -> ()
      | Spread p -> is_spread_def s p; all_origins_fit s p.level j 0 p.outcomes
    end else ())

(* {1 The density of a pixel}  Where there is none, and where it is 0 for lack of forest. *)

let[@def] marks (r : stage_result) (inside : int) (now : int) (i : int) =
  match r.answer with
  | Spread p ->
    let d = item p.densities i in
    if inside <> 1 || (now <> 0 && now <> 1) then d = -1 else if now = 0 then d = 0 else 0 <= d && d <= 625_000_000
  | No_rate | No_room -> true

let (stage_marks @ total) (s : ready) (r : {r : stage_result | is_stage s r}) (i : {i : int | 0 <= i && i < Iarray.length s.within}) :
    {u : unit | marks r (item s.within i) (item s.now i) i} =
  ghost_ (is_stage_def s r; marks_def r (item s.within i) (item s.now i) i;
    match r.answer with
    | Spread p ->
      Laws.pixel_limit s p i; is_spread_def s p; Laws.pixel_at s p.level p.densities (Iarray.length s.within) i;
      pixel_density_def s p.level i (item p.densities i)
    | No_rate -> () | No_room -> ())

(* The lines have the density [d] for class [c] and division [g]. *)
let[@def] rec has_density (c : int) (g : int) (d : int) (l : outcome list) =
  match l with [] -> false | h :: t -> (h.o_class = c && h.o_division = g && h.o_density = d) || has_density c g d t

let rec (density_there @ total) (s : stage) (x : Real.t) (r : {r : int | 0 <= r && r <= 30_000}) (q : {q : region | r <= q && 1 <= pixels_of s q})
    (d : {d : int | density_of s x q d}) (l : {l : outcome list | are_outcomes s x r l}) : {u : unit | has_density (class_in q) (division_in q) d l} =
  ghost_ (are_outcomes_def s x r l; has_density_def (class_in q) (division_in q) d l;
    if 1 <= pixels_of s r then
      match l with
      | [] -> ()
      | h :: t ->
        if r = q then begin
          density_of_def s x q d; density_of_def s x q h.o_density;
          match rate_of s q with Some f -> Spreading.one_down (exact x f.hit f.out_of) d h.o_density | None -> ()
        end else density_there s x (r + 1) q d t
    else density_there s x (r + 1) q d l)
[@@decreases let r : int = r in 30_000 - r]

(* A pixel that can lose forest gets the density in the line of its class and division. *)
let[@def] as_its_line (r : stage_result) (c : int) (g : int) (i : int) =
  match r.answer with Spread p -> has_density c g (item p.densities i) p.outcomes | No_rate | No_room -> true

let (stage_lines @ total) (s : ready) (r : {r : stage_result | is_stage s r}) (i : {i : int | 0 <= i && i < Iarray.length s.within && item s.within i = 1 && item s.now i = 1}) :
    {u : unit | as_its_line r (class_of s.limit (item s.near_now i)) (item s.part i) i} =
  ghost_ (let c = class_of s.limit (item s.near_now i) in
    let g = item s.part i in
    let q = place s i in
    is_stage_def s r; as_its_line_def r c g i;
    match r.answer with
    | Spread p ->
      is_spread_def s p; Laws.pixel_at s p.level p.densities (Iarray.length s.within) i; pixel_density_def s p.level i (item p.densities i);
      ready_def s; clean_at s (Iarray.length s.within) i; clean_def s i; place_def s i; Stage.place_range s i; Stage.has_pixel s i;
      number_def c g; class_in_def q; division_in_def q; Classes.class_range s.limit (item s.near_now i);
      density_there s p.level 0 q (item p.densities i) p.outcomes
    | No_rate -> () | No_room -> ())

(* {1 The threshold without bins} *)

(* How many of the first [n] pixels are lost from the first year to the last below the distance [edge]. *)
let[@def] rec lost_below (m : maps) (edge : int) (n : int) =
  if 0 < n then lost_below m edge (n - 1)
    + (if item m.inside (n - 1) = 1 && item m.s1 (n - 1) = 1 && item m.s3 (n - 1) = 0 && item m.d1 (n - 1) < edge then 1 else 0)
  else 0
[@@decreases let n : int = n in if 0 < n then n else 0]

let rec (bins_below @ total) (m : {m : maps | valid m}) (low : {low : int | low = least m (size m) && 25 <= low}) (k : {k : int | 0 <= k && k <= 8_001}) (n : {n : int | 0 <= n && n <= size m}) :
    {u : unit | By_key.with_key ((bin m) low) By_key.one k n = lost_below m (low + 25 * k) n && 0 <= lost_below m (low + 25 * k) n && lost_below m (low + 25 * k) n <= n} =
  ghost_ (By_key.with_key_def ((bin m) low) By_key.one k n; lost_below_def m (low + 25 * k) n;
    if n = 0 then () else begin
      let i = n - 1 in
      By_key.one_def i; bin_def m low i; lost_in_all_def m i; lost_def m.inside m.s1 m.s3 i; counted_def m.inside m.s1 m.s3 i;
      (if lost_in_all m i then begin Threshold.lost_distance m i; Threshold.least_below m (size m) i end else ());
      bins_below m low k i
    end)
[@@decreases let n : int = n in n]

(* N lies 12 m above the lower end of its bin and 13 m below the upper. Of the losses at least 99.5%
   are below the upper end, and fewer below the lower. Bins are counted from the smallest distance. *)
let (threshold_in_words @ total) (m : {m : maps | valid m && losses m.inside m.s1 m.s3 (size m) <> 0}) (t : {t : threshold | is_threshold m t}) :
    {u : unit | (let n = size m in
      let all = both m.inside m.s1 1 m.s3 0 n in
      1 <= all && t.far = t.low + 25 * t.k + 12 && 0 <= t.k
      && 200 * lost_below m (t.far + 13) n >= 199 * all && 200 * lost_below m (t.far - 12) n < 199 * all)} =
  ghost_ (let n = size m in
    let low = t.low in
    let k = t.k in
    is_threshold_def m t; valid_def m; Laws.threshold_range m t;
    Threshold.losses_range m.inside m.s1 m.s3 n; losses_are m.inside m.s1 m.s3 n; Threshold.least_range m n;
    enough_def m low k; up_to_def m low k; bins_below m low (k + 1) n; By_key.kept ((bin m) low) By_key.one (k + 1) n;
    bins_below m low k n; By_key.kept ((bin m) low) By_key.one k n;
    if k = 0 then By_key.all_keys_def ((bin m) low) By_key.one 0 n
    else begin Laws.not_before m low k (k - 1); enough_def m low (k - 1); up_to_def m low (k - 1) end)

(* {1 The whole result, by the columns of the map} *)

let (parts_ready @ total) (m : maps) (w : {w : whole | is_result m (Risk w)}) :
    {u : unit | ready (test_stage m w.threshold.far w.test.total) && ready (application_stage m w.threshold.far w.application.total)
      && is_stage (test_stage m w.threshold.far w.test.total) w.test && is_stage (application_stage m w.threshold.far w.application.total) w.application
      && valid m && losses m.inside m.s1 m.s3 (size m) <> 0} =
  ghost_ (is_result_def m (Risk w); Laws.threshold_range m w.threshold;
    Laws.stages_ready m w.threshold.far w.test.total; Laws.stages_ready m w.threshold.far w.application.total)

(* The lists hold every pixel once: those counted and lost in the period that is learnt from, and
   those with forest at the start of the prediction. *)
let (lists_hold @ total) (m : maps) (w : {w : whole | is_result m (Risk w)}) :
    {u : unit | (let n = size m in
      table_all w.test.fitted = both m.inside m.s1 1 m.s2 0 n + both m.inside m.s1 1 m.s2 1 n
      && table_lost w.test.fitted = both m.inside m.s1 1 m.s2 0 n
      && spots_all w.test.asked = both m.inside m.s2 1 m.s2 1 n
      && table_all w.application.fitted = both m.inside m.s1 1 m.s3 0 n + both m.inside m.s1 1 m.s3 1 n
      && table_lost w.application.fitted = both m.inside m.s1 1 m.s3 0 n
      && spots_all w.application.asked = both m.inside m.s3 1 m.s3 1 n)} =
  ghost_ (parts_ready m w;
    let s = test_stage m w.threshold.far w.test.total in
    let a = application_stage m w.threshold.far w.application.total in
    test_stage_def m w.threshold.far w.test.total; application_stage_def m w.threshold.far w.application.total;
    is_stage_def s w.test; is_stage_def a w.application; stage_totals s; stage_totals a)

(* T of the test is P for every pixel lost in the second period. T of the application is the largest
   whole number whose product with the years is not above P * ahead * the losses in its own table. *)
let (amounts @ total) (m : maps) (w : {w : whole | is_result m (Risk w)}) :
    {u : unit | (let years = Bigint.sub (Bigint.of_int m.year3) (Bigint.of_int m.year1) in
      let t = Bigint.of_int w.application.total in
      let all = Bigint.mul (Bigint.mul 625_000_000Z (Bigint.of_int m.ahead)) (Bigint.of_int (table_lost w.application.fitted)) in
      Bigint.of_int w.test.total = Bigint.mul 625_000_000Z (Bigint.of_int (both m.inside m.s2 1 m.s3 0 (size m)))
      && Bigint.mul years t <= all && all < Bigint.mul years (Bigint.add t 1Z))} =
  ghost_ (parts_ready m w; lists_hold m w; is_result_def m (Risk w); is_seen_def m w.test.total; is_expected_def m w.application.total;
    valid_def m; years_fit_def m.year1 m.year2 m.year3;
    losses_are m.inside m.s1 m.s3 (size m); losses_are m.inside m.s2 m.s3 (size m))

(* Pixel [i] is in the lists with its division and the class of its distance in the right year, and
   its densities say whether it is outside, not known, without forest, or can lose it. Then its
   density is the one in the line of its region. *)
let (pixel_in_lists @ total) (m : maps) (w : {w : whole | is_result m (Risk w)}) (i : {i : int | 0 <= i && i < size m}) :
    {u : unit | (let g = item m.division i in
      let far = w.threshold.far in
      (if item m.inside i = 1 && item m.s1 i = 1 && (item m.s2 i = 0 || item m.s2 i = 1) then has_entry (class_of far (item m.d1 i)) g w.test.fitted else true)
      && (if item m.inside i = 1 && item m.s1 i = 1 && (item m.s3 i = 0 || item m.s3 i = 1) then has_entry (class_of far (item m.d1 i)) g w.application.fitted else true)
      && (if item m.inside i = 1 && item m.s2 i = 1 then has_spot (class_of far (item m.d2 i)) g w.test.asked && as_its_line w.test (class_of far (item m.d2 i)) g i else true)
      && (if item m.inside i = 1 && item m.s3 i = 1 then has_spot (class_of far (item m.d3 i)) g w.application.asked && as_its_line w.application (class_of far (item m.d3 i)) g i else true)
      && marks w.test (item m.inside i) (item m.s2 i) i && marks w.application (item m.inside i) (item m.s3 i) i)} =
  ghost_ (parts_ready m w;
    let s = test_stage m w.threshold.far w.test.total in
    let a = application_stage m w.threshold.far w.application.total in
    test_stage_def m w.threshold.far w.test.total; application_stage_def m w.threshold.far w.application.total;
    is_stage_def s w.test; is_stage_def a w.application; own_region s i; own_region a i; stage_marks s w.test i; stage_marks a w.application i;
    (if item m.inside i = 1 && item m.s2 i = 1 then stage_lines s w.test i else ());
    if item m.inside i = 1 && item m.s3 i = 1 then stage_lines a w.application i else ())

(* In both stages the classes that stand in are those that the argument [gap] asks for. *)
let (gap_kept @ total) (m : maps) (w : {w : whole | is_result m (Risk w)}) (j : int) :
    {u : unit | stands_in m.gap j w.test && stands_in m.gap j w.application} =
  ghost_ (parts_ready m w;
    test_stage_def m w.threshold.far w.test.total; application_stage_def m w.threshold.far w.application.total;
    stage_stands_in (test_stage m w.threshold.far w.test.total) w.test j;
    stage_stands_in (application_stage m w.threshold.far w.application.total) w.application j)
