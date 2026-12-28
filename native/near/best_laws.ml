(* Sections 6 and 7 of the rule: the definition says what plain_rules.ml says. *)
open Bigint
open Shape_spec
open Rule_spec
open Plain_shapes
open Plain_rules
open Shape_laws

(* {1 Section 6: the first of the largest numbers} *)

(* [y] is that of the numbers before the one with number [i], and [none] when there is none. [l] are the numbers from there on. *)
let[@def] good_year (y : year) (i : t) = (y.year = -1Z && y.score = 0Z) || (0Z <= y.year && y.year < i && 0Z < y.score)
let rec (top_from_is @ total) (i : {i : t | 0Z <= i}) (l : t list) (best : {b : year | good_year b i}) (j : t) :
    {u : unit | let y = top_from i l best in
      best.score <= y.score && (y === best || (0Z < y.score && i <= y.year && best.score < y.score && (match item l (y.year - i) with Some v -> v = y.score | None -> false)))
      && (match item l j with Some v -> v <= y.score && (y === best || y.year - i <= j || v < y.score) | None -> true)} =
  top_from_def i l best; good_year_def best i; item_def l j;
  match l with
  | [] -> ()
  | v :: rest ->
    let b = if best.score < v then { year = i; score = v } else best in
    good_year_def b (i + 1Z); top_from_is (i + 1Z) rest b (j - 1Z); let y = top_from (i + 1Z) rest b in item_def l (y.year - i); item_def l 0Z
let (top_told @ total) (l : t list) (j : t) : {u : unit | top_says l (top l) j} =
  top_def l; no_year_def (); good_year_def (no_year ()) 0Z; top_says_def l (top l) j; top_from_is 0Z l (no_year ()) j

let rec (sums_are @ total) (k : t list) (kr : t list) (krz : t list) (i : t) :
    {u : unit | item (sums_of k kr krz) i === (match item k i, item kr i, item krz i with Some a, Some b, Some c -> Some (if a = -1Z || b = -1Z || c = -1Z then -1Z else a + b + c) | _ -> None)} =
  sums_of_def k kr krz; item_def (sums_of k kr krz) i; item_def k i; item_def kr i; item_def krz i;
  match k, kr, krz with _ :: k, _ :: kr, _ :: krz -> sums_are k kr krz (i - 1Z) | _ -> ()
let rec (share_low @ total) (l : {l : t list | are_shares l}) (i : t) : {u : unit | match item l i with Some v -> -1Z <= v && v <= 10_000Z | None -> true} =
  are_shares_def l; item_def l i; match l with [] -> () | _ :: rest -> share_low rest (i - 1Z)
let[@def] shares_good (s : shares) = are_shares s.k && are_shares s.kr && are_shares s.krz
let (three_are @ total) (s : {s : shares | shares_good s}) (i : t) : {u : unit | match all_three s i, item (sums_of s.k s.kr s.krz) i with Some v, Some w -> v = w | None, Some w -> w = -1Z | None, None -> true | Some _, None -> false} =
  shares_good_def s; all_three_def s i; sums_are s.k s.kr s.krz i; share_low s.k i; share_low s.kr i; share_low s.krz i
let (best_told @ total) (score : score) (s : {s : shares | shares_good s}) (j : t @ ghost) : {which : t | best_says score s (best_year score s) which j} @ real =
  let y = ghost_ (best_year score s) in
  let which = (match score with Sum -> 0Z | Lead -> if 0Z < (top s.krz).score then 1Z else if 0Z < (top s.kr).score then 2Z else 3Z) in
  ghost_ (best_year_def score s; best_says_def score s y which j;
    match score with
    | Sum -> let l = sums_of s.k s.kr s.krz in top_told l j; top_says_def l y j; sum_says_def s y j; three_are s j; three_are s y.year
    | Lead ->
      lead_says_def s y which j; none_above_def s.krz j; none_above_def s.kr j; top_told s.krz j; top_told s.kr j; top_told s.k j;
      top_says_def s.krz (top s.krz) j; top_says_def s.kr (top s.kr) j; top_says_def s.k (top s.k) j);
  which

let rec (years_of @ total) (score : score) (l : shares list) (i : t) : {u : unit | item (best_years score l) i === (match item l i with Some s -> Some (best_year score s) | None -> None)} =
  best_years_def score l; item_def l i; item_def (best_years score l) i; match l with [] -> () | _ :: rest -> years_of score rest (i - 1Z)
let rec (shares_all_good @ total) (l : {l : shares list | all_shares l}) (i : t) : {u : unit | match item l i with Some s -> shares_good s | None -> true} =
  all_shares_def l; item_def l i; match l with [] -> () | s :: rest -> shares_good_def s; shares_all_good rest (i - 1Z)

(* {2 One year for the layer} *)

(* A year and its score belong together: no year, or one from 0 on with a score above 0. *)
let[@def] rec true_years (l : year list) = match l with [] -> true | y :: rest -> ((y.year = -1Z && y.score = 0Z) || (0Z <= y.year && 0Z < y.score)) && true_years rest
let (top_true @ total) (l : t list) : {u : unit | let y = top l in (y.year = -1Z && y.score = 0Z) || (0Z <= y.year && 0Z < y.score)} =
  top_def l; no_year_def (); good_year_def (no_year ()) 0Z; top_from_is 0Z l (no_year ()) 0Z
let rec (years_true @ total) (score : score) (l : shares list) : {u : unit | true_years (best_years score l)} =
  best_years_def score l; true_years_def (best_years score l);
  match l with [] -> () | s :: rest -> years_true score rest; best_year_def score s; top_true (sums_of s.k s.kr s.krz); top_true s.krz; top_true s.kr; top_true s.k

(* The number of the item that gives the highest score, or -1 when that is [best]. *)
let rec (highest_at @ total) (l : year list) (best : {b : year | 0Z <= b.score}) (j : t @ ghost) :
    {b : t | let y = highest l best in best.score <= y.score && (if b = -1Z then y === best else 0Z <= b && item l b === Some y && best.score < y.score)
      && (match item l j with Some v -> v.score <= y.score && (b <= j || v.score < y.score) | None -> true)} @ real =
  ghost_ (highest_def l best; item_def l j; item_def l 0Z);
  match l with
  | [] -> -1Z
  | y :: rest ->
    let next = if best.score < y.score then y else best in
    let b = highest_at rest next (ghost_ (j - 1Z)) in ghost_ (item_def l (b + 1Z));
    if b <> -1Z then b + 1Z else if best.score < y.score then 0Z else -1Z
let rec (tally_is @ total) (y : t) (l : year list) : {u : unit | tally y l = votes y l && 0Z <= votes y l} = tally_def y l; votes_def y l; match l with [] -> () | _ :: rest -> tally_is y rest
let rec (last_is @ total) (l : year list) (y : t) : {u : unit | -1Z <= last_year l && (y <= last_year l || votes y l = 0Z)} =
  last_year_def l; votes_def y l; match l with [] -> () | _ :: rest -> last_is rest y
let rec (counts_are @ total) (y : t) (last : t) (l : year list) (i : t) : {u : unit | item (counts_from y last l) i === (if 0Z <= i && y + i <= last then Some (votes (y + i) l) else None)} =
  counts_from_def y last l; item_def (counts_from y last l) i; if last < y then () else counts_are (y + 1Z) last l (i - 1Z)
[@@decreases if last < y then 0Z else last - y + 1Z]
let rec (true_item @ total) (l : {l : year list | true_years l}) (i : t) : {u : unit | match item l i with Some y -> (y.year = -1Z && y.score = 0Z) || (0Z <= y.year && 0Z < y.score) | None -> true} =
  true_years_def l; item_def l i; match l with [] -> () | _ :: rest -> true_item rest (i - 1Z)
let (layer_told @ total) (layer : layer) (l : {l : year list | true_years l}) (j : t @ ghost) : {b : t | layer_says layer l (layer_year layer l) b j} @ real =
  let y = ghost_ (layer_year layer l) in
  let b = (match layer with Top -> ghost_ (no_year_def ()); highest_at l (no_year ()) j | Votes -> 0Z) in
  ghost_ (layer_year_def layer l; layer_says_def layer l y b j;
    match layer with
    | Top -> no_year_def (); true_item l b; item_def l b
    | Votes ->
      let last = last_year l in let c = counts_from 0Z last l in
      top_told c j; top_says_def c (top c) j; top_true c; counts_are 0Z last l j; counts_are 0Z last l y; last_is l j; last_is l y; tally_is j l; tally_is y l);
  b

(* {1 Section 7} *)

let (gap_is @ total) (k : scales) (u : t) (c : corner) (p : corner) : {v : unit | away_from k u c p = corner_gap k u c p} =
  away_from_def k u c p; corner_gap_def k u c p; billion_def ();
  let e = (p.x * billion () - c.x * u) * k.east in let n = (p.y * billion () - c.y * u) * k.north in Number_spec.square_def e n;
  let _ : {v : unit | e = k.east * (1_000_000_000Z * p.x - u * c.x)} = () in let _ : {v : unit | n = k.north * (1_000_000_000Z * p.y - u * c.y)} = () in ()

(* [b] is the farthest of the corners that were seen before corner [n] of part [i], in the outline [o]. *)
let[@def] seen_corner (o : outline) (i : t) (n : t) (i' : t) (j' : t) : corner option = if before i' j' i n then corner_at (Outline o) { p = i'; q = 0Z; j = j' } else None
let[@def] best_corner (k : scales) (u : t) (c : corner) (o : outline) (i : t) (n : t) (b : farthest option) (i' : t) (j' : t) : bool @ ghost = ghost_ (
  let other = seen_corner o i n i' j' in
  match b with
  | None -> other === None
  | Some f -> seen_corner o i n f.part f.place === Some f.corner && f.away = corner_gap k u c f.corner
    && (match other with Some p -> let d = corner_gap k u c p in d <= f.away && (d < f.away || not (before i' j' f.part f.place)) | None -> true))
let rec (corner_next @ total) (l : run) (n : {n : t | 0Z <= n}) (j : t) :
    {u : unit | match Rule_laws.from l n with [] -> j < n || item l j === None | f :: rest -> item l n === Some f && Rule_laws.from l (n + 1Z) === rest} =
  Rule_laws.from_def l n; Rule_laws.from_def l (n + 1Z); item_def l n; item_def l j; match l with [] -> () | _ :: rest -> if n = 0Z then Rule_laws.from_def rest 0Z else corner_next rest (n - 1Z) (j - 1Z)
let rec (part_next @ total) (l : outline) (n : {n : t | 0Z <= n}) (j : t) :
    {u : unit | match Rule_laws.from l n with [] -> j < n || item l j === None | f :: rest -> item l n === Some f && Rule_laws.from l (n + 1Z) === rest} =
  Rule_laws.from_def l n; Rule_laws.from_def l (n + 1Z); item_def l n; item_def l j; match l with [] -> () | _ :: rest -> if n = 0Z then Rule_laws.from_def rest 0Z else part_next rest (n - 1Z) (j - 1Z)

let rec (no_corner_before @ total) (r : run) (j : {j : t | j < 0Z}) : {u : unit | item r j === None} = item_def r j
let (one_corner @ total) (k : scales) (u : t) (c : corner) (o : outline) (i : t) (n : {n : t | 0Z <= n}) (p : {p : corner | corner_at (Outline o) { p = i; q = 0Z; j = n } === Some p}) (i' : t) (j' : t)
    (b : {b : farthest option | best_corner k u c o i n b i' j'}) :
    {v : unit | let d = away_from k u c p in best_corner k u c o i (n + 1Z) (match b with Some b when d <= b.away -> Some b | _ -> Some { part = i; place = n; corner = p; away = d }) i' j'} =
  let d = away_from k u c p in let e = (match b with Some b when d <= b.away -> Some b | _ -> Some { part = i; place = n; corner = p; away = d }) in
  gap_is k u c p; best_corner_def k u c o i n b i' j'; best_corner_def k u c o i (n + 1Z) e i' j';
  seen_corner_def o i n i' j'; seen_corner_def o i (n + 1Z) i' j'; before_def i' j' i n; before_def i' j' i (n + 1Z); seen_corner_def o i (n + 1Z) i n; before_def i n i (n + 1Z);
  (match b with Some f -> seen_corner_def o i n f.part f.place; seen_corner_def o i (n + 1Z) f.part f.place; before_def f.part f.place i n; before_def f.part f.place i (n + 1Z); before_def i' j' f.part f.place | None -> ());
  before_def i' j' i n

let rec (run_far @ total) (k : scales) (u : t) (c : corner) (o : outline) (i : t) (ring : {r : run | match item o i with Some (r' :: _) -> r' === r | _ -> false}) (n : {n : t | 0Z <= n}) (rest : {r : run | r === Rule_laws.from ring n}) (i' : t) (j' : t)
    (b : {b : farthest option | best_corner k u c o i n b i' j'}) : {v : unit | best_corner k u c o (i + 1Z) 0Z (farthest_run k u c i n rest b) i' j'} =
  farthest_run_def k u c i n rest b; corner_next ring n j';
  match rest with
  | [] ->
    best_corner_def k u c o i n b i' j'; best_corner_def k u c o (i + 1Z) 0Z b i' j';
    seen_corner_def o i n i' j'; seen_corner_def o (i + 1Z) 0Z i' j'; before_def i' j' i n; before_def i' j' (i + 1Z) 0Z;
    let w = { p = i'; q = 0Z; j = j' } in corner_at_def (Outline o) w;
    (match item o i' with Some l -> item_def l 0Z; (match l with r :: _ -> if j' < 0Z then no_corner_before r j' else () | [] -> ()) | None -> ());
    (match b with Some f -> seen_corner_def o i n f.part f.place; seen_corner_def o (i + 1Z) 0Z f.part f.place; before_def f.part f.place i n; before_def f.part f.place (i + 1Z) 0Z | None -> ())
  | p :: later ->
    let w = { p = i; q = 0Z; j = n } in corner_at_def (Outline o) w; (match item o i with Some l -> item_def l 0Z | None -> ());
    one_corner k u c o i n p i' j' b;
    let d = away_from k u c p in
    run_far k u c o i ring (n + 1Z) later i' j' (match b with Some b when d <= b.away -> Some b | _ -> Some { part = i; place = n; corner = p; away = d })
let rec (outline_far @ total) (k : scales) (u : t) (c : corner) (o : outline) (i : {i : t | 0Z <= i}) (rest : {r : outline | r === Rule_laws.from o i}) (i' : t) (j' : t)
    (b : {b : farthest option | best_corner k u c o i 0Z b i' j'}) :
    {v : unit | match farthest_from k u c i rest b with
      | None -> corner_at (Outline o) { p = i'; q = 0Z; j = j' } === None
      | Some f -> corner_at (Outline o) { p = f.part; q = 0Z; j = f.place } === Some f.corner && f.away = corner_gap k u c f.corner
        && (match corner_at (Outline o) { p = i'; q = 0Z; j = j' } with Some p -> let d = corner_gap k u c p in d <= f.away && (d < f.away || not (before i' j' f.part f.place)) | None -> true)} =
  farthest_from_def k u c i rest b; part_next o i i';
  let w = { p = i'; q = 0Z; j = j' } in corner_at_def (Outline o) w;
  match rest with
  | [] ->
    best_corner_def k u c o i 0Z b i' j'; seen_corner_def o i 0Z i' j'; before_def i' j' i 0Z;
    (match b with Some f -> seen_corner_def o i 0Z f.part f.place | None -> ())
  | l :: later ->
    (match l with
     | [] ->
       best_corner_def k u c o i 0Z b i' j'; best_corner_def k u c o (i + 1Z) 0Z b i' j'; seen_corner_def o i 0Z i' j'; seen_corner_def o (i + 1Z) 0Z i' j'; before_def i' j' i 0Z; before_def i' j' (i + 1Z) 0Z;
       (match b with Some f -> seen_corner_def o i 0Z f.part f.place; seen_corner_def o (i + 1Z) 0Z f.part f.place; before_def f.part f.place i 0Z; before_def f.part f.place (i + 1Z) 0Z | None -> ());
       item_def l 0Z; (match item o i' with Some m -> item_def m 0Z; (match m with r :: _ -> if j' < 0Z then no_corner_before r j' else () | [] -> ()) | None -> ());
       outline_far k u c o (i + 1Z) later i' j' b
     | r :: _ ->
       Rule_laws.from_def r 0Z; run_far k u c o i r 0Z r i' j' b;
       outline_far k u c o (i + 1Z) later i' j' (farthest_run k u c i 0Z r b))
let (farthest_told @ total) (k : scales) (u : t) (parts : parts) (c : corner) (o : outline) (i : t) (j : t) :
    {v : unit | match farthest k u parts c o with Some f -> farthest_says k u parts c o f i j | None -> outer_corner parts o i j === None} =
  let seen = (match parts with All -> o | First_part -> first_part o) in
  farthest_def k u parts c o; first_part_def o; Rule_laws.from_def seen 0Z;
  best_corner_def k u c seen 0Z 0Z None i j; seen_corner_def seen 0Z 0Z i j; before_def i j 0Z 0Z;
  let w = { p = i; q = 0Z; j } in corner_at_def (Outline seen) w; corner_at_def (Outline o) w; outer_corner_def parts o i j;
  item_def seen i; item_def o i; item_def ([] : outline) (i - 1Z); item_def ([] : outline) i;
  (match item seen i with Some m -> item_def m 0Z; (match m with r :: _ -> if j < 0Z then no_corner_before r j else () | [] -> ()) | None -> ());
  outline_far k u c seen 0Z seen i j None;
  match farthest k u parts c o with
  | None -> ()
  | Some f ->
    let z = { p = f.part; q = 0Z; j = f.place } in
    farthest_says_def k u parts c o f i j; outer_corner_def parts o f.part f.place; corner_at_def (Outline seen) z; corner_at_def (Outline o) z;
    item_def seen f.part; item_def o f.part; item_def ([] : outline) (f.part - 1Z); item_def ([] : outline) f.part
(* A body that is not refused has a corner, so there is always a farthest one. *)
let (some_farthest @ total) (k : scales) (u : t) (parts : parts) (c : corner) (o : {o : outline | not (no_part o)  && rings_have_three o}) : {v : unit | match farthest k u parts c o with Some _ -> true | None -> false} =
  no_part_def o; parts_have_rings_def o; rings_have_three_def o; farthest_told k u parts c o 0Z 0Z; outer_corner_def parts o 0Z 0Z;
  let w = { p = 0Z; q = 0Z; j = 0Z } in corner_at_def (Outline o) w; item_def o 0Z;
  match o with [] -> () | l :: _ -> three_corners_def l; item_def l 0Z; (match l with r :: _ -> item_def r 0Z | [] -> ())
