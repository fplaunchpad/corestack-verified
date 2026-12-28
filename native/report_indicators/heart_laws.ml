(* Section 2, the one way to treat what is missing, as laws about each figure.

   [honest]: the value is M exactly when there is a reason, so a missing figure is never a number, and a number never stands for a missing one.
   [rests_on]: a figure that names a missing cell is missing, with the reason of the first missing one in the order in which it names them. When all are known
   it has a number or reason 5, no answer.

   Figures that keep to it: both of section 3, all four of section 4, the cropped share of section 6, all four of section 8. A share of loss or gain in
   section 9 keeps to it with [strict], the years before its own cell. These depart, as the rule says, and what they do is a law of its own: the mean share of
   section 6, both figures of section 7, the mean and with [skip] the shares of section 9, the sum of section 10, and the area of section 11. *)
open Bigint
open Cell_spec
open Rule_spec
open Question_spec
open Row_laws

let[@def] honest (f : figure) : bool @ ghost = ghost_ ((f.v = m ()) === (f.reason <> 0Z))
let[@def] rests_on (cells : cell list) (f : figure) : bool @ ghost = ghost_ (
  let why = first_missing cells in honest f && (if why <> 0Z then f.reason = why && f.v = m () else f.reason = 0Z || f.reason = 5Z))

(* {1 Cells and reasons} *)

(* A cell without a reason has a value, and one with a reason has none. A known 0 is known. *)
let (cell_honest @ total) (layer : layer) (key : t) (j : t) : {u : unit | let c = cell layer key j in (c.value === Blank) === (c.why <> 0Z) && 0Z <= c.why && c.why <= 4Z && (not (c.value === Num 0Z) || c.why = 0Z)} =
  cell_def layer key j; missing_def 1Z; missing_def 2Z; missing_def 3Z; missing_def 4Z

(* The first [i] cells are known. *)
let[@def] rec known_before (l : cell list) (i : t) : bool = i <= 0Z || (match l with [] -> true | c :: r -> c.why = 0Z && known_before r (i - 1Z))
(* When a reason is found, it is that of some cell, and all cells before that one are known. *)
let rec (first_told @ total) (l : cell list) : {i : t | 0Z <= i && (if first_missing l = 0Z then i = places l && Figure_laws.all_known l else i < places l && (at l i).why = first_missing l && known_before l i)} =
  ghost_ (first_missing_def l; places_def l; places_up l; Figure_laws.all_known_def l; at_def l 0Z);
  match l with
  | [] -> 0Z
  | c :: r -> if c.why <> 0Z then begin ghost_ (places_up r; known_before_def l 0Z); 0Z end else begin let i = first_told r in ghost_ (places_up r; at_def l (i + 1Z); known_before_def l (i + 1Z)); i + 1Z end

(* {1 Numbers that are not below 0} *)

let (nearest_up @ total) (a : {a : t | 0Z <= a}) (b : {b : t | 0Z <= b}) : {u : unit | 0Z <= nearest a b} = nearest_def a b
let (times_up @ total) (a : {a : t | 0Z <= a}) (b : {b : t | 0Z <= b}) : {u : unit | 0Z <= a * b} = ()
let (figure_keeps @ total) (cells : cell list) (v : {v : t | first_missing cells <> 0Z || 0Z <= v}) : {u : unit | rests_on cells (figure cells v)} =
  let f = figure cells v in figure_def cells v; known_def v; none_def (first_missing cells); rests_on_def cells f; honest_def f
let (figure_if_keeps @ total) (cells : cell list) (answer : bool) (v : {v : t | first_missing cells <> 0Z || not answer || 0Z <= v}) : {u : unit | rests_on cells (figure_if cells answer v)} =
  let f = figure_if cells answer v in figure_if_def cells answer v; known_def v; none_def (first_missing cells); none_def 5Z; rests_on_def cells f; honest_def f
let (none_honest @ total) (why : {w : t | w <> 0Z}) : {u : unit | honest (none why)} = none_def why; honest_def (none why)
let (known_honest @ total) (v : {v : t | v <> m ()}) : {u : unit | honest (known v)} = known_def v; honest_def (known v)

(* {1 Sections that keep to the rule} *)

let (worse_keeps @ total) (second : t) (limit : t) (one : {l : cell list | all_up l}) (two : {l : cell list | all_up l}) :
    {u : unit | rests_on [ at one 0Z; at one 1Z; at two 0Z; at two 1Z; at two 2Z ] (worse_area one two)
      && rests_on (at one 0Z :: at one 1Z :: (if second = 1Z then [ at two 0Z; at two 1Z; at two 2Z ] else [ at two 3Z ])) (low_yield second limit one two)} =
  up_at one 0Z; up_at one 1Z; up_at two 0Z; up_at two 1Z; up_at two 2Z; worse_area_def one two; low_yield_def second limit one two;
  let l = [ at one 0Z; at one 1Z; at two 0Z; at two 1Z; at two 2Z ] in
  all_up_def l; all_up_def [ at one 1Z; at two 0Z; at two 1Z; at two 2Z ]; all_up_def [ at two 0Z; at two 1Z; at two 2Z ]; all_up_def [ at two 1Z; at two 2Z ]; all_up_def [ at two 2Z ]; all_up_def [];
  sum_up l; figure_keeps l (sum l);
  let other = if second = 1Z then [ at two 0Z; at two 1Z; at two 2Z ] else [ at two 3Z ] in let b = num (at one 0Z) + num (at one 1Z) > limit && sum other > limit in
  one_if_def b; figure_keeps (at one 0Z :: at one 1Z :: other) (one_if b)
let (alone_keeps @ total) (c : {c : cell | 0Z <= num c}) : {u : unit | rests_on [ c ] (alone c)} = alone_def c; figure_keeps [ c ] (num c)
let (trees_keep @ total) (part : {p : t | 0Z <= p}) (two : {l : cell list | all_up l}) : {u : unit | let down = at two 0Z in rests_on [ down ] (figure [ down ] (nearest (part * num down) 100Z))} =
  up_at two 0Z; let down = at two 0Z in times_up part (num down); nearest_up (part * num down) 100Z; figure_keeps [ down ] (nearest (part * num down) 100Z)
let (cropped_keeps @ total) (area : {c : cell | 0Z <= num c}) (c : {c : cell | 0Z <= num c}) : {u : unit | rests_on [ area; c ] (cropped_share area c)} =
  cropped_share_def area c; nearest_up (10_000Z * num c) (num area); figure_if_keeps [ area; c ] (num area <> 0Z) (nearest (10_000Z * num c) (num area))

let (percent_up @ total) (j : t) : {u : unit | 0Z <= percent_of j && percent_of j <= percent_of (j + 1Z)} = percent_of_def j; percent_of_def (j + 1Z)
(* Percent, bounds and area name v1 to v11, and the area then C. *)
let (nutrient_keeps @ total) (edge : t) (t : t) (one : {l : cell list | all_up l && places l = 11Z}) (c : {c : cell | 0Z <= num c}) :
    {u : unit | let x = share_low edge t one in let j = lows edge t one in let rises = not (falls one) in
      rests_on one (figure_if one rises (nearest (100Z * x.up) x.down)) && rests_on one (figure_if one rises (percent_of j)) && rests_on one (figure_if one rises (percent_of (j + 1Z)))
      && rests_on (with_last one c) (figure_if (with_last one c) rises (nearest (x.up * num c) (100Z * x.down)))} =
  let x = share_low edge t one in let j = lows edge t one in let rises = not (falls one) in share_low_def edge t one; percent_up j; percent_up (j + 1Z); Figure_laws.lows_up edge t one;
  (if not rises || j = 0Z || j = 11Z then () else begin
    Figure_laws.low_first edge t one (j - 1Z); Figure_laws.low_first edge t one j; is_low_def edge t (at one (j - 1Z)); is_low_def edge t (at one j);
    let v = num (at one (j - 1Z)) in let next = num (at one j) in times_up (percent_of j) (next - v); times_up (percent_of (j + 1Z) - percent_of j) (t - v) end);
  (if rises then begin nearest_up (100Z * x.up) x.down; times_up x.up (num c); nearest_up (x.up * num c) (100Z * x.down) end else ());
  figure_if_keeps one rises (nearest (100Z * x.up) x.down); figure_if_keeps one rises (percent_of j); figure_if_keeps one rises (percent_of (j + 1Z)); figure_if_keeps (with_last one c) rises (nearest (x.up * num c) (100Z * x.down))

(* {1 Sections that depart from it} *)

(* Lists with gaps. With [strict] a missing cell makes the figure missing, with the reason of the first. With [skip] it does only when none is known. *)
let (gaps_told @ total) (gaps : t) (l : cell list) :
    {u : unit | let why = gap_reason gaps l in
      if places l = 0Z then why = 5Z else if gaps = 1Z && 1Z <= knowns l then why = 0Z else why = first_missing l && (gaps <> 1Z || why <> 0Z)} =
  gap_reason_def gaps l; Figure_laws.knowns_up l; if knowns l = 0Z then Figure_laws.none_known l else ()
(* The mean share: an area of 0 comes before a missing year. *)
let (mean_share_departs @ total) (gaps : t) (area : {c : cell | 0Z <= num c}) (years : {l : cell list | all_up l}) :
    {u : unit | let f = mean_share gaps area years in honest f && f.reason = (if area.why <> 0Z then area.why else if num area = 0Z then 5Z else gap_reason gaps years)} =
  let f = mean_share gaps area years in mean_share_def gaps area years; let gap = gap_reason gaps years in none_def area.why; none_def 5Z; none_def gap; sum_up years; Figure_laws.knowns_up years;
  times_up (knowns years) (num area); let r = nearest (10_000Z * known_sum years) (knowns years * num area) in nearest_up (10_000Z * known_sum years) (knowns years * num area); known_def r; honest_def f
let (mean_trees_departs @ total) (gaps : t) (years : {l : cell list | all_up l}) : {u : unit | let f = mean_trees gaps years in honest f && f.reason = gap_reason gaps years} =
  let f = mean_trees gaps years in mean_trees_def gaps years; let gap = gap_reason gaps years in none_def gap; sum_up years; Figure_laws.knowns_up years; nearest_up (known_sum years) (knowns years); known_def (nearest (known_sum years) (knowns years)); honest_def f
let (against_mean_departs @ total) (gaps : t) (years : {l : cell list | all_up l}) (c : {c : cell | 0Z <= num c}) :
    {u : unit | let f = against_mean gaps years c in let gap = gap_reason gaps years in honest f && f.reason = (if gap <> 0Z then gap else if c.why <> 0Z then c.why else if known_sum years = 0Z then 5Z else 0Z)} =
  let f = against_mean gaps years c in against_mean_def gaps years c; let gap = gap_reason gaps years in let x = known_sum years in none_def gap; sum_up years; Figure_laws.knowns_up years;
  times_up (10_000Z * knowns years) (num c); let r = nearest (10_000Z * knowns years * num c) x in nearest_up (10_000Z * knowns years * num c) x;
  figure_if_def [ c ] (x <> 0Z) r; first_missing_def [ c ]; first_missing_def []; none_def c.why; none_def 5Z; known_def r; honest_def f
let rec (different_up @ total) (w : t) (l : t list) : {u : unit | 0Z <= different w l} = different_def w l; match l with [] -> () | v :: r -> one_if_def (v <> w && not (is_in v r)); different_up w r
(* An M in a known list has reason 4. *)
let (upstream_departs @ total) (w : t) (c : cell) : {u : unit | let f = upstream w c in honest f && f.reason = (if c.why <> 0Z then c.why else if is_in (m ()) (entries c) then 4Z else 0Z)} =
  let f = upstream w c in upstream_def w c; none_def c.why; none_def 4Z; different_up w (entries c); known_def (different w (entries c)); honest_def f
(* A blank number of fires is 0 with [quiet] = 1, and no other missing one is. *)
let (fires_depart @ total) (quiet : t) (c : {c : cell | 0Z <= num c}) : {u : unit | let f = fires quiet c in honest f && f.reason = (if quiet = 1Z && c.why = 4Z then 0Z else c.why)} =
  let f = fires quiet c in fires_def quiet c; known_def 0Z; Figure_laws.alone_is c; honest_def f
let rec (total_up @ total) (h : {h : t | 0Z <= h}) (l : {l : t list | entries_right h l && not (is_in (m ()) l)}) : {u : unit | 0Z <= total l} =
  entries_right_def h l; is_in_def (m ()) l; total_def l; match l with [] -> () | v :: r -> number_right_def h v; from_to_def 0Z v h; total_up h r
let[@def] stream_figure (c : cell) : figure = if c.why <> 0Z then none c.why else if is_in (m ()) (entries c) then none 4Z else known (total (entries c))
let (streams_depart @ total) (h : {h : t | 0Z <= h}) (c : {c : cell | value_right h c.value}) : {u : unit | let f = stream_figure c in honest f && f.reason = (if c.why <> 0Z then c.why else if is_in (m ()) (entries c) then 4Z else 0Z)} =
  let f = stream_figure c in stream_figure_def c; none_def c.why; none_def 4Z; known_def (total (entries c)); value_right_def h c.value; entries_def c; entries_right_def h []; honest_def f;
  if c.why = 0Z && not (is_in (m ()) (entries c)) then total_up h (entries c) else ()
let rec (taken_up @ total) (latest : t) (e : t) (ys : t list) (areas : {l : cell list | all_up l}) : {u : unit | match taken latest e ys areas with No_year -> true | Year (_, v) -> 0Z <= v} =
  taken_def latest e ys areas; all_up_def areas; match ys, areas with _ :: ys, _ :: areas -> taken_up latest e ys areas | _ -> ()

(* A missing year is passed over: the area is missing only when no year is taken, and then for the reason of s. *)
let (ever_departs @ total) (latest : t) (e : t) (ys : t list) (one : {l : cell list | all_up l}) :
    {u : unit | match ever_cropped latest e ys one with
      | [ v; reason; year ] -> (v = m ()) === (reason <> 0Z) && reason = (match taken latest e ys (years_of one) with Year (_, _) -> 0Z | No_year -> (at one 0Z).why) && (reason = 0Z || year = m ())
      | _ -> false} =
  let s = at one 0Z in let r = 10_000Z * num s in
  ever_cropped_def latest e ys one; years_of_def one; all_up_def one; up_at one 0Z; taken_up latest e ys (years_of one);
  figure_def [ s ] r; first_missing_def [ s ]; first_missing_def []; none_def s.why; known_def r;
  match taken latest e ys (years_of one) with Year (y, v) -> known_def v; put_def (known v) [ y ] | No_year -> put_def (figure [ s ] r) [ (if s.why = 0Z then 0Z else m ()) ]

let rec (labels_up @ total) (k : t) (l : t list) : {u : unit | 0Z <= labels k l} = labels_def k l; match l with [] -> () | v :: r -> one_if_def (v = k); labels_up k r
let rec (others_up @ total) (l : t list) : {u : unit | 0Z <= other_labels l} = other_labels_def l; match l with [] -> () | v :: r -> one_if_def (v <> 0Z && v <> 1Z && v <> 2Z && v <> 3Z); others_up r

(* {1 All figures of an answer} *)

(* The numbers of the figures, by the section: a value and its reason, and in sections 6 and 9 k and n behind the first figure, in section 11 a year. *)
let[@def] rec all_honest (l : t list) : bool = match l with v :: reason :: rest -> (if v = m () then reason <> 0Z else reason = 0Z) && all_honest rest | [] -> true | _ -> false
let[@def] says_missing (kind : t) (l : t list) : bool =
  match l with
  | v :: reason :: more when kind = 6Z || kind = 9Z || kind = 11Z -> all_honest [ v; reason ] && (if kind = 11Z then true else match more with _ :: _ :: more -> all_honest more | _ -> false)
  | _ -> all_honest l
let (put_honest @ total) (f : {f : figure | honest f}) (rest : {l : t list | all_honest l}) : {u : unit | all_honest (put f rest)} = honest_def f; put_def f rest; all_honest_def (put f rest)
let (pair_honest @ total) (f : {f : figure | honest f}) : {u : unit | all_honest [ f.v; f.reason ]} = honest_def f; all_honest_def [ f.v; f.reason ]; all_honest_def []
let (rests_honest @ total) (cells : cell list) (f : {f : figure | rests_on cells f}) : {u : unit | honest f} = rests_on_def cells f

(* Every figure of every accepted question about a watershed: M with a reason, or a number without one. *)
let (figures_honest @ total) (l : word list) (s : {s : section | Place_laws.stands l (Section s) && refusal (Section s) = 0Z}) (w : t) : {u : unit | says_missing s.kind (figures_of s w)} =
  let k = s.kind in let n = s.n in let a = s.a in let b = s.b in
  Place_laws.stands_def l (Section s); refusal_def (Section s); figures_of_def s w; Place_laws.shapes k n; is_section_def k;
  Plain.first_shape_def k n; Plain.second_shape_def k; Plain.has_second_def k; cells_of_first_def k n; cells_of_second_def k; first_right_def k a; from_to_def 0Z a 100Z;
  let one = row s.one w 0Z (cells_of_first k n) in let two = row s.two w 0Z (cells_of_second k) in
  figures_def k a b (numbers s.ys) w one two; says_missing_def k (figures_of s w); all_honest_def [];
  let x = { Plain.l; p = Plain.first_layer l; f = Plain.first_shape k n; key = w } in
  row_told x s.one 0Z (cells_of_first k n);
  let high1 (i : {i : t | 0Z <= i}) : {u : unit | k = 2Z || k = 7Z || k = 12Z || 0Z <= largest k 1Z i} = largest_def k 1Z i in
  let high2 (i : {i : t | 0Z <= i}) : {u : unit | k = 2Z || k = 12Z || 0Z <= largest k 2Z i} = largest_def k 2Z i in
  (if k = 2Z || k = 7Z || k = 12Z then () else row_up k 1Z s.one w 0Z (cells_of_first k n) (fun i -> high1 i));
  (if k = 2Z || k = 12Z then () else row_up k 2Z s.two w 0Z (cells_of_second k) (fun i -> high2 i));
  let c = at one 0Z in let d = at two 0Z in let g = at two 1Z in
  if k = 2Z then begin Figure_laws.cell_at x one 0Z; Plain.why_def x 0Z; Figure_laws.alone_is c; honest_def (alone c); put_honest (alone c) [] end
  else if k = 3Z then begin
    worse_def a b one two; worse_keeps a b one two; let f = worse_area one two in let h = low_yield a b one two in
    rests_honest [ at one 0Z; at one 1Z; at two 0Z; at two 1Z; at two 2Z ] f; rests_honest (at one 0Z :: at one 1Z :: (if a = 1Z then [ at two 0Z; at two 1Z; at two 2Z ] else [ at two 3Z ])) h;
    put_honest h []; put_honest f (put h []) end
  else if k = 4Z then begin
    trees_def a one two; up_at one 0Z; up_at two 0Z; up_at two 1Z; trees_keep a two; alone_keeps c; alone_keeps d; alone_keeps g; let f = figure [ d ] (nearest (a * num d) 100Z) in
    rests_honest [ d ] f; rests_honest [ c ] (alone c); rests_honest [ d ] (alone d); rests_honest [ g ] (alone g);
    put_honest f []; put_honest (alone g) (put f []); put_honest (alone d) (put (alone g) (put f [])); put_honest (alone c) (put (alone d) (put (alone g) (put f []))) end
  else if k = 6Z then begin
    shares_def a one two; up_at one 0Z; up_at two 0Z; let years = years_of one in years_of_def one; all_up_def one; places_def one; mean_share_departs a c years; cropped_keeps c d; let f = mean_share a c years in let h = cropped_share c d in
    rests_honest [ c; d ] h; put_honest h []; pair_honest f; put_def f (knowns years :: places years :: put h []) end
  else if k = 7Z then begin water_and_fire_def a w one two; up_at two 0Z; upstream_departs w c; fires_depart a d; put_honest (fires a d) []; put_honest (upstream w c) (put (fires a d) []) end
  else if k = 8Z then begin
    nutrient_def a b one two; up_at two 0Z; nutrient_keeps a b one d; let z = share_low a b one in let j = lows a b one in let rises = not (falls one) in
    let f1 = figure_if one rises (nearest (100Z * z.up) z.down) in let f2 = figure_if one rises (percent_of j) in let f3 = figure_if one rises (percent_of (j + 1Z)) in
    let more = with_last one d in let f4 = figure_if more rises (nearest (z.up * num d) (100Z * z.down)) in
    rests_honest one f1; rests_honest one f2; rests_honest one f3; rests_honest more f4; put_honest f4 []; put_honest f3 (put f4 []); put_honest f2 (put f3 (put f4 [])); put_honest f1 (put f2 (put f3 (put f4 []))) end
  else if k = 9Z then begin
    tree_shares_def a one two; up_at two 0Z; up_at two 1Z; mean_trees_departs a one; against_mean_departs a one d; against_mean_departs a one g; let f = mean_trees a one in let h = against_mean a one d in let i = against_mean a one g in
    put_honest i []; put_honest h (put i []); pair_honest f; put_def f (knowns one :: places one :: put h (put i [])) end
  else if k = 10Z then begin
    streams_def one; stream_figure_def c; let h = largest k 1Z 0Z in largest_def k 1Z 0Z; row_def s.one w 0Z 1Z; at_def one 0Z; cell_right k 1Z s.one w 0Z; streams_depart h c; put_honest (stream_figure c) [] end
  else if k = 11Z then begin
    ever_cropped_def a b (numbers s.ys) one; let areas = years_of one in years_of_def one; all_up_def one; places_def one; up_at one 0Z; taken_up a b (numbers s.ys) areas;
    match taken a b (numbers s.ys) areas with
    | Year (y, v) -> known_honest v; pair_honest (known v); put_def (known v) [ y ]
    | No_year -> let r = 10_000Z * num c in figure_keeps [ c ] r; rests_honest [ c ] (figure [ c ] r); pair_honest (figure [ c ] r); put_def (figure [ c ] r) [ (if c.why = 0Z then 0Z else m ()) ] end
  else begin
    weeks_def one; let e = entries c in let season = (match e with [] -> false | _ -> true) in
    labels_up 0Z e; labels_up 1Z e; labels_up 2Z e; labels_up 3Z e; others_up e;
    let f (v : t) : {f : figure | f === figure_if [ c ] season v} = figure_if [ c ] season v in
    let one (v : {v : t | 0Z <= v}) : {u : unit | honest (f v)} = figure_if_keeps [ c ] season v; rests_honest [ c ] (figure_if [ c ] season v); ignore (f v : figure) in
    one (labels 0Z e); one (labels 1Z e); one (labels 2Z e); one (labels 3Z e); one (other_labels e);
    let p4 = put (f (other_labels e)) [] in let p3 = put (f (labels 3Z e)) p4 in let p2 = put (f (labels 2Z e)) p3 in let p1 = put (f (labels 1Z e)) p2 in
    put_honest (f (other_labels e)) []; put_honest (f (labels 3Z e)) p4; put_honest (f (labels 2Z e)) p3; put_honest (f (labels 1Z e)) p2; put_honest (f (labels 0Z e)) p1 end

(* {1 The reasons of all figures}  Of each section, for its cells as they are. build.sh says the same of the answer to a question. *)

let (reason_of @ total) (cells : cell list) (v : t) : {u : unit | (figure cells v).reason = first_missing cells} = figure_def cells v; none_def (first_missing cells); known_def v
let (reason_if @ total) (cells : cell list) (ok : bool) (v : t) : {u : unit | (figure_if cells ok v).reason = (if first_missing cells <> 0Z then first_missing cells else if ok then 0Z else 5Z)} =
  figure_if_def cells ok v; none_def (first_missing cells); none_def 5Z; known_def v
let (first_two @ total) (c : cell) (d : cell) : {u : unit | first_missing [ c ] = c.why && first_missing [ c; d ] = (if c.why <> 0Z then c.why else d.why)} =
  first_missing_def [ c ]; first_missing_def [ d ]; first_missing_def [ c; d ]; first_missing_def []
let (worse_reasons @ total) (second : t) (limit : t) (one : cell list) (two : cell list) :
    {u : unit | (worse_area one two).reason = first_missing [ at one 0Z; at one 1Z; at two 0Z; at two 1Z; at two 2Z ]
      && (low_yield second limit one two).reason = first_missing (at one 0Z :: at one 1Z :: (if second = 1Z then [ at two 0Z; at two 1Z; at two 2Z ] else [ at two 3Z ]))} =
  let l = [ at one 0Z; at one 1Z; at two 0Z; at two 1Z; at two 2Z ] in worse_area_def one two; low_yield_def second limit one two; reason_of l (sum l);
  let other = if second = 1Z then [ at two 0Z; at two 1Z; at two 2Z ] else [ at two 3Z ] in reason_of (at one 0Z :: at one 1Z :: other) (one_if (num (at one 0Z) + num (at one 1Z) > limit && sum other > limit))
let (trees_reasons @ total) (part : t) (one : cell list) (two : cell list) :
    {u : unit | match trees part one two with [ _; up; _; down; _; farm; _; more ] -> up = (at one 0Z).why && down = (at two 0Z).why && farm = (at two 1Z).why && more = (at two 0Z).why | _ -> false} =
  let u = at one 0Z in let d = at two 0Z in let g = at two 1Z in let v = nearest (part * num d) 100Z in let f = figure [ d ] v in
  trees_def part one two; Figure_laws.alone_is u; Figure_laws.alone_is d; Figure_laws.alone_is g; reason_of [ d ] v; first_two d d;
  put_def f []; let p = put f [] in put_def (alone g) p; let p = put (alone g) p in put_def (alone d) p; put_def (alone u) (put (alone d) p)
let (shares_reasons @ total) (gaps : t) (one : cell list) (two : cell list) :
    {u : unit | let area = at one 0Z in let c = at two 0Z in match shares gaps one two with
      | [ _; share; _; _; _; cropped ] -> share = (if area.why <> 0Z then area.why else if num area = 0Z then 5Z else gap_reason gaps (years_of one))
        && cropped = (if area.why <> 0Z then area.why else if c.why <> 0Z then c.why else if num area = 0Z then 5Z else 0Z)
      | _ -> false} =
  let area = at one 0Z in let c = at two 0Z in let years = years_of one in let gap = gap_reason gaps years in
  shares_def gaps one two; mean_share_def gaps area years; none_def area.why; none_def 5Z; none_def gap; known_def (nearest (10_000Z * known_sum years) (knowns years * num area));
  cropped_share_def area c; reason_if [ area; c ] (num area <> 0Z) (nearest (10_000Z * num c) (num area)); first_two area c;
  let p = put (cropped_share area c) [] in put_def (cropped_share area c) []; put_def (mean_share gaps area years) (knowns years :: places years :: p)
let (water_reasons @ total) (quiet : t) (w : t) (one : cell list) (two : cell list) :
    {u : unit | let c = at one 0Z in let d = at two 0Z in match water_and_fire quiet w one two with
      | [ _; up; _; fire ] -> up = (if c.why <> 0Z then c.why else if is_in (m ()) (entries c) then 4Z else 0Z) && fire = (if quiet = 1Z && d.why = 4Z then 0Z else d.why)
      | _ -> false} =
  let c = at one 0Z in let d = at two 0Z in water_and_fire_def quiet w one two; upstream_def w c; none_def c.why; none_def 4Z; known_def (different w (entries c));
  fires_def quiet d; known_def 0Z; Figure_laws.alone_is d; put_def (fires quiet d) []; put_def (upstream w c) (put (fires quiet d) [])
let (nutrient_reasons @ total) (edge : t) (t : t) (one : cell list) (two : cell list) :
    {u : unit | let missing = first_missing one in let c = at two 0Z in let fall = if falls one then 5Z else 0Z in let why = if missing <> 0Z then missing else fall in match nutrient edge t one two with
      | [ _; percent; _; low; _; high; _; area ] -> percent = why && low = why && high = why && area = (if missing <> 0Z then missing else if c.why <> 0Z then c.why else fall)
      | _ -> false} =
  let x = share_low edge t one in let j = lows edge t one in let c = at two 0Z in let rises = not (falls one) in let more = with_last one c in
  let v1 = nearest (100Z * x.up) x.down in let v2 = percent_of j in let v3 = percent_of (j + 1Z) in let v4 = nearest (x.up * num c) (100Z * x.down) in
  nutrient_def edge t one two; Figure_laws.last_missing one c; reason_if one rises v1; reason_if one rises v2; reason_if one rises v3; reason_if more rises v4;
  let p = put (figure_if more rises v4) [] in put_def (figure_if more rises v4) []; put_def (figure_if one rises v3) p; let p = put (figure_if one rises v3) p in
  put_def (figure_if one rises v2) p; put_def (figure_if one rises v1) (put (figure_if one rises v2) p)
let (loss_reasons @ total) (gaps : t) (one : cell list) (two : cell list) :
    {u : unit | let gap = gap_reason gaps one in let d = at two 0Z in let g = at two 1Z in let nothing = if known_sum one = 0Z then 5Z else 0Z in match tree_shares gaps one two with
      | [ _; mean; _; _; _; loss; _; gain ] -> mean = gap && loss = (if gap <> 0Z then gap else if d.why <> 0Z then d.why else nothing) && gain = (if gap <> 0Z then gap else if g.why <> 0Z then g.why else nothing)
      | _ -> false} =
  let gap = gap_reason gaps one in let x = known_sum one in let k = knowns one in let d = at two 0Z in let g = at two 1Z in
  tree_shares_def gaps one two; mean_trees_def gaps one; none_def gap; known_def (nearest x k); against_mean_def gaps one d; against_mean_def gaps one g; first_two d g; first_two g d;
  reason_if [ d ] (x <> 0Z) (nearest (10_000Z * k * num d) x); reason_if [ g ] (x <> 0Z) (nearest (10_000Z * k * num g) x);
  let p = put (against_mean gaps one g) [] in put_def (against_mean gaps one g) []; put_def (against_mean gaps one d) p; put_def (mean_trees gaps one) (k :: places one :: put (against_mean gaps one d) p)
let (streams_reasons @ total) (one : cell list) : {u : unit | let c = at one 0Z in match streams one with [ _; r ] -> r = (if c.why <> 0Z then c.why else if is_in (m ()) (entries c) then 4Z else 0Z) | _ -> false} =
  let c = at one 0Z in streams_def one; stream_figure_def c; none_def c.why; none_def 4Z; known_def (total (entries c)); put_def (stream_figure c) []
let (ever_reasons @ total) (latest : t) (e : t) (ys : t list) (one : cell list) :
    {u : unit | match ever_cropped latest e ys one with [ _; r; _ ] -> r = (match taken latest e ys (years_of one) with Year (_, _) -> 0Z | No_year -> (at one 0Z).why) | _ -> false} =
  let s = at one 0Z in let v = 10_000Z * num s in ever_cropped_def latest e ys one; reason_of [ s ] v; first_two s s;
  match taken latest e ys (years_of one) with Year (y, v) -> known_def v; put_def (known v) [ y ] | No_year -> put_def (figure [ s ] v) [ (if s.why = 0Z then 0Z else m ()) ]
let (weeks_reasons @ total) (one : cell list) :
    {u : unit | let c = at one 0Z in let why = if c.why <> 0Z then c.why else (match entries c with [] -> 5Z | _ -> 0Z) in match weeks one with
      | [ _; r0; _; r1; _; r2; _; r3; _; r4 ] -> r0 = why && r1 = why && r2 = why && r3 = why && r4 = why
      | _ -> false} =
  let c = at one 0Z in let l = entries c in let ok = (match l with [] -> false | _ -> true) in weeks_def one; first_two c c;
  let v0 = labels 0Z l in let v1 = labels 1Z l in let v2 = labels 2Z l in let v3 = labels 3Z l in let v4 = other_labels l in
  reason_if [ c ] ok v0; reason_if [ c ] ok v1; reason_if [ c ] ok v2; reason_if [ c ] ok v3; reason_if [ c ] ok v4;
  let p = put (figure_if [ c ] ok v4) [] in put_def (figure_if [ c ] ok v4) []; let q = put (figure_if [ c ] ok v3) p in put_def (figure_if [ c ] ok v3) p;
  let r = put (figure_if [ c ] ok v2) q in put_def (figure_if [ c ] ok v2) q; put_def (figure_if [ c ] ok v1) r; put_def (figure_if [ c ] ok v0) (put (figure_if [ c ] ok v1) r)
