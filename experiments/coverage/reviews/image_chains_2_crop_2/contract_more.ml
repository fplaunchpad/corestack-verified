(* Laws for contract.ml of crop, about the parts that both statements take from one word. Each says in comparisons, sums and products what the word means. *)
open Bigint
(* A line in which no question is written gets 2 alone. *)
let (no_question_alone @ total) (l : {l : Word_spec.word list | Crop_form.crop_in l === None}) : {u : unit | Question_spec.reply l === [ Some 2Z ]} =
  Question_spec.reply_def l; Cell_spec.refuse_def 2Z; match Crop_form.crop_in l with None -> () | Some _ -> ()
(* A line through pairs has the least sum of squares: for every other slope and offset the sum is larger. [e_of] is 0 when all x are equal. *)
let (line_is_least @ total) (l : {l : Line_spec.pair list | Least_laws.proper l && not (Line_spec.e_of (Line_spec.sums_of l) = 0Z)}) (a : {a : Frac_spec.frac | 0Z < a.Frac_spec.low}) (b : {b : Frac_spec.frac | 0Z < b.Frac_spec.low}) :
    {u : unit | let s = Line_spec.sums_of l in let best = Least_laws.sum_of_squares (Line_spec.slope s) (Line_spec.offset s) l in let other = Least_laws.sum_of_squares a b l in
      0Z < best.Frac_spec.low && 0Z < other.Frac_spec.low && (Best_line_laws.less best other || (Best_line_laws.same best other && Best_line_laws.same a (Line_spec.slope s) && Best_line_laws.same b (Line_spec.offset s)))} = Best_line_laws.least l a b
(* The pairs of a question that is not refused are such pairs. Where [figures_told] speaks of a line, not all their x are equal. *)
let (its_line @ total) (q : {q : Crop_form.crop | More_laws.why_not q = 0Z}) : {u : unit | let l = More_laws.its_pairs q q.Crop_form.first in Least_laws.proper l && (not (More_laws.is_line q l) || not (Line_spec.e_of (Line_spec.sums_of l) = 0Z))} =
  More_laws.refused_when q; Question_spec.answer_def q; Cell_spec.refuse_def 2Z; Cell_spec.refuse_def (Crop_spec.refusal q); Rule_laws.good_is q; Date_laws.pairs_are q q.Crop_form.first; More_laws.pairs_told q q.Crop_form.first; More_laws.line_is q;
  let l = Plain_crop.used q q.Crop_form.first in let f = Plain_line.fit_of l in let s = Line_spec.sums_of l in In_fits__Series_laws.fit_told l q.Crop_form.pairs; In_fits__Series_spec.because_def q.Crop_form.pairs s; Plain_line.no_line_def f q.Crop_form.pairs
(* A value of the line at [x] is slope x + offset. *)
let (on_the_line @ total) (l : {l : Line_spec.pair list | Least_laws.proper l && not (Line_spec.e_of (Line_spec.sums_of l) = 0Z)}) (x : {x : Frac_spec.frac | 0Z < x.Frac_spec.low}) :
    {u : unit | let s = Line_spec.sums_of l in let m = Line_spec.slope s in let c = Line_spec.offset s in let v = Plain_line.height (Plain_line.fit_of l) x in
      Best_line_laws.same v { Frac_spec.top = m.Frac_spec.top * x.Frac_spec.top * c.Frac_spec.low + c.Frac_spec.top * (m.Frac_spec.low * x.Frac_spec.low); low = m.Frac_spec.low * x.Frac_spec.low * c.Frac_spec.low }} =
  let s = Line_spec.sums_of l in In_fits__Series_laws.fit_told l 0Z; In_fits__Series_laws.is_fit_def s (Plain_line.fit_of l); Least_laws.e_up l; Least_laws.pairs_up l; (let n = s.Line_spec.n in let e = Line_spec.e_of s in let _ : {u : unit | n = 0Z || e = 0Z || not (n * e = 0Z)} = () in ()); In_fits__Series_laws.height_told s (Plain_line.fit_of l) x; Line_spec.on_line_def s x; Frac_spec.product_of_def (Line_spec.slope s) x; Frac_spec.sum_of_def (Frac_spec.product_of (Line_spec.slope s) x) (Line_spec.offset s);
  Best_line_laws.same_def (Plain_line.height (Plain_line.fit_of l) x) (Line_spec.on_line s x)
(* The median of one value is this value, and that of two is half their sum. *)
let (median_of_two @ total) (x : {x : Frac_spec.frac | 0Z < x.Frac_spec.low}) (y : {y : Frac_spec.frac | 0Z < y.Frac_spec.low}) :
    {u : unit | Plain_middle.centre [ x ] === x && (let m = Plain_middle.centre [ x; y ] in 2Z * m.Frac_spec.top * (x.Frac_spec.low * y.Frac_spec.low) = m.Frac_spec.low * (x.Frac_spec.top * y.Frac_spec.low + y.Frac_spec.top * x.Frac_spec.low))} =
  Order_laws.is_up_def x; Order_laws.is_up_def y; Order_laws.all_up_def []; Order_laws.all_up_def [ x ]; Order_laws.all_up_def [ y ]; Order_laws.all_up_def [ x; y ]; Middle_laws.centre_is [ x ]; Middle_laws.centre_is [ x; y ];
  let l = [ x; y ] in Frac_spec.middle_def [ x ]; Frac_spec.middle_def l; Frac_spec.many_def []; Frac_spec.many_def [ x ]; Frac_spec.many_def [ y ]; Frac_spec.many_def l; Frac_spec.in_order_def []; Frac_spec.in_order_def [ x ]; Frac_spec.in_order_def [ y ]; Frac_spec.in_order_def l;
  Frac_spec.put_in_def x []; Frac_spec.put_in_def y []; Frac_spec.put_in_def x [ y ]; Frac_spec.middle_in_def [ x ] 1Z; let s = Frac_spec.in_order l in Frac_spec.middle_in_def s 2Z;
  Frac_spec.number_def [ x ] 1Z; Frac_spec.number_def [ x; y ] 1Z; Frac_spec.number_def [ y; x ] 1Z; Frac_spec.number_def [ x; y ] 2Z; Frac_spec.number_def [ y; x ] 2Z; Frac_spec.number_def [ x ] 1Z; Frac_spec.number_def [ y ] 1Z; Frac_spec.mean_of_def x y; Frac_spec.mean_of_def y x
(* The figure that is given for v with the scale a / b lies above v a / b - 1/2 and not above v a / b + 1/2, so a half goes up. *)
let (a_half_goes_up @ total) (r : Bigint.t) (v : Frac_spec.frac) (s : Frac_spec.scale) :
    {u : unit | In_fits__Plain_series.is_near (Some r) v s === (let p = v.Frac_spec.top * s.Frac_spec.a in let q = v.Frac_spec.low * s.Frac_spec.b in p + p - q < r * q + r * q && r * q + r * q <= p + p + q)} =
  In_fits__Plain_series.is_near_def (Some r) v s; Plain.is_nearest_def (v.Frac_spec.top * s.Frac_spec.a) (v.Frac_spec.low * s.Frac_spec.b) r
(* The number under a decimal: 1 for e = 0, and twice as large for the next e, whatever e is. *)
let (powers_of_two @ total) (e : {e : Bigint.t | 0Z <= e}) : {u : unit | Plain_image.power_of_2 0Z = 1Z && Plain_image.power_of_2 (e + 1Z) = 2Z * Plain_image.power_of_2 e} = Plain_image.power_of_2_def 0Z; Plain_image.power_of_2_def (e + 1Z)
(* The index of an image, from the values P and Q of its two bands. Where both are at least 0, or `below` is 1, and P + Q is not 0, it is x with x (P + Q) = P - Q. *)
let (index_told @ total) (c : Chain_spec.chain) (s : Chain_spec.shot) (p : {p : Frac_spec.frac | Plain_image.band_value c false s === Some p}) (r : {r : Frac_spec.frac | Plain_image.band_value c true s === Some r
      && (not (c.Chain_spec.strict === true) || (0Z <= p.Frac_spec.top && 0Z <= r.Frac_spec.top)) && not (p.Frac_spec.top * r.Frac_spec.low + r.Frac_spec.top * p.Frac_spec.low = 0Z)}) :
    {u : unit | match Plain_image.own_index c s with None -> false | Some x -> x.Frac_spec.top * (p.Frac_spec.top * r.Frac_spec.low + r.Frac_spec.top * p.Frac_spec.low) = x.Frac_spec.low * (p.Frac_spec.top * r.Frac_spec.low - r.Frac_spec.top * p.Frac_spec.low)} =
  Plain_image.own_index_def c s; Plain_image.below_0_def p r; Plain_image.add_up_to_0_def p r; Plain_image.quotient_def p r; let u = p.Frac_spec.top * r.Frac_spec.low in let v = r.Frac_spec.top * p.Frac_spec.low in
  let _ : {w : unit | (v - u) * (u + v) = (0Z - (u + v)) * (u - v) && (u - v) * (u + v) = (u + v) * (u - v)} = () in ()
(* None when one of the values is below 0 and `below` is 0. Where P + Q is 0 it is 0 with `zero` = 1, and none with 0. *)
let (index_below_0 @ total) (c : {c : Chain_spec.chain | c.Chain_spec.strict === true}) (s : Chain_spec.shot) (p : {p : Frac_spec.frac | Plain_image.band_value c false s === Some p}) (r : {r : Frac_spec.frac | Plain_image.band_value c true s === Some r
      && (p.Frac_spec.top < 0Z || r.Frac_spec.top < 0Z)}) : {u : unit | Plain_image.own_index c s === None} = Plain_image.own_index_def c s; Plain_image.below_0_def p r
let (index_at_0 @ total) (c : Chain_spec.chain) (s : Chain_spec.shot) (p : {p : Frac_spec.frac | Plain_image.band_value c false s === Some p}) (r : {r : Frac_spec.frac | Plain_image.band_value c true s === Some r
      && (not (c.Chain_spec.strict === true) || (0Z <= p.Frac_spec.top && 0Z <= r.Frac_spec.top)) && p.Frac_spec.top * r.Frac_spec.low + r.Frac_spec.top * p.Frac_spec.low = 0Z}) :
    {u : unit | match Plain_image.own_index c s with None -> not (c.Chain_spec.zeroed === true) | Some x -> c.Chain_spec.zeroed === true && x.Frac_spec.top = 0Z} =
  Plain_image.own_index_def c s; Plain_image.below_0_def p r; Plain_image.add_up_to_0_def p r
(* The value of a band of an image that names sensor [k]: none when a quality number is missing or shares a bit with its mask, and else what [known] makes of the stored number. *)
let[@def] value_by (k : Chain_spec.sensor) (s : Chain_spec.shot) (second : bool) : Frac_spec.frac option =
  if Plain_image.is_dim s.Chain_spec.qualities k.Chain_spec.masks then None
  else if second then Plain_image.known s.Chain_spec.stored_q k.Chain_spec.for_q k.Chain_spec.range else Plain_image.known s.Chain_spec.stored_p k.Chain_spec.for_p k.Chain_spec.range
let (band_told @ total) (q : Crop_form.crop) (k : Chain_spec.sensor) (s : {s : Chain_spec.shot | More_laws.sensor_named s.Chain_spec.made_by q.Crop_form.sensors === Some k}) (second : bool) :
    {u : unit | Plain_image.band_value (Crop_form.chain_of q) second s === value_by k s second} =
  let c = Crop_form.chain_of q in Crop_form.chain_of_def q; More_laws.named_is s.Chain_spec.made_by q.Crop_form.sensors; Plain_image.band_value_def c second s; value_by_def k s second
(* Each mask counts: with one more in front, an image is dimmed by it alone, or by the others. *)
let (each_mask @ total) (v : Bigint.t option) (m : Bigint.t) (l : Bigint.t option list) (k : Bigint.t list) :
    {u : unit | Plain_image.is_dim (v :: l) (m :: k) === ((match v with None -> true | Some v -> not (Plain_values.bits_of_both v m 0Z 16Z)) || Plain_image.is_dim l k)} = Plain_image.is_dim_def (v :: l) (m :: k)
(* A value top / low is beyond the limits lo / by and hi / by when it is below the first or above the second. One at a limit is not. *)
let (at_a_limit @ total) (top : Bigint.t) (low : Bigint.t) (n : Asked_spec.limits) (r : {r : Asked_spec.limits option | r === Some n}) :
    {u : unit | not (Plain_image.is_beyond top low r) === (n.Asked_spec.lo * low <= top * n.Asked_spec.below_by && top * n.Asked_spec.below_by <= n.Asked_spec.hi * low)} = Plain_image.is_beyond_def top low r
(* The last place in the order of a list, the worst quality of a date: it is one of the list, and none stands behind it. *)
let (none_behind @ total) (l : {l : Frac_spec.frac list | Order_laws.all_up l && not (l === [])}) : {u : unit | let w = Plain_middle.at_place l (Plain_middle.size_of l) l in Order_laws.holds w l && Order_laws.behind_many w l = 0Z} =
  let k = Frac_spec.many l in Middle_laws.counts_are (Frac_spec.whole 0Z) l; Order_laws.many_up l; Middle_laws.at_place_is l k; Order_laws.place_is_rank l k; let w = Plain_middle.at_place l k l in Order_laws.ranked_def l k w; Order_laws.counts_up w l
