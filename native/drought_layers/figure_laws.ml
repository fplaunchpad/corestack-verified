(* Sections 3 and 4: the figures of figure_spec.ml are those that plain_figures.ml says of the numbers of the line and of its answer. *)
open Bigint
open Figure_spec
open Question_spec
open Plain
open Plain_figures
open Read_laws

(* {1 Sums} *)

let (counts_is @ total) (ratio : bool) (g : t) (m : member) : {u : unit | counts ratio g m === (m.group = g && has_value m.first && (not ratio || has_value m.second))} = counts_def ratio g m
let rec (sums_are @ total) (g : t) (l : member list) (v : t) :
    {u : unit | tally false g l = total Values g l && tally true g l = total Pairs g l && above false g l = total Products g l && above true g l = total Firsts g l && below false g l = total Weights g l && below true g l = total Seconds g l
      && heavier g l v = total Weights g l - total (Weights_upto v) g l && lighter g l v = total (Weights_upto (v - 1Z)) g l} =
  tally_def false g l; tally_def true g l; above_def false g l; above_def true g l; below_def false g l; below_def true g l; heavier_def g l v; lighter_def g l v;
  total_def Values g l; total_def Pairs g l; total_def Products g l; total_def Firsts g l; total_def Weights g l; total_def Seconds g l; total_def (Weights_upto v) g l; total_def (Weights_upto (v - 1Z)) g l;
  match l with
  | [] -> ()
  | m :: rest ->
    sums_are g rest v; counts_is false g m; counts_is true g m; has_value_def m.first; has_value_def m.second; worth_def m.first; worth_def m.second;
    adds_def Values g m; adds_def Pairs g m; adds_def Products g m; adds_def Firsts g m; adds_def Weights g m; adds_def Seconds g m; adds_def (Weights_upto v) g m; adds_def (Weights_upto (v - 1Z)) g m

let (turned_is @ total) (turn : turn) (a : t) (b : {b : t | 0Z < b}) : {u : unit | turned (turn_mark turn) a b (rounded turn a b)} =
  let x = rounded turn a b in rounded_def turn a b; turn_mark_def turn; turned_def (turn_mark turn) a b x;
  match turn with
  | Nearest -> let _ : {u : unit | x * (2Z * b) <= 2Z * a + b && 2Z * a + b < x * (2Z * b) + 2Z * b && x * (2Z * b) = 2Z * (x * b)} = () in ()
  | Down -> ()
  | Up -> let q = ghost_ ((0Z - a) / b) in let _ : {u : unit | q * b <= 0Z - a && 0Z - a < q * b + b && x * b = 0Z - q * b} = () in ()

(* {1 The median} *)

let rec (occurs_is @ total) (g : t) (l : member list) (v : t) : {u : unit | occurs g l v === (1Z <= Groups.sum_of (Groups.Has (g, v)) l)} =
  let h = Groups.Has (g, v) in occurs_def g l v; Groups.sum_of_def h l;
  match l with [] -> () | m :: rest -> occurs_is g rest v; Groups.gives_def h m; Groups.no_less h rest; counts_is false g m; has_value_def m.first; worth_def m.first
type heavy = {l : member list | Groups.sum_of Groups.Light l = 0Z}
let rec (upto_grows @ total) (g : t) (l : heavy) (v : t) (w : {w : t | v <= w}) : {u : unit | 0Z <= total (Weights_upto v) g l && total (Weights_upto v) g l <= total (Weights_upto w) g l} =
  total_def (Weights_upto v) g l; total_def (Weights_upto w) g l; Groups.sum_of_def Groups.Light l;
  match l with [] -> () | m :: rest -> Groups.gives_def Groups.Light m; Groups.no_less Groups.Light rest; Groups.weight_adds g v m; Groups.weight_adds g w m; upto_grows g rest v w
(* The highest value below [v]. When the values below [v] have half of the weight, it reaches half. *)
let rec (highest_below @ total) (g : t) (l : heavy) (v : t) : {r : value | match r with
    | Missing -> total (Weights_upto (v - 1Z)) g l = 0Z
    | Known w -> w < v && 1Z <= Groups.sum_of (Groups.Has (g, w)) l && total (Weights_upto w) g l = total (Weights_upto (v - 1Z)) g l} =
  ghost_ (total_def (Weights_upto (v - 1Z)) g l; Groups.sum_of_def Groups.Light l);
  match l with
  | [] -> Missing
  | m :: rest ->
    ghost_ (Groups.gives_def Groups.Light m; Groups.no_less Groups.Light rest);
    let r = highest_below g rest v in
    ghost_ (Groups.weight_adds g (v - 1Z) m);
    let keep (w : {w : t | r === Known w}) : {u : unit | total (Weights_upto w) g l = adds (Weights_upto w) g m + total (Weights_upto w) g rest && (Groups.sum_of (Groups.Has (g, w)) rest <= Groups.sum_of (Groups.Has (g, w)) l)} =
      total_def (Weights_upto w) g l; Groups.sum_of_def (Groups.Has (g, w)) l; Groups.gives_def (Groups.Has (g, w)) m; Groups.weight_adds g w m in
    match m.first with
    | Known a when m.group = g && a < v && (match r with Missing -> true | Known w -> w < a) ->
      ghost_ (upto_grows g rest a (v - 1Z); (match r with Missing -> () | Known w -> upto_grows g rest w a);
        total_def (Weights_upto a) g l; Groups.weight_adds g a m; let h = Groups.Has (g, a) in Groups.sum_of_def h l; Groups.gives_def h m; Groups.no_less h rest);
      Known a
    | _ -> ghost_ (match r with Missing -> () | Known w -> Groups.weight_adds g w m; keep w); r

(* A value that is above all in the group. *)
let rec (beyond @ total) (g : t) (l : heavy) : {v : t | total (Weights_upto (v - 1Z)) g l = total Weights g l} =
  ghost_ (Groups.sum_of_def Groups.Light l);
  match l with
  | [] -> ghost_ (total_def (Weights_upto (-1Z)) g l; total_def Weights g l); 0Z
  | m :: rest ->
    ghost_ (Groups.gives_def Groups.Light m; Groups.no_less Groups.Light rest);
    let v = beyond g rest in
    let r = match m.first with Known a when v <= a -> a + 1Z | _ -> v in
    ghost_ (upto_grows g rest (v - 1Z) (r - 1Z); Groups.upto_up g rest (r - 1Z); total_def (Weights_upto (r - 1Z)) g l; total_def Weights g l; Groups.weight_adds g (r - 1Z) m); r
let rec (a_value @ total) (g : t) (l : {l : member list | total Values g l <> 0Z}) : {v : t | 1Z <= Groups.sum_of (Groups.Has (g, v)) l} =
  ghost_ (total_def Values g l);
  match l with
  | [] -> 0Z
  | m :: rest ->
    ghost_ (adds_def Values g m);
    (match m.first with
     | Known a when m.group = g -> ghost_ (let h = Groups.Has (g, a) in Groups.sum_of_def h l; Groups.gives_def h m; Groups.no_less h rest); a
     | _ -> let v = a_value g rest in ghost_ (let h = Groups.Has (g, v) in Groups.sum_of_def h l; Groups.gives_def h m); v)
let rec (values_up @ total) (g : t) (l : member list) (v : t) : {u : unit | 0Z <= total Values g l && (Groups.sum_of (Groups.Has (g, v)) l <= total Values g l)} =
  let h = Groups.Has (g, v) in total_def Values g l; Groups.sum_of_def h l; match l with [] -> () | m :: rest -> adds_def Values g m; Groups.gives_def h m; values_up g rest v

let (median_says @ total) (g : t) (l : heavy) : {u : unit | match lowest g l l with
    | Missing -> total Values g l = 0Z
    | Known x -> 1Z <= total Values g l && occurs g l x && 2Z * heavier g l x <= below false g l && 2Z * lighter g l x < below false g l} =
  Groups.lowest_is g l l;
  let reached (v : t) : {u : unit | total (Weights_upto (v - 1Z)) g l = 0Z || 2Z * total (Weights_upto (v - 1Z)) g l < total Weights g l || (match lowest g l l with Missing -> false | Known x -> x < v)} =
    match highest_below g l v with Missing -> () | Known w -> is_half_def g l w; if is_half g l w then Groups.lowest_least g l l w else () in
  match lowest g l l with
  | Missing -> if total Values g l = 0Z then () else begin let v = a_value g l in Groups.has_weight g l v; reached (beyond g l) end
  | Known x -> values_up g l x; occurs_is g l x; sums_are g l x; is_half_def g l x; Groups.has_weight g l x; reached x

(* {1 The answer for figures} *)

let rec (pairs_up @ total) (g : t) (l : member list) : {u : unit | 0Z <= total Pairs g l && 0Z <= total Values g l && total Pairs g l <= total Values g l} =
  total_def Pairs g l; total_def Values g l; match l with [] -> () | m :: rest -> adds_def Pairs g m; adds_def Values g m; pairs_up g rest
let[@def] there (v : value) : t = match v with Missing -> 0Z | Known _ -> 1Z
let[@def] shown (v : value) : t = match v with Missing -> 0Z | Known x -> x
let rec (weights_there @ total) (g : t) (l : {l : heavy | total Values g l <> 0Z}) : {u : unit | 1Z <= total Weights g l} = let v = a_value g l in Groups.has_weight g l v
let (figure_is @ total) (l : t list) (figure : {f : figure | number_at l 1Z = figure_mark f}) (turn : {f : turn | number_at l 2Z = turn_mark f}) (g : t) (m : heavy) :
    {u : unit | let v = figure_of figure turn (number_at l 3Z) g m in figure_says l m g (there v) (shown v)} =
  let times = number_at l 3Z in let v = figure_of figure turn times g m in
  figure_of_def figure turn times g m; figure_says_def l m g (there v) (shown v); there_def v; shown_def v; figure_mark_def figure; sums_are g m 0Z; pairs_up g m;
  match figure with
  | Mean -> if total Values g m = 0Z then () else begin weights_there g m; turned_is turn (times * total Products g m) (total Weights g m) end
  | Ratio -> if total Pairs g m = 0Z || total Seconds g m <= 0Z then () else turned_is turn (times * total Firsts g m) (total Seconds g m)
  | Median -> median_says g m

let rec (groups_are @ total) (l : t list) (figure : {f : figure | number_at l 1Z = figure_mark f}) (turn : {f : turn | number_at l 2Z = turn_mark f}) (m : heavy) (a : t list) (g : {g : t | 1Z <= g})
    (rest : {u : unit | rest_at a (2Z * g - 1Z) === values_out (figures figure turn (number_at l 3Z) m g (number_at l 4Z)) && 2Z * g - 1Z <= amount a}) :
    {u : unit | groups_say l m a g && (number_at l 4Z < g - 1Z || amount a = 2Z * number_at l 4Z + 1Z)} =
  let times = number_at l 3Z in let last = number_at l 4Z in let r = figures figure turn times m g last in let p = 2Z * g - 1Z in
  figures_def figure turn times m g last; groups_say_def l m a g; values_out_def r; step a p; step a (p + 1Z); at_end a p;
  if g <= last then begin
    let v = figure_of figure turn times g m in figure_is l figure turn g m; there_def v; shown_def v; groups_are l figure turn m a (g + 1Z) ()
  end else ()
[@@decreases let last = number_at l 4Z in if g <= last then last + 1Z - g else 0Z]

let (figures_told @ total) (l : t list) (figure : figure) (turn : turn) (times : t) (groups : t)
    (m : {m : member list | let q = Figures (figure, turn, times, groups, m) in stands l q && refusal q = 0Z}) : {u : unit | figures_answer l (0Z :: answer (Figures (figure, turn, times, groups, m)))} =
  let q = Figures (figure, turn, times, groups, m) in let f = answer q in let a = 0Z :: f in
  stands_def l q; refusal_def q; answer_def q; figures_answer_def l a; Groups.heavy m; start a; step a 0Z; amount_def a; amount_up f; groups_are l figure turn m a 1Z ()

(* {1 Section 4} *)

let (rounded_is @ total) (l : t list) (half : {h : half | match h with Even -> number_at l 1Z = 0Z | Upward -> number_at l 1Z = 1Z}) (p : t) (q : {q : t | 0Z < q}) (k : t) :
    {u : unit | rounds_below l p q k === (whole half (p * number_at l 3Z) q < k)} =
  let a = p * number_at l 3Z in let v = 2Z * a + q in let w = v / (2Z * q) in
  rounds_below_def l p q k; whole_def half a q; is_odd_def k;
  let _ : {u : unit | w * (2Z * q) <= v && v < w * (2Z * q) + 2Z * q && w * (2Z * q) = 2Z * (w * q)} = () in
  let _ : {u : unit | (v mod (2Z * q) = 0Z) === (v = 2Z * (w * q))} = () in
  if w < k then (let _ : {u : unit | (w + 1Z) * q <= k * q} = () in if w + 1Z < k then (let _ : {u : unit | (w + 2Z) * q <= k * q} = () in ()) else ())
  else (let _ : {u : unit | k * q <= w * q} = () in if k < w then (let _ : {u : unit | (k + 1Z) * q <= w * q} = () in ()) else ())
(* The marks of a line for section 4. *)
let[@def] is_store (l : t list) (half : half) (kind : kind) (limit : limit) : bool =
  (match half with Even -> number_at l 1Z = 0Z | Upward -> number_at l 1Z = 1Z) && (match kind with Int16 -> number_at l 2Z = 0Z | Uint16 -> number_at l 2Z = 1Z)
  && (match limit with No_limit -> number_at l 4Z = 0Z | Below (a, b) -> number_at l 4Z = 1Z && number_at l 5Z = a && number_at l 6Z = b | Upto (a, b) -> number_at l 4Z = 2Z && number_at l 5Z = a && number_at l 6Z = b)
let[@def] back_mark (f : fraction) : t = match f with No_number -> 0Z | Over _ -> 1Z
let[@def] back_number (f : fraction) : t = match f with No_number -> 0Z | Over (p, _) -> p
let (value_is @ total) (l : t list) (half : half) (kind : kind) (limit : {b : limit | is_store l half kind b}) (is_there : t) (p : t) (q : {q : t | is_there = 0Z || 0Z < q}) :
    {u : unit | let s = store half kind (number_at l 3Z) limit (if is_there = 0Z then No_number else Over (p, q)) in let b = read_back kind (number_at l 3Z) s.number in
      value_says l is_there p q s.number (word_out s.word) (Map_spec.one_if s.moved) (back_mark b) (back_number b)} =
  let scale = number_at l 3Z in let v = if is_there = 0Z then No_number else Over (p, q) in let s = store half kind scale limit v in let b = read_back kind scale s.number in
  is_store_def l half kind limit; store_def half kind scale limit v; word_out_def s.word; Map_spec.one_if_def s.moved; back_mark_def b; back_number_def b; read_back_def kind scale s.number;
  value_says_def l is_there p q s.number (word_out s.word) (Map_spec.one_if s.moved) (back_mark b) (back_number b);
  code_of_def kind; lowest_of_def kind; highest_of_def kind; bottom_def l; top_def l;
  if is_there = 0Z then ()
  else begin
    rounded_is l half p q (bottom l); rounded_is l half p q (top l + 1Z); rounded_is l half p q s.number; rounded_is l half p q (s.number + 1Z);
    on_this_side_def l p q; on_this_side_def l s.number scale
  end

let rec (values_are @ total) (l : t list) (half : half) (kind : kind) (limit : {b : limit | is_store l half kind b}) (a : t list) (i : {i : t | 0Z <= i && i <= number_at l 7Z && fractions_fit l (8Z + 3Z * i) (number_at l 7Z - i)})
    (rest : {u : unit | rest_at a (5Z * i + 1Z) === stored_out kind (number_at l 3Z) (store_all half kind (number_at l 3Z) limit (fractions_from l (8Z + 3Z * i) (number_at l 7Z - i))) && 5Z * i + 1Z <= amount a}) :
    {u : unit | values_say l a i && amount a = 5Z * number_at l 7Z + 1Z} =
  let n = number_at l 7Z - i in let p = 8Z + 3Z * i in let o = 5Z * i + 1Z in let scale = number_at l 3Z in
  let f = fractions_from l p n in let r = store_all half kind scale limit f in
  fractions_fit_def l p n; fractions_from_def l p n; store_all_def half kind scale limit f; stored_out_def kind scale r; values_say_def l a i;
  step a o; step a (o + 1Z); step a (o + 2Z); step a (o + 3Z); step a (o + 4Z); at_end a o;
  if i < number_at l 7Z then begin
    value_is l half kind limit (number_at l p) (number_at l (p + 1Z)) (number_at l (p + 2Z));
    (match f with [] -> () | v :: _ -> let b = read_back kind scale (store half kind scale limit v).number in back_mark_def b; back_number_def b);
    values_are l half kind limit a (i + 1Z) ()
  end else ()
[@@decreases let n = number_at l 7Z in if i < n then n - i else 0Z]
let (stored_told @ total) (l : t list) (half : half) (kind : kind) (scale : t) (limit : limit)
    (f : {f : fraction list | let q = Stored (half, kind, scale, limit, f) in stands l q}) : {u : unit | stored_answer l (0Z :: answer (Stored (half, kind, scale, limit, f)))} =
  let q = Stored (half, kind, scale, limit, f) in let r = answer q in let a = 0Z :: r in
  stands_def l q; answer_def q; stored_answer_def l a; is_store_def l half kind limit; start a; step a 0Z; amount_def a; amount_up r; values_are l half kind limit a 0Z ()

(* {1 What is read back}  The code for missing is missing. Any other stored number is that number over [scale], and when it was kept it is at most
   1 / (2 scale) from the value p / q: |2 k q - 2 p scale| <= q. *)
let (back_near @ total) (half : half) (kind : kind) (scale : {s : t | 0Z < s}) (limit : limit) (p : t) (q : {q : t | 0Z < q}) :
    {u : unit | let s = store half kind scale limit (Over (p, q)) in read_back kind scale s.number === Over (s.number, scale)
      && (match s.word with Kept -> let d = 2Z * (s.number * q) - 2Z * (p * scale) in 0Z - q <= d && d <= q | _ -> true)} =
  let s = store half kind scale limit (Over (p, q)) in
  store_def half kind scale limit (Over (p, q)); read_back_def kind scale s.number; code_of_def kind; lowest_of_def kind; highest_of_def kind; whole_def half (p * scale) q;
  let w = ghost_ ((2Z * (p * scale) + q) / (2Z * q)) in
  let _ : {u : unit | w * (2Z * q) <= 2Z * (p * scale) + q && 2Z * (p * scale) + q < w * (2Z * q) + 2Z * q && w * (2Z * q) = 2Z * (w * q) && (w - 1Z) * q = w * q - q} = () in
  let _ : {u : unit | ((2Z * (p * scale) + q) mod (2Z * q) = 0Z) === (2Z * (p * scale) + q = 2Z * (w * q))} = () in ()
let (back_missing @ total) (half : half) (kind : kind) (scale : t) (limit : limit) : {u : unit | let s = store half kind scale limit No_number in read_back kind scale s.number === No_number && not s.moved} =
  let s = store half kind scale limit No_number in store_def half kind scale limit No_number; read_back_def kind scale s.number
