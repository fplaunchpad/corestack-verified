(* Section 3: the figures over the villages of a watershed are those of plain.ml, which counts places of the line and makes no list of different villages. *)
open Bigint
open Cell_spec
open Rule_spec
open Question_spec
open Plain
open Place_laws
open Cell_laws
open Row_laws

let (length_up @ total) (l : t list) : {u : unit | 0Z <= length l} = Refusal_laws.length_up l

(* {1 One village} *)

let[@def transparent] fields_of (what : t) : t = if what = 1Z || what = 2Z then 4Z else if what = 3Z then 2Z else 1Z
let[@def transparent] is_what (what : t) : bool = 1Z <= what && what <= 4Z
let (village_told @ total) (what : {w : t | is_what w}) (of_ : t) (y : {y : view | y.f = fields_of what}) (layer : {x : layer | layer_stands y.l y.p y.f x}) :
    {u : unit | let f = of_village what of_ layer y.key in f.reason = village_why what y && f.v = (if f.reason = 0Z then village_value what (of_ = 1Z) y else gone ())} =
  of_village_def what of_ layer y.key; village_why_def what y; village_value_def what (of_ = 1Z) y;
  let at (j : {j : t | 0Z <= j && j < y.f}) : {u : unit | let c = cell layer y.key j in c.why = why y j && (c.why <> 0Z || num c = seen y j)} = cell_told y layer j; number_is y j (cell layer y.key j) in
  let a = cell layer y.key 0Z in at 0Z; first_missing_def [];
  if what = 1Z then begin
    let b = cell layer y.key 1Z in let c = cell layer y.key 2Z in at 1Z; at 2Z; first_missing_def [ a; b; c ]; first_missing_def [ b; c ]; first_missing_def [ c ];
    let p = num a in let q = num b in let r = num c in
    let v = if of_ = 1Z then smaller (smaller p q) r else larger (larger p q) r in
    smaller_def p q; smaller_def (smaller p q) r; larger_def p q; larger_def (larger p q) r; figure_def [ a; b; c ] v; unless_is (first_missing [ a; b; c ]) v end
  else if what = 2Z then begin let o = cell layer y.key 3Z in at 3Z; alone_is o (num o) end
  else if what = 3Z then begin
    let s = cell layer y.key 1Z in at 1Z; first_missing_def [ a; s ]; first_missing_def [ s ]; let v = 3Z * num a + num s in figure_def [ a; s ] v; unless_is (first_missing [ a; s ]) v end
  else alone_is a (num a)

(* {1 Each village once} *)

let[@def] rec once (l : t list) : bool = match l with [] -> true | v :: rest -> not (is_in v rest) && once rest
let rec (without_told @ total) (v : t) (l : t list) (w : t) : {u : unit | is_in w (without v l) === (w <> v && is_in w l)} =
  without_def v l; is_in_def w l; is_in_def w (without v l); match l with [] -> () | x :: rest -> without_told v rest w; is_in_def w (x :: without v rest)
let rec (without_once @ total) (v : t) (l : {l : t list | once l}) : {u : unit | once (without v l) && length (without v l) = length l - (if is_in v l then 1Z else 0Z)} =
  without_def v l; once_def l; length_def l; is_in_def v l; once_def (without v l); length_def (without v l);
  match l with [] -> () | x :: rest -> without_once v rest; without_told v rest x; once_def (x :: without v rest); length_def (x :: without v rest)
let rec (villages_told @ total) (e : t list) (w : t) : {u : unit | once (villages e) && is_in w (villages e) === (1Z <= w && is_in w e)} =
  villages_def e; is_in_def w e; is_in_def w (villages e); once_def (villages e);
  match e with [] -> () | v :: rest -> villages_told rest w; if v < 1Z then () else begin without_once v (villages rest); without_told v (villages rest) w; without_told v (villages rest) v end

let rec (again_is @ total) (l : word list) (y : t) (i : t) (e : {e : t list | nums l i e}) : {u : unit | comes_again l y i (i + length e) === is_in y e} =
  nums_def l i e; length_def e; length_up e; comes_again_def l y i (i + length e); is_in_def y e; match e with [] -> () | _ :: r -> length_up r; again_is l y (i + 1Z) r
let rec (count_told @ total) (l : word list) (i : t) (e : {e : t list | nums l i e}) : {u : unit | count_all l i (i + length e) = length (villages e)} =
  nums_def l i e; length_def e; length_up e; count_all_def l i (i + length e); villages_def e; length_def (villages e);
  match e with [] -> () | v :: r -> length_up r; count_told l (i + 1Z) r; again_is l v (i + 1Z) r; villages_told r v; without_once v (villages r)
let rec (first_told @ total) (l : word list) (i : t) (e : {e : t list | nums l i e}) :
    {u : unit | match villages e with [] -> true | v :: _ -> number_at l (first_village l i (i + length e)) = v} =
  nums_def l i e; length_def e; length_up e; first_village_def l i (i + length e); villages_def e; match e with [] -> () | _ :: r -> length_up r; first_told l (i + 1Z) r

(* {1 The figures of the villages} *)

(* The figure of village [v]. *)
let[@def transparent] of_one (what : t) (of_ : t) (layer : layer) (v : t) : figure = of_village what of_ layer v
let rec (many_told @ total) (what : t) (of_ : t) (layer : layer) (l : t list) : {u : unit | length (reasons (of_villages what of_ layer l)) = length l} =
  of_villages_def what of_ layer l; reasons_def (of_villages what of_ layer l); length_def l; length_def (reasons (of_villages what of_ layer l)); match l with [] -> () | _ :: r -> many_told what of_ layer r
let rec (without_knowns @ total) (what : t) (of_ : t) (layer : layer) (v : t) (l : {l : t list | once l}) :
    {u : unit | knowns (reasons (of_villages what of_ layer (without v l))) = knowns (reasons (of_villages what of_ layer l)) - (if is_in v l && (of_village what of_ layer v).reason = 0Z then 1Z else 0Z)} =
  let k = without v l in without_def v l; once_def l; is_in_def v l; of_villages_def what of_ layer l; of_villages_def what of_ layer k; reasons_def (of_villages what of_ layer l); reasons_def (of_villages what of_ layer k);
  knowns_def (reasons (of_villages what of_ layer l)); knowns_def (reasons (of_villages what of_ layer k)); one_if_def true; one_if_def false; match l with [] -> () | _ :: r -> without_knowns what of_ layer v r
let rec (without_first @ total) (what : t) (of_ : t) (layer : layer) (v : {v : t | (of_village what of_ layer v).reason = 0Z}) (l : t list) :
    {u : unit | first_reason (reasons (of_villages what of_ layer (without v l))) = first_reason (reasons (of_villages what of_ layer l))} =
  let k = without v l in without_def v l; of_villages_def what of_ layer l; of_villages_def what of_ layer k; reasons_def (of_villages what of_ layer l); reasons_def (of_villages what of_ layer k);
  first_reason_def (reasons (of_villages what of_ layer l)); first_reason_def (reasons (of_villages what of_ layer k)); match l with [] -> () | _ :: r -> without_first what of_ layer v r

(* [y] is the layer, seen from no village yet. *)
let (at_place @ total) (what : {w : t | is_what w}) (of_ : t) (y : {y : view | y.f = fields_of what}) (layer : {x : layer | layer_stands y.l y.p y.f x}) (i : t) :
    {u : unit | let f = of_village what of_ layer (number_at y.l i) in let z = village_at y i in f.reason = village_why what z && f.v = (if f.reason = 0Z then village_value what (of_ = 1Z) z else gone ())} =
  let z = village_at y i in village_at_def y i; village_told what of_ z layer
let rec (known_told @ total) (what : {w : t | is_what w}) (of_ : t) (y : {y : view | y.f = fields_of what}) (layer : {x : layer | layer_stands y.l y.p y.f x}) (i : t) (e : {e : t list | nums y.l i e}) :
    {u : unit | let r = reasons (of_villages what of_ layer (villages e)) in count_known what y i (i + length e) = knowns r && first_lost what y i (i + length e) = first_reason r} =
  let stop = i + length e in let f = of_villages what of_ layer (villages e) in
  nums_def y.l i e; length_def e; length_up e; count_known_def what y i stop; first_lost_def what y i stop; villages_def e; of_villages_def what of_ layer (villages e); reasons_def f; knowns_def (reasons f); first_reason_def (reasons f);
  one_if_def true; one_if_def false;
  match e with
  | [] -> ()
  | v :: r ->
    length_up r; known_told what of_ y layer (i + 1Z) r; at_place what of_ y layer i; again_is y.l v (i + 1Z) r; villages_told r v; without_knowns what of_ layer v (villages r);
    if (of_village what of_ layer v).reason = 0Z then without_first what of_ layer v (villages r) else ()

(* {1 The largest} *)

(* The largest known one is that of some village, and no village has a larger one. *)
let[@def] is_most (v : t) (l : figure list) : bool = match largest_known l with Some m -> v = m | None -> false
let rec (most_of @ total) (what : t) (of_ : t) (layer : layer) (l : t list) (m : {m : t | is_most m (of_villages what of_ layer l)}) : {v : t | let f = of_village what of_ layer v in is_in v l && f.reason = 0Z && f.v = m} =
  ghost_ (is_most_def m (of_villages what of_ layer l); of_villages_def what of_ layer l; largest_known_def (of_villages what of_ layer l));
  match l with
  | [] -> 0Z
  | v :: r ->
    ghost_ (is_in_def v l; is_most_def m (of_villages what of_ layer r)); let f = of_village what of_ layer v in
    (match largest_known (of_villages what of_ layer r) with
     | Some k when not (f.reason = 0Z && f.v = m) -> ghost_ (larger_def f.v k); let w = most_of what of_ layer r m in ghost_ (is_in_def w l); w
     | _ -> v)
let rec (no_most @ total) (what : t) (of_ : t) (layer : layer) (l : {l : t list | largest_known (of_villages what of_ layer l) === None}) (v : {v : t | is_in v l && (of_village what of_ layer v).reason = 0Z}) : {u : unit | false} =
  of_villages_def what of_ layer l; largest_known_def (of_villages what of_ layer l); is_in_def v l; match l with [] -> () | w :: r -> if v = w then () else no_most what of_ layer r v
let rec (none_over @ total) (what : t) (of_ : t) (layer : layer) (l : t list) (m : {m : t | is_most m (of_villages what of_ layer l)}) (v : {v : t | is_in v l && (of_village what of_ layer v).reason = 0Z}) :
    {u : unit | (of_village what of_ layer v).v <= m} =
  is_most_def m (of_villages what of_ layer l); of_villages_def what of_ layer l; largest_known_def (of_villages what of_ layer l); is_in_def v l;
  match l with
  | [] -> ()
  | w :: r ->
    let later = of_villages what of_ layer r in largest_known_def later;
    (match largest_known later with Some k -> is_most_def k later; larger_def (of_village what of_ layer w).v k; (if is_in v r then none_over what of_ layer r k v else ()) | None -> if is_in v r then no_most what of_ layer r v else ())
let rec (has_told @ total) (what : {w : t | is_what w}) (of_ : t) (y : {y : view | y.f = fields_of what}) (layer : {x : layer | layer_stands y.l y.p y.f x}) (i : t) (e : {e : t list | nums y.l i e})
    (v : {v : t | is_in v e && 1Z <= v && (of_village what of_ layer v).reason = 0Z}) : {u : unit | some_has what (of_ = 1Z) y (of_village what of_ layer v).v i (i + length e)} =
  nums_def y.l i e; length_def e; length_up e; is_in_def v e; some_has_def what (of_ = 1Z) y (of_village what of_ layer v).v i (i + length e);
  match e with [] -> () | w :: r -> length_up r; at_place what of_ y layer i; if v = w then () else has_told what of_ y layer (i + 1Z) r v
let rec (above_told @ total) (what : {w : t | is_what w}) (of_ : t) (y : {y : view | y.f = fields_of what}) (layer : {x : layer | layer_stands y.l y.p y.f x}) (i : t) (e : {e : t list | nums y.l i e}) (m : t)
    (under : (v : {v : t | is_in v e && 1Z <= v && (of_village what of_ layer v).reason = 0Z}) -> {u : unit | (of_village what of_ layer v).v <= m}) : {u : unit | not (some_above what (of_ = 1Z) y m i (i + length e))} =
  nums_def y.l i e; length_def e; length_up e; some_above_def what (of_ = 1Z) y m i (i + length e);
  match e with
  | [] -> ()
  | w :: r ->
    length_up r; at_place what of_ y layer i; is_in_def w e; (if 1Z <= w && (of_village what of_ layer w).reason = 0Z then under w else ());
    above_told what of_ y layer (i + 1Z) r m (fun v -> is_in_def v e; under v)
let rec (none_known @ total) (l : figure list) : {u : unit | (largest_known l === None) === (knowns (reasons l) = 0Z) && 0Z <= knowns (reasons l)} =
  largest_known_def l; reasons_def l; knowns_def (reasons l); one_if_def true; one_if_def false; match l with [] -> () | f :: r -> none_known r; one_if_def (f.reason = 0Z)
let rec (some_lost @ total) (l : t list) : {u : unit | knowns l <= length l && (first_reason l <> 0Z || knowns l = length l)} = knowns_def l; length_def l; first_reason_def l; one_if_def true; one_if_def false; match l with [] -> () | _ :: r -> some_lost r

(* {1 One of the four figures} *)

let (figure_told @ total) (what : {w : t | is_what w}) (x : {x : view | x.f = -1Z && (number_at x.l 2Z = 0Z || number_at x.l 2Z = 1Z)}) (y : {y : view | y.l === x.l && y.f = fields_of what}) (layer : {z : layer | layer_stands y.l y.p y.f z})
    (c : {c : cell | is_cell x 0Z c}) (rest : t list) (a : t list)
    (o : {o : t | outs a o (over_villages (number_at x.l 2Z) (number_at x.l 3Z) c (of_villages what (number_at x.l 1Z) layer (villages (entries c))) rest)}) : {u : unit | figure_says what x y a o && outs a (o + 4Z) rest} =
  let l = x.l in let of_ = number_at l 1Z in let over = number_at l 2Z in let gaps = number_at l 3Z in let is_any = of_ = 1Z in
  let e = entries c in let vs = villages e in let fs = of_villages what of_ layer vs in let r = reasons fs in
  let i = home x + 2Z in let stop = home x + 2Z + seen x 0Z in
  figure_says_def what x y a o; over_villages_def over gaps c fs rest; list_is x c; none_def c.why; none_def 5Z;
  if c.why <> 0Z then counted_told a o (none c.why) 0Z 0Z rest
  else begin
    count_told l i e; known_told what of_ y layer i e; many_told what of_ layer vs; length_def r; length_def vs; of_villages_def what of_ layer vs; reasons_def fs; first_told l i e; none_known fs; some_lost r;
    if over = 1Z then begin
      let why = gap_reason gaps r in let m = (match largest_known fs with Some v -> v | None -> 0Z) in
      gap_reason_def gaps r; unless_is why m; counted_told a o (unless why m) (knowns r) (length r) rest; length_up r; knowns_def r;
      if why = 0Z then begin
        is_most_def m fs; let v = most_of what of_ layer vs m in villages_told e v; has_told what of_ y layer i e v;
        above_told what of_ y layer i e m (fun v -> villages_told e v; none_over what of_ layer vs m v) end else () end
    else
      match fs with
      | [] -> counted_told a o (none 5Z) 0Z 0Z rest
      | f :: _ ->
        length_up r; (match r with [] -> () | _ :: more -> length_up more);
        one_if_def (f.reason = 0Z); counted_told a o f (one_if (f.reason = 0Z)) (length r) rest; let p = first_village l i stop in at_place what of_ y layer p;
        let z = village_at y p in is_figure_def a o (village_why what z) (village_value what is_any z)
  end

(* {1 A watershed, and all} *)

let (watershed_told @ total) (l : word list) (s : {s : section_3 | stands l (Villages s) && refusal (Villages s) = 0Z}) (w : t) (rest : t list) (a : t list)
    (o : {o : t | outs a o (watershed s.of_ s.over s.gaps (cell s.lists w 0Z) s.distances s.animals s.people rest)}) : {u : unit | watershed_says l w a o && outs a (o + 16Z) rest} =
  let c = cell s.lists w 0Z in let vs = villages (entries c) in
  stands_def l (Villages s); refusal_def (Villages s); zero_or_one_def s.over; watershed_says_def l w a o; watershed_def s.of_ s.over s.gaps c s.distances s.animals s.people rest;
  let x = { l; p = lists_from l; f = -1Z; key = w } in
  let d = { l; p = distances_from l; f = 4Z; key = 0Z } in let b = { l; p = animals_from l; f = 2Z; key = 0Z } in let g = { l; p = people_from l; f = 1Z; key = 0Z } in
  cell_told x s.lists 0Z;
  let part (what : t) (layer : layer) (more : t list) : {r : t list | r === over_villages s.over s.gaps c (of_villages what s.of_ layer vs) more} = over_villages s.over s.gaps c (of_villages what s.of_ layer vs) more in
  let r4 = part 4Z s.people rest in let r3 = part 3Z s.animals r4 in let r2 = part 2Z s.distances r3 in
  figure_told 1Z x d s.distances c r2 a o; figure_told 2Z x d s.distances c r3 a (o + 4Z); figure_told 3Z x b s.animals c r4 a (o + 8Z); figure_told 4Z x g s.people c rest a (o + 12Z)

let (part_size @ total) (over : t) (gaps : t) (c : cell) (l : figure list) (rest : t list) : {u : unit | size (over_villages over gaps c l rest) = 4Z + size rest} =
  let f = over_villages over gaps c l rest in over_villages_def over gaps c l rest;
  let four (g : figure) (k : t) (n : t) : {u : unit | size (counted g k n rest) = 4Z + size rest} =
    counted_def g k n rest; size_def (counted g k n rest); size_def (g.reason :: k :: n :: rest); size_def (k :: n :: rest); size_def (n :: rest) in
  let r = reasons l in four (none c.why) 0Z 0Z; four (none 5Z) 0Z 0Z; four (unless (gap_reason gaps r) (match largest_known l with Some v -> v | None -> 0Z)) (knowns r) (length r);
  ignore (f : t list); match l with [] -> () | f :: _ -> four f (one_if (f.reason = 0Z)) (length r)
let (watershed_size @ total) (of_ : t) (over : t) (gaps : t) (c : cell) (d : layer) (b : layer) (g : layer) (rest : t list) : {u : unit | size (watershed of_ over gaps c d b g rest) = 16Z + size rest} =
  let vs = villages (entries c) in watershed_def of_ over gaps c d b g rest;
  let part (what : t) (layer : layer) (more : t list) : {r : t list | r === over_villages over gaps c (of_villages what of_ layer vs) more} = over_villages over gaps c (of_villages what of_ layer vs) more in
  let r4 = part 4Z g rest in let r3 = part 3Z b r4 in let r2 = part 2Z d r3 in
  part_size over gaps c (of_villages 4Z of_ g vs) rest; part_size over gaps c (of_villages 3Z of_ b vs) r4; part_size over gaps c (of_villages 2Z of_ d vs) r3; part_size over gaps c (of_villages 1Z of_ d vs) r2
let rec (watersheds_told @ total) (l : word list) (s : {s : section_3 | stands l (Villages s) && refusal (Villages s) = 0Z}) (i : {i : t | 6Z <= i}) (asked : {r : t list | nums l i r && i + length r = lists_from l}) (a : t list)
    (o : {o : t | outs a o (watersheds s.of_ s.over s.gaps s.lists s.distances s.animals s.people asked) && size a = o + size (watersheds s.of_ s.over s.gaps s.lists s.distances s.animals s.people asked)}) :
    {u : unit | watersheds_say l i a o} =
  nums_def l i asked; length_def asked; length_up asked; let f = watersheds s.of_ s.over s.gaps s.lists s.distances s.animals s.people asked in
  watersheds_def s.of_ s.over s.gaps s.lists s.distances s.animals s.people asked; watersheds_say_def l i a o; size_def f;
  match asked with
  | [] -> ()
  | w :: r ->
    length_up r; let rest = watersheds s.of_ s.over s.gaps s.lists s.distances s.animals s.people r in
    watershed_told l s w rest a o; watershed_size s.of_ s.over s.gaps (cell s.lists w 0Z) s.distances s.animals s.people rest; watersheds_told l s (i + 1Z) r a (o + 16Z)
