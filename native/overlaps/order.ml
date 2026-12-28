(* The largest, the ties and the list (section 6), said on the keys that are met and on the lines given out. *)
open Bigint
open Area_spec
open Figures_spec
open Laws

(* {1 In other words} *)

(* Key [k] with area [a] comes before key [j] with area [b]. *)
let[@def] beats (a : fraction) (k : t) (b : fraction) (j : t) : bool = b.n * a.d < a.n * b.d || (b.n * a.d = a.n * b.d && k < j)
let[@def] equal_area (a : fraction) (b : fraction) : bool = a.n * b.d = b.n * a.d

(* The area of a key in a list, and 0 / 1 without it. *)
let[@def] rec find (k : t) (l : met list) : fraction = match l with [] -> { n = 0Z; d = 1Z } | m :: later -> if m.of_key = k then m.amount else find k later
let[@def] rec has (k : t) (a : fraction) (l : met list) : bool =
  match l with [] -> false | m :: later -> (m.of_key = k && m.amount.n = a.n && m.amount.d = a.d) || has k a later

(* All others come after key [k] with area [a]. *)
let[@def] rec best (k : t) (a : fraction) (l : met list) : bool = match l with [] -> true | m :: later -> (m.of_key = k || beats a k m.amount m.of_key) && best k a later
(* Another key has the same area. *)
let[@def] rec another (k : t) (a : fraction) (l : met list) : bool = match l with [] -> false | m :: later -> (m.of_key <> k && equal_area m.amount a) || another k a later

(* The share of [a] in [w] is at least [limit]. *)
let[@def] at_least (limit : fraction) (a : fraction) (w : fraction) : bool = limit.n * (a.d * w.n) <= a.n * w.d * limit.d

let[@def] line_is (s : surface) (w : fraction) (k : t) (a : fraction) (x : line) : bool =
  x.key_is = k && is_area s x.area_is a && is_share x.share_is a w && 0Z <= x.share_is && x.share_is <= 1_000_000Z

let[@def] top_says (l : met list) (k : t) (a : fraction) (tie : bool) : bool = has k a l && best k a l && (if tie then another k a l else not (another k a l))

(* {1 Order} *)


type sized = {m : met | 0Z < m.amount.n && 0Z < m.amount.d}

let[@def] rec sized (l : met list) : bool = match l with [] -> true | m :: later -> 0Z < m.amount.n && 0Z < m.amount.d && sized later
let[@def] rec lacks (k : t) (l : met list) : bool = match l with [] -> true | m :: later -> m.of_key <> k && lacks k later
let[@def] rec differ (l : met list) : bool = match l with [] -> true | m :: later -> lacks m.of_key later && differ later
let[@def] leads (m : met) (l : met list) : bool = match l with [] -> true | x :: _ -> beats m.amount m.of_key x.amount x.of_key
let[@def] rec falling (l : met list) : bool = match l with [] -> true | m :: later -> leads m later && falling later

let (ahead_is @ total) (a : met) (b : met) : {u : unit | (if (ahead a b) then (beats a.amount a.of_key b.amount b.of_key) else not (beats a.amount a.of_key b.amount b.of_key))} =
  ahead_def a b; same_def a.amount b.amount; beats_def a.amount a.of_key b.amount b.of_key

let (other_way @ total) (a : met) (b : {b : met | a.of_key <> b.of_key && not (ahead a b)}) : {u : unit | beats b.amount b.of_key a.amount a.of_key} =
  ahead_is a b; beats_def a.amount a.of_key b.amount b.of_key; beats_def b.amount b.of_key a.amount a.of_key

let (less @ total) (a : area) (b : {b : area | a.n * b.d < b.n * a.d}) (c : {c : area | b.n * c.d <= c.n * b.d}) : {u : unit | a.n * c.d < c.n * a.d} =
  through a b c;
  if a.n * c.d = c.n * a.d then begin
    let _ : {u : unit | a.n * b.d + 1Z <= b.n * a.d} = () in
    grow (a.n * b.d + 1Z) (b.n * a.d) c.d; grow (b.n * c.d) (c.n * b.d) a.d;
    let _ : {u : unit | a.n * b.d * c.d = a.n * c.d * b.d && c.n * b.d * a.d = c.n * a.d * b.d && b.n * a.d * c.d = b.n * c.d * a.d} = () in ()
  end else ()

let (beats_through @ total) (a : sized) (b : {b : sized | beats a.amount a.of_key b.amount b.of_key}) (c : {c : sized | beats b.amount b.of_key c.amount c.of_key}) :
    {u : unit | beats a.amount a.of_key c.amount c.of_key} =
  beats_def a.amount a.of_key b.amount b.of_key; beats_def b.amount b.of_key c.amount c.of_key; beats_def a.amount a.of_key c.amount c.of_key;
  if b.amount.n * a.amount.d < a.amount.n * b.amount.d then begin
    let _ : {u : unit | c.amount.n * b.amount.d <= b.amount.n * c.amount.d} = () in
    through c.amount b.amount a.amount;
    if c.amount.n * a.amount.d = a.amount.n * c.amount.d then begin
      through a.amount c.amount b.amount
    end else ()
  end else if c.amount.n * b.amount.d < b.amount.n * c.amount.d then less c.amount b.amount a.amount
  else begin through c.amount b.amount a.amount; through a.amount b.amount c.amount end

let rec (put_keeps @ total) (m : sized) (l : {l : met list | sized l && lacks m.of_key l && differ l && falling l}) (k : t) (a : fraction) :
    {u : unit | sized (put m l) && (if (lacks k (put m l)) then (m.of_key <> k && lacks k l) else not (m.of_key <> k && lacks k l)) && differ (put m l) && falling (put m l)
      && (if (has k a (put m l)) then ((m.of_key = k && m.amount.n = a.n && m.amount.d = a.d) || has k a l) else not ((m.of_key = k && m.amount.n = a.n && m.amount.d = a.d) || has k a l))} =
  let r = put m l in
  put_def m l; sized_def l; lacks_def m.of_key l; lacks_def k l; differ_def l; falling_def l; has_def k a l;
  sized_def r; lacks_def k r; differ_def r; falling_def r; has_def k a r; leads_def m l;
  match l with
  | [] -> ()
  | x :: later ->
    ahead_is m x;
    if ahead m x then () else begin
      put_keeps m later k a; put_keeps m later x.of_key a; other_way m x; put_def m later; leads_def x later; leads_def x (put m later);
      match later with [] -> () | y :: _ -> ()
    end

let rec (ranked_keeps @ total) (l : {l : met list | sized l && differ l}) (k : t) (a : fraction) :
    {u : unit | sized (ranked l) && differ (ranked l) && falling (ranked l) && (if (lacks k (ranked l)) then (lacks k l) else not (lacks k l)) && (if (has k a (ranked l)) then (has k a l) else not (has k a l))} =
  ranked_def l; sized_def l; differ_def l; lacks_def k l; has_def k a l; falling_def [];
  match l with
  | [] -> ()
  | m :: later -> ranked_keeps later k a; ranked_keeps later m.of_key a; put_keeps m (ranked later) k a

let rec (sound_keys @ total) (cover : fraction) (last : t) (l : {l : met list | each_sound cover last l}) (k : {k : t | k <= last}) : {u : unit | sized l && lacks k l && differ l} =
  each_sound_def cover last l; sized_def l; lacks_def k l; differ_def l;
  match l with [] -> () | m :: later -> sound_keys cover m.of_key later k; sound_keys cover m.of_key later m.of_key

(* {1 The largest} *)

let rec (best_through @ total) (m : sized) (x : {x : sized | beats m.amount m.of_key x.amount x.of_key}) (l : {l : met list | sized l && falling l && leads x l}) :
    {u : unit | best m.of_key m.amount l} =
  sized_def l; falling_def l; leads_def x l; best_def m.of_key m.amount l;
  match l with [] -> () | y :: later -> beats_through m x y; best_through m y later

let (best_first @ total) (m : sized) (l : {l : met list | sized l && falling l && leads m l}) : {u : unit | best m.of_key m.amount l} =
  sized_def l; falling_def l; leads_def m l; best_def m.of_key m.amount l;
  match l with [] -> () | y :: later -> best_through m y later

let rec (best_in @ total) (k : t) (a : fraction) (l : {l : met list | best k a l}) (m : {m : met | has m.of_key m.amount l && m.of_key <> k}) :
    {u : unit | beats a k m.amount m.of_key} =
  best_def k a l; has_def m.of_key m.amount l;
  match l with
  | [] -> ()
  | x :: later ->
    if x.of_key = m.of_key && x.amount.n = m.amount.n && x.amount.d = m.amount.d then begin beats_def a k m.amount m.of_key; beats_def a k x.amount x.of_key end
    else best_in k a later m

(* All of [l] is in [all]. *)
let[@def] rec inside_of (l : met list) (all : met list) : bool = match l with [] -> true | m :: later -> has m.of_key m.amount all && inside_of later all
let rec (inside_more @ total) (l : met list) (m : met) (all : {all : met list | inside_of l all}) : {u : unit | inside_of l (m :: all)} =
  inside_of_def l all; inside_of_def l (m :: all);
  match l with [] -> () | x :: later -> has_def x.of_key x.amount (m :: all); inside_more later m all
let rec (inside_self @ total) (l : met list) : {u : unit | inside_of l l} =
  inside_of_def l l; match l with [] -> () | m :: later -> has_def m.of_key m.amount l; inside_self later; inside_more later m later

let rec (best_all @ total) (k : t) (a : fraction) (l : {l : met list | sized l && differ l && best k a (ranked l)}) (part : {p : met list | inside_of p l}) :
    {u : unit | best k a part} =
  best_def k a part; inside_of_def part l;
  match part with
  | [] -> ()
  | m :: later -> ranked_keeps l m.of_key m.amount; if m.of_key = k then () else best_in k a (ranked l) m; best_all k a l later

let rec (another_in @ total) (k : t) (a : fraction) (l : met list) (m : {m : met | has m.of_key m.amount l && m.of_key <> k && equal_area m.amount a}) : {u : unit | another k a l} =
  another_def k a l; has_def m.of_key m.amount l; equal_area_def m.amount a;
  match l with
  | [] -> ()
  | x :: later -> equal_area_def x.amount a; if x.of_key = m.of_key && x.amount.n = m.amount.n && x.amount.d = m.amount.d then () else another_in k a later m

(* All others are smaller than [a]. *)
let[@def] rec smaller (k : t) (a : fraction) (l : met list) : bool =
  match l with [] -> true | m :: later -> (m.of_key = k || m.amount.n * a.d < a.n * m.amount.d) && smaller k a later

(* When [x] is smaller, all that follow it are. *)
let rec (smaller_down @ total) (top : sized) (x : {x : sized | x.amount.n * top.amount.d < top.amount.n * x.amount.d}) (l : {l : met list | sized l && falling l && leads x l}) :
    {u : unit | smaller top.of_key top.amount l} =
  smaller_def top.of_key top.amount l; sized_def l; falling_def l; leads_def x l;
  match l with
  | [] -> ()
  | y :: later ->
    beats_def x.amount x.of_key y.amount y.of_key;
    if y.amount.n * x.amount.d < x.amount.n * y.amount.d then less y.amount x.amount top.amount
    else begin
      through y.amount x.amount top.amount;
      if y.amount.n * top.amount.d = top.amount.n * y.amount.d then through top.amount y.amount x.amount else ()
    end;
    smaller_down top y later

let rec (smaller_in @ total) (k : t) (a : fraction) (l : {l : met list | smaller k a l}) (m : {m : met | has m.of_key m.amount l && m.of_key <> k}) :
    {u : unit | m.amount.n * a.d < a.n * m.amount.d} =
  smaller_def k a l; has_def m.of_key m.amount l;
  match l with
  | [] -> ()
  | x :: later -> if x.of_key = m.of_key && x.amount.n = m.amount.n && x.amount.d = m.amount.d then () else smaller_in k a later m

let rec (none_equal @ total) (k : t) (a : fraction) (l : {l : met list | sized l && differ l && smaller k a (ranked l)}) (part : {p : met list | inside_of p l}) :
    {u : unit | not (another k a part)} =
  another_def k a part; inside_of_def part l;
  match part with
  | [] -> ()
  | m :: later -> ranked_keeps l m.of_key m.amount; equal_area_def m.amount a; if m.of_key = k then () else smaller_in k a (ranked l) m; none_equal k a l later

let (first_says @ total) (l : {l : met list | sized l && differ l}) :
    {u : unit | match first l with None -> (match l with [] -> true | _ -> false) | Some f -> top_says l f.it.of_key f.it.amount f.tie && 0Z < f.it.amount.n && 0Z < f.it.amount.d} =
  first_def l; ranked_def l; let r = ranked l in
  ranked_keeps l 0Z { n = 0Z; d = 1Z }; inside_self l;
  match r with
  | [] -> (match l with [] -> () | m :: _ -> ranked_keeps l m.of_key m.amount; has_def m.of_key m.amount l; has_def m.of_key m.amount r)
  | top :: later ->
    let k = top.of_key in let a = top.amount in
    top_says_def l k a (match later with [] -> false | x :: _ -> same x.amount top.amount);
    sized_def r; falling_def r; differ_def r; has_def k a r; ranked_keeps l k a; best_def k a r; smaller_def k a r; smaller_def k a later; leads_def top later;
    best_first top later;
    best_all k a l l;
    match later with
    | [] -> none_equal k a l l
    | x :: after ->
      same_def x.amount a; sized_def later; lacks_def k later; falling_def later; has_def x.of_key x.amount r; has_def x.of_key x.amount later; ranked_keeps l x.of_key x.amount;
      equal_area_def x.amount a; beats_def a k x.amount x.of_key;
      if same x.amount a then another_in k a l x
      else begin smaller_down top x after; none_equal k a l l end

(* {1 The list} *)

type part_of_one = {f : fraction | 0Z <= f.n && 0Z < f.d && f.n <= f.d}

(* Every line has a key that is met, with its own area and share, and the share is at least [least]. *)
let[@def] rec lines_reach (s : surface) (least : fraction) (w : fraction) (all : met list) (lines : line list) : bool =
  match lines with
  | [] -> true
  | x :: later ->
    let a = find x.key_is all in
    0Z < a.n && line_is s w x.key_is a x && at_least least a w && lines_reach s least w all later
(* Each line comes before the next. *)
let[@def] leads_line (all : met list) (x : line) (lines : line list) : bool =
  match lines with [] -> true | y :: _ -> beats (find x.key_is all) x.key_is (find y.key_is all) y.key_is
let[@def] rec lines_fall (all : met list) (lines : line list) : bool = match lines with [] -> true | x :: later -> leads_line all x later && lines_fall all later
let[@def] rec among (k : t) (lines : line list) : bool = match lines with [] -> false | x :: later -> x.key_is = k || among k later
(* Every key with a share of at least [least] has a line. *)
let[@def] rec none_left_out (least : fraction) (w : fraction) (l : met list) (lines : line list) : bool =
  match l with [] -> true | m :: later -> (not (at_least least m.amount w) || among m.of_key lines) && none_left_out least w later lines
let[@def] list_says (s : surface) (least : fraction) (w : fraction) (l : met list) (lines : line list) : bool =
  lines_reach s least w l lines && lines_fall l lines && none_left_out least w l lines

let (reach_is @ total) (limit : fraction) (a : fraction) (w : fraction) : {u : unit | if reaches limit a w then at_least limit a w else not (at_least limit a w)} =
  reaches_def limit a w; ratio_def 1Z a w; at_most_def limit (ratio 1Z a w); at_least_def limit a w

let rec (lacks_has @ total) (k : t) (a : fraction) (l : {l : met list | lacks k l}) : {u : unit | not (has k a l)} =
  lacks_def k l; has_def k a l; match l with [] -> () | _ :: later -> lacks_has k a later
let rec (find_has @ total) (k : t) (a : fraction) (l : {l : met list | differ l && has k a l}) : {u : unit | (find k l).n = a.n && (find k l).d = a.d} =
  differ_def l; has_def k a l; find_def k l;
  match l with [] -> () | m :: later -> if m.of_key = k then begin if has k a later then lacks_has k a later else () end else find_has k a later

let rec (inside_within @ total) (w : fraction) (all : {l : met list | all_within w l}) (m : {m : met | has m.of_key m.amount all}) :
    {u : unit | 0Z < m.amount.n && 0Z < m.amount.d && m.amount.n * w.d <= w.n * m.amount.d} =
  all_within_def w all; has_def m.of_key m.amount all;
  match all with [] -> () | x :: later -> if x.of_key = m.of_key && x.amount.n = m.amount.n && x.amount.d = m.amount.d then () else inside_within w later m

(* A smaller area with enough share: the larger one has it too. *)
let (reach_up @ total) (limit : part_of_one) (w : whole) (m : {m : sized | at_least limit m.amount w}) (x : {x : sized | m.amount.n * x.amount.d <= x.amount.n * m.amount.d}) :
    {u : unit | at_least limit x.amount w} =
  at_least_def limit m.amount w; at_least_def limit x.amount w; sign limit.n w.n; above_0 limit.d w.d;
  let l = { n = limit.n * w.n; d = limit.d * w.d } in
  let _ : {u : unit | l.n * m.amount.d <= m.amount.n * l.d} = () in
  through l m.amount x.amount

let[@def] lines_down (s : surface) (least : fraction) (w : fraction) (r : met list) : line list = lines_of s w (down_to least w r)

(* What the keys [r] give, which are some of [all]. *)
let rec (part_reach @ total) (s : surface) (least : part_of_one) (w : whole) (all : {l : met list | all_within w l && differ l}) (r : {r : met list | inside_of r all && falling r}) :
    {u : unit | lines_reach s least w all (lines_down s least w r) && lines_fall all (lines_down s least w r)} =
  inside_of_def r all; falling_def r; let out = lines_down s least w r in
  lines_down_def s least w r; down_to_def least w r; lines_of_def s w (down_to least w r); lines_reach_def s least w all out; lines_fall_def all out;
  match r with
  | [] -> ()
  | m :: later ->
    if reaches least m.amount w then begin
      reach_is least m.amount w; inside_within w all m; find_has m.of_key m.amount all;
      let x = line_of s w m in
      line_says s w m; line_is_def s w m.of_key (find m.of_key all) x;
      at_least_def least m.amount w; at_least_def least (find m.of_key all) w;
      is_share_def x.share_is m.amount w; is_share_def x.share_is (find m.of_key all) w;
      is_area_def s x.area_is m.amount; is_area_def s x.area_is (find m.of_key all);
      part_reach s least w all later; lines_down_def s least w later;
      leads_line_def all x (lines_down s least w later); leads_def m later; down_to_def least w later; lines_of_def s w (down_to least w later);
      match later with
      | [] -> ()
      | y :: _ ->
        inside_of_def later all; find_has y.of_key y.amount all; line_of_def s w y;
        beats_def m.amount m.of_key y.amount y.of_key; beats_def (find m.of_key all) m.of_key (find y.of_key all) y.of_key
    end else ()

let rec (stays_in @ total) (s : surface) (least : part_of_one) (w : whole) (r : {r : met list | sized r && falling r && differ r})
    (m : {m : sized | has m.of_key m.amount r && at_least least m.amount w}) : {u : unit | among m.of_key (lines_down s least w r)} =
  sized_def r; falling_def r; differ_def r; has_def m.of_key m.amount r; lines_down_def s least w r; down_to_def least w r; lines_of_def s w (down_to least w r);
  among_def m.of_key (lines_down s least w r);
  match r with
  | [] -> ()
  | x :: later ->
    reach_is least x.amount w; line_of_def s w x; lines_down_def s least w later;
    if x.of_key = m.of_key && x.amount.n = m.amount.n && x.amount.d = m.amount.d then begin at_least_def least x.amount w; at_least_def least m.amount w end
    else begin
      stays_in s least w later m;
      if m.of_key = x.of_key then lacks_has m.of_key m.amount later
      else begin best_first x later; best_in x.of_key x.amount later m; beats_def x.amount x.of_key m.amount m.of_key; reach_up least w m x end
    end

let rec (all_stay @ total) (s : surface) (least : part_of_one) (w : whole) (l : {l : met list | sized l && differ l}) (part : {p : met list | inside_of p l && sized p}) :
    {u : unit | none_left_out least w part (lines_down s least w (ranked l))} =
  inside_of_def part l; sized_def part; none_left_out_def least w part (lines_down s least w (ranked l));
  match part with
  | [] -> ()
  | m :: later -> ranked_keeps l m.of_key m.amount; (if at_least least m.amount w then stays_in s least w (ranked l) m else ()); all_stay s least w l later

(* The ranked keys are all from [l]. *)
let rec (from_ranked @ total) (l : {l : met list | sized l && differ l}) (part : {p : met list | inside_of p (ranked l)}) : {u : unit | inside_of part l} =
  inside_of_def part (ranked l); inside_of_def part l;
  match part with [] -> () | m :: later -> ranked_keeps l m.of_key m.amount; from_ranked l later

let (list_right @ total) (s : surface) (least : part_of_one) (w : whole) (l : {l : met list | all_within w l && sized l && differ l}) :
    {u : unit | list_says s least w l (lines_of s w (down_to least w (ranked l)))} =
  let out = lines_down s least w (ranked l) in
  lines_down_def s least w (ranked l); list_says_def s least w l out; ranked_keeps l 0Z { n = 0Z; d = 1Z };
  inside_self (ranked l); from_ranked l (ranked l); part_reach s least w l (ranked l); inside_self l; all_stay s least w l l
