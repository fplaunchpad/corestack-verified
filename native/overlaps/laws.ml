(* The figures said a second time, on the areas that lean/Layer.lean speaks of and on the numbers of the input. The
   predicates here use no helper of [figures_spec.ml]. [answers.ml] applies them to what the program returns. *)
open Bigint
open Area_spec
open Figures_spec

(* {1 Products} *)

let (sign @ total) (a : {a : t | 0Z <= a}) (b : {b : t | 0Z <= b}) : {u : unit | 0Z <= a * b} = ()
let (above_0 @ total) (a : {a : t | 0Z < a}) (b : {b : t | 0Z < b}) : {u : unit | 0Z < a * b} = ()
let (grow @ total) (a : t) (b : {b : t | a <= b}) (c : {c : t | 0Z <= c}) : {u : unit | a * c <= b * c} = ()
let (cut @ total) (a : t) (b : t) (c : {c : t | 0Z < c && a * c <= b * c}) : {u : unit | a <= b} = ()
let (parts @ total) (t : t) (m : {m : t | 0Z < m}) : {u : unit | t = t / m * m + t mod m && 0Z <= t mod m && t mod m < m} = ()

(* {1 A rounded number} *)

(* [q] is [above] / [below] to the nearest whole number: it is less than a half too small, and at most a half too large. *)
let[@def] rounds_to (q : t) (above : t) (below : t) : bool = (2Z * q - 1Z) * below <= 2Z * above && 2Z * above < (2Z * q + 1Z) * below

let (nearest_says @ total) (f : {f : fraction | 0Z < f.d}) : {u : unit | rounds_to (nearest f) f.n f.d} =
  nearest_def f; rounds_to_def (nearest f) f.n f.d; parts (2Z * f.n + f.d) (2Z * f.d)

(* A factor above 0 on both sides changes nothing. *)
let (shorter @ total) (q : t) (a : t) (b : t) (c : {c : t | 0Z < c && rounds_to q (a * c) (b * c)}) : {u : unit | rounds_to q a b} =
  rounds_to_def q (a * c) (b * c); rounds_to_def q a b;
  let _ : {u : unit | (2Z * q - 1Z) * b * c <= 2Z * a * c && 2Z * a * c < (2Z * q + 1Z) * b * c} = () in
  cut ((2Z * q - 1Z) * b) (2Z * a) c;
  if (2Z * q + 1Z) * b <= 2Z * a then grow ((2Z * q + 1Z) * b) (2Z * a) c else ()

(* A number between two whole ones is rounded to one between them. *)
let (stays @ total) (q : t) (above : t) (below : {b : t | 0Z < b && rounds_to q above b}) (low : {l : t | l * below <= above}) (high : {h : t | above <= h * below}) :
    {u : unit | low <= q && q <= high} =
  rounds_to_def q above below;
  if q < low then grow (q + 1Z) low below else ();
  if high < q then grow (high + 1Z) q below else ()

(* {1 Shares and areas} *)

(* [q] millionths of the area [w] is the area [a]. *)
let[@def] is_share (q : t) (a : fraction) (w : fraction) : bool = rounds_to q (1000Z * (1000Z * (a.n * w.d))) (w.n * a.d)
let[@def] is_area (s : surface) (v : t option) (a : fraction) : bool =
  match v with None -> (match s with Degrees -> true | Steps -> false) | Some q -> (match s with Steps -> rounds_to q a.n a.d | Degrees -> false)

type area = {f : fraction | 0Z <= f.n && 0Z < f.d}
type whole = {f : fraction | 0Z < f.n && 0Z < f.d}

let (share_says @ total) (a : area) (w : whole) : {u : unit | is_share (share a w) a w} =
  let f = ratio 1_000_000Z a w in
  share_def a w; ratio_def 1_000_000Z a w; above_0 w.n a.d; nearest_says f; is_share_def (share a w) a w;
  let _ : {u : unit | 1000Z * (1000Z * (a.n * w.d)) = f.n && f.d = w.n * a.d} = () in ()

(* No share is above 1. *)
let (share_range @ total) (q : t) (a : area) (w : {w : whole | is_share q a w && a.n * w.d <= w.n * a.d}) : {u : unit | 0Z <= q && q <= 1_000_000Z} =
  is_share_def q a w; above_0 w.n a.d; sign a.n w.d; stays q (1000Z * (1000Z * (a.n * w.d))) (w.n * a.d) 0Z 1_000_000Z

let (area_says @ total) (s : surface) (a : area) : {u : unit | is_area s (given s a) a} =
  given_def s a; is_area_def s (given s a) a; nearest_says a

(* The lines have the keys of the list in its order, each with its own area and share, and none is above 1. *)
let[@def] rec lines_say (s : surface) (w : fraction) (l : met list) (lines : line list) : bool =
  match l, lines with
  | [], [] -> true
  | m :: l_later, x :: later ->
    x.key_is = m.of_key && is_area s x.area_is m.amount && is_share x.share_is m.amount w && 0Z <= x.share_is && x.share_is <= 1_000_000Z && lines_say s w l_later later
  | _ -> false

(* Every area is above 0 and at most [w]. *)
let[@def] rec all_within (w : fraction) (l : met list) : bool =
  match l with [] -> true | m :: later -> 0Z < m.amount.n && 0Z < m.amount.d && m.amount.n * w.d <= w.n * m.amount.d && all_within w later

let (line_says @ total) (s : surface) (w : whole) (m : {m : met | 0Z < m.amount.n && 0Z < m.amount.d && m.amount.n * w.d <= w.n * m.amount.d}) :
    {u : unit | let x = line_of s w m in x.key_is = m.of_key && is_area s x.area_is m.amount && is_share x.share_is m.amount w && 0Z <= x.share_is && x.share_is <= 1_000_000Z} =
  line_of_def s w m; area_says s m.amount; share_says m.amount w; share_range (share m.amount w) m.amount w

let rec (lines_right @ total) (s : surface) (w : whole) (l : {l : met list | all_within w l}) : {u : unit | lines_say s w l (lines_of s w l)} =
  all_within_def w l; lines_of_def s w l; lines_say_def s w l (lines_of s w l);
  match l with [] -> () | m :: later -> line_says s w m; lines_right s w later

(* From [sound]: the areas of the keys are at most that of the shape. *)
let (through @ total) (a : area) (b : {b : area | a.n * b.d <= b.n * a.d}) (c : {c : area | b.n * c.d <= c.n * b.d}) : {u : unit | a.n * c.d <= c.n * a.d} =
  grow (a.n * b.d) (b.n * a.d) c.d; grow (b.n * c.d) (c.n * b.d) a.d;
  let _ : {u : unit | a.n * c.d * b.d <= c.n * a.d * b.d} = () in cut (a.n * c.d) (c.n * a.d) b.d

let rec (keys_within @ total) (w : whole) (cover : {c : area | c.n * w.d <= w.n * c.d}) (last : t) (l : {l : met list | each_sound cover last l}) : {u : unit | all_within w l} =
  each_sound_def cover last l; all_within_def w l;
  match l with [] -> () | m :: later -> at_most_def m.amount cover; through m.amount cover w; keys_within w cover m.of_key later

let (sound_parts @ total) (m : {m : measure | sound m && 0Z < m.whole.n}) :
    {u : unit | 0Z < m.whole.d && 0Z <= m.cover.n && 0Z < m.cover.d && m.cover.n * m.whole.d <= m.whole.n * m.cover.d && all_within m.whole m.each
      && each_sound m.cover 0Z m.each && at_most m.cover (total m.each)} =
  sound_def m; fine_def m.whole; fine_def m.cover; at_most_def m.cover m.whole; keys_within m.whole m.cover 0Z m.each

(* {1 Section 5} *)

(* The sum of the areas, over 1. *)
let rec (total_sign @ total) (w : fraction) (l : {l : met list | all_within w l}) : {u : unit | 0Z <= (total l).n && 0Z < (total l).d && (match l with [] -> true | _ -> 0Z < (total l).n)} =
  all_within_def w l; total_def l; zero_def ();
  match l with
  | [] -> ()
  | m :: later -> total_sign w later; let r = total later in plus_def m.amount r; above_0 m.amount.n r.d; sign r.n m.amount.d; above_0 m.amount.d r.d

(* [q] millionths of [w] is what [a] has more than [b]. *)
let[@def] is_rest (q : t) (a : fraction) (b : fraction) (w : fraction) : bool =
  rounds_to q (1_000_000Z * (w.d * (a.n * b.d - b.n * a.d))) (w.n * (a.d * b.d))
let (rest_says @ total) (a : area) (b : {b : area | b.n * a.d <= a.n * b.d}) (w : whole) : {u : unit | is_rest (share (minus a b) w) a b w && 0Z <= share (minus a b) w} =
  let q = share (minus a b) w in let f = ratio 1_000_000Z (minus a b) w in
  minus_def a b; above_0 a.d b.d; share_def (minus a b) w; ratio_def 1_000_000Z (minus a b) w; above_0 (a.d * b.d) w.n; nearest_says f; is_rest_def q a b w;
  let _ : {u : unit | f.n = 1_000_000Z * (w.d * (a.n * b.d - b.n * a.d)) && f.d = w.n * (a.d * b.d)} = () in
  sign (a.n * b.d - b.n * a.d) w.d; rounds_to_def q f.n f.d;
  if q < 0Z then grow (2Z * q + 1Z) (-1Z) f.d else ()

let[@def] shares_say (s : surface) (m : measure) (f : figures) : bool =
  match f with
  | Shares_are r ->
    is_area s r.area m.whole && lines_say s m.whole m.each r.lines
    && is_rest r.open_is m.whole m.cover m.whole && 0Z <= r.open_is && is_rest r.double_is (total m.each) m.cover m.whole && 0Z <= r.double_is
  | _ -> false
let (shares_right @ total) (s : surface) (m : {m : measure | sound m && 0Z < m.whole.n}) : {u : unit | shares_say s m (shares_of s m)} =
  sound_parts m; shares_of_def s m; shares_say_def s m (shares_of s m); area_says s m.whole; lines_right s m.whole m.each; total_sign m.whole m.each;
  at_most_def m.cover (total m.each); rest_says m.whole m.cover m.whole; rest_says (total m.each) m.cover m.whole
