(* Rocks (section 8), stages (9), villages (13), refusals (14), and what is said of the whole result. *)
open Bigint
open Area_spec
open Figures_spec
open Laws
open Order
open Weigh
open Maps
open Crops

(* {1 The largest} *)

let[@def] largest_says (s : surface) (enough : fraction) (m : measure) (f : figures) : bool =
  match f with
  | Largest_is None -> (match m.each with [] -> true | _ -> false)
  | Largest_is (Some x) ->
    let k = x.most_is.key_is in let a = find k m.each in
    top_says m.each k a x.most_tie && line_is s m.whole k a x.most_is && (if x.is_enough then at_least enough a m.whole else not (at_least enough a m.whole))
  | _ -> false

(* The same numbers above and below. *)
let (line_same @ total) (s : surface) (w : fraction) (k : t) (a : fraction) (b : {b : fraction | a.n = b.n && a.d = b.d}) (x : {x : line | line_is s w k a x}) : {u : unit | line_is s w k b x} =
  line_is_def s w k a x; line_is_def s w k b x; is_area_def s x.area_is a; is_area_def s x.area_is b; is_share_def x.share_is a w; is_share_def x.share_is b w
let rec (has_same @ total) (k : t) (a : fraction) (b : {b : fraction | a.n = b.n && a.d = b.d}) (l : {l : met list | has k a l}) : {u : unit | has k b l} =
  has_def k a l; has_def k b l; match l with [] -> () | m :: later -> if m.of_key = k && m.amount.n = a.n && m.amount.d = a.d then () else has_same k a b later
let rec (best_same @ total) (k : t) (a : fraction) (b : {b : fraction | a.n = b.n && a.d = b.d}) (l : {l : met list | best k a l}) : {u : unit | best k b l} =
  best_def k a l; best_def k b l; match l with [] -> () | m :: later -> beats_def a k m.amount m.of_key; beats_def b k m.amount m.of_key; best_same k a b later
let rec (another_same @ total) (k : t) (a : fraction) (b : {b : fraction | a.n = b.n && a.d = b.d}) (l : met list) : {u : unit | if another k a l then another k b l else not (another k b l)} =
  another_def k a l; another_def k b l; match l with [] -> () | m :: later -> equal_area_def m.amount a; equal_area_def m.amount b; another_same k a b later
let (top_same @ total) (k : t) (a : fraction) (b : {b : fraction | a.n = b.n && a.d = b.d}) (tie : bool) (l : {l : met list | top_says l k a tie}) : {u : unit | top_says l k b tie} =
  top_says_def l k a tie; top_says_def l k b tie; has_same k a b l; best_same k a b l; another_same k a b l

let (line_any @ total) (s : surface) (w : whole) (m : {m : met | 0Z <= m.amount.n && 0Z < m.amount.d && m.amount.n * w.d <= w.n * m.amount.d}) : {u : unit | line_is s w m.of_key m.amount (line_of s w m)} =
  line_of_def s w m; area_says s m.amount; share_says m.amount w; share_range (share m.amount w) m.amount w; line_is_def s w m.of_key m.amount (line_of s w m)

(* The first of a sound measure, with its area by [find]. *)
let (top_right @ total) (s : surface) (m : {m : measure | sound m && 0Z < m.whole.n}) (f : {f : first | top_says m.each f.it.of_key f.it.amount f.tie && 0Z < f.it.amount.n && 0Z < f.it.amount.d}) :
    {u : unit | let k = f.it.of_key in let a = find k m.each in top_says m.each k a f.tie && line_is s m.whole k a (line_of s m.whole f.it) && a.n = f.it.amount.n && a.d = f.it.amount.d} =
  let k = f.it.of_key in sound_parts m; sound_keys m.cover 0Z m.each 0Z; top_says_def m.each k f.it.amount f.tie; find_has k f.it.amount m.each;
  let a = find k m.each in top_same k f.it.amount a f.tie m.each; inside_within m.whole m.each f.it; line_any s m.whole f.it; line_same s m.whole k f.it.amount a (line_of s m.whole f.it)

let (largest_right @ total) (s : surface) (enough : fraction) (m : {m : measure | sound m && 0Z < m.whole.n}) : {u : unit | largest_says s enough m (largest_of s enough m)} =
  largest_of_def s enough m; largest_says_def s enough m (largest_of s enough m); sound_parts m; sound_keys m.cover 0Z m.each 0Z; first_says m.each;
  match first m.each with
  | None -> ()
  | Some f ->
    top_right s m f; line_of_def s m.whole f.it; reach_is enough f.it.amount m.whole;
    at_least_def enough f.it.amount m.whole; at_least_def enough (find f.it.of_key m.each) m.whole

let[@def] listed_says (s : surface) (least : fraction) (m : measure) (f : figures) : bool = match f with List_is l -> list_says s least m.whole m.each l | _ -> false
let (listed_right @ total) (s : surface) (least : part_of_one) (m : {m : measure | sound m && 0Z < m.whole.n}) : {u : unit | listed_says s least m (list_of s least m)} =
  list_of_def s least m; listed_says_def s least m (list_of s least m); sound_parts m; sound_keys m.cover 0Z m.each 0Z; list_right s least m.whole m.each

(* {1 Rocks} *)

(* One of [part] is the largest of [all], its polygon has the number [key], and [tie] is right for it. *)
let[@def] rec top_number (layer : polygon list) (all : met list) (key : t) (tie : bool) (part : met list) : bool =
  match part with
  | [] -> false
  | m :: later -> (top_says all m.of_key m.amount tie && number_at m.of_key layer = key) || top_number layer all key tie later

let[@def] rocks_say (s : surface) (alluvium : t) (by : by) (layer : polygon list) (m : measure) (single : measure) (f : figures) : bool =
  match f with
  | Rocks_are r ->
    lines_say s m.whole m.each r.rocks && is_rest r.none m.whole m.cover m.whole && 0Z <= r.none
    && is_rest r.rocks_double (total m.each) m.cover m.whole && 0Z <= r.rocks_double
    && (match r.dominant with
        | None -> r.rock_class = 0Z && (match (match by with Rock -> m.each | Polygon -> single.each) with [] -> true | _ -> false)
        | Some x ->
          let k = x.rock.key_is in
          r.rock_class = (if k = alluvium then 1Z else 2Z) && line_is s m.whole k (find k m.each) x.rock
          && (match by with Rock -> top_says m.each k (find k m.each) x.rock_tie | Polygon -> top_number layer single.each k x.rock_tie single.each))
  | _ -> false

let rec (amount_is @ total) (k : t) (l : met list) (w : {w : whole | all_within w l}) :
    {u : unit | let a = amount_of k l in let b = find k l in a.n = b.n && a.d = b.d && 0Z <= a.n && 0Z < a.d && a.n * w.d <= w.n * a.d} =
  amount_of_def k l; find_def k l; zero_def (); all_within_def w l; match l with [] -> () | m :: later -> if m.of_key = k then () else amount_is k later w

let rec (number_top @ total) (layer : polygon list) (all : met list) (tie : bool) (m : {m : met | top_says all m.of_key m.amount tie}) (part : {p : met list | has m.of_key m.amount p}) :
    {u : unit | top_number layer all (number_at m.of_key layer) tie part} =
  has_def m.of_key m.amount part; top_number_def layer all (number_at m.of_key layer) tie part;
  match part with
  | [] -> ()
  | x :: later -> if x.of_key = m.of_key && x.amount.n = m.amount.n && x.amount.d = m.amount.d then top_same m.of_key m.amount x.amount tie all else number_top layer all tie m later

let (rocks_right @ total) (s : surface) (alluvium : t) (by : by) (layer : polygon list) (m : {m : measure | sound m && 0Z < m.whole.n}) (single : {m : measure | sound m && 0Z < m.whole.n}) :
    {u : unit | rocks_say s alluvium by layer m single (rocks_of s alluvium by layer m single)} =
  rocks_of_def s alluvium by layer m single; rocks_say_def s alluvium by layer m single (rocks_of s alluvium by layer m single);
  sound_parts m; sound_keys m.cover 0Z m.each 0Z; sound_parts single; sound_keys single.cover 0Z single.each 0Z; lines_right s m.whole m.each; rest_says m.whole m.cover m.whole;
  total_sign m.whole m.each; at_most_def m.cover (total m.each); rest_says (total m.each) m.cover m.whole;
  let say (k : t) : {u : unit | line_is s m.whole k (find k m.each) (line_of s m.whole { of_key = k; amount = amount_of k m.each }) && (line_of s m.whole { of_key = k; amount = amount_of k m.each }).key_is = k} =
    amount_is k m.each m.whole; let x = { of_key = k; amount = amount_of k m.each } in
    line_any s m.whole x; line_of_def s m.whole x; line_same s m.whole k x.amount (find k m.each) (line_of s m.whole x) in
  match by with
  | Rock -> first_says m.each; (match first m.each with None -> () | Some f -> top_right s m f; say f.it.of_key)
  | Polygon ->
    first_says single.each;
    (match first single.each with
     | None -> ()
     | Some f -> top_says_def single.each f.it.of_key f.it.amount f.tie; number_top layer single.each f.tie f.it single.each; say (number_at f.it.of_key layer))

(* {1 Stage} *)

let[@def] rec none_reaches (enough : fraction) (w : fraction) (l : met list) : bool = match l with [] -> true | m :: later -> not (at_least enough m.amount w) && none_reaches enough w later

let[@def] stage_says (s : surface) (enough : fraction) (layer : polygon list) (m : measure) (f : figures) : bool =
  match f with
  | Stage_is None -> none_reaches enough m.whole m.each
  | Stage_is (Some x) ->
    let k = x.stage_line.key_is in let a = find k m.each in
    top_says m.each k a x.stage_tie && line_is s m.whole k a x.stage_line && at_least enough a m.whole && x.stage_class = number_at k layer
  | _ -> false

let rec (no_other_reaches @ total) (enough : part_of_one) (w : whole) (x : {x : sized | not (at_least enough x.amount w)}) (l : {l : met list | sized l && best x.of_key x.amount l && differ l})
    (all : {a : met list | inside_of l a && differ a && has x.of_key x.amount a}) : {u : unit | none_reaches enough w l} =
  sized_def l; best_def x.of_key x.amount l; none_reaches_def enough w l; differ_def l; inside_of_def l all;
  match l with
  | [] -> ()
  | m :: later ->
    (if at_least enough m.amount w then begin
        beats_def x.amount x.of_key m.amount m.of_key;
        (if m.of_key = x.of_key then begin find_has m.of_key m.amount all; find_has x.of_key x.amount all end else ());
        reach_up enough w m x
      end else ());
    no_other_reaches enough w x later all

let (stage_right @ total) (s : surface) (enough : part_of_one) (layer : polygon list) (m : {m : measure | sound m && 0Z < m.whole.n}) : {u : unit | stage_says s enough layer m (stage_of s enough layer m)} =
  stage_of_def s enough layer m; stage_says_def s enough layer m (stage_of s enough layer m); sound_parts m; sound_keys m.cover 0Z m.each 0Z; first_says m.each; none_reaches_def enough m.whole m.each;
  match first m.each with
  | None -> ()
  | Some f ->
    top_right s m f; line_of_def s m.whole f.it; reach_is enough f.it.amount m.whole;
    at_least_def enough f.it.amount m.whole; at_least_def enough (find f.it.of_key m.each) m.whole;
    if reaches enough f.it.amount m.whole then () else begin top_says_def m.each f.it.of_key f.it.amount f.tie; inside_self m.each; no_other_reaches enough m.whole f.it m.each m.each end

(* {1 Villages} *)

(* Every village that is met has its line, or its area is below half a square metre. *)
let[@def] rec villages_say (w : fraction) (l : met list) (out : village list) : bool =
  match l with
  | [] -> (match out with [] -> true | _ -> false)
  | m :: later ->
    if 2Z * m.amount.n < 10_000Z * m.amount.d then villages_say w later out
    else
      match out with
      | [] -> false
      | v :: rest ->
        v.village = m.of_key && rounds_to v.metres m.amount.n (10_000Z * m.amount.d) && 1Z <= v.metres && is_share v.its_share m.amount w && 0Z <= v.its_share && v.its_share <= 1_000_000Z
        && villages_say w later rest

let (metres_say @ total) (a : area) : {u : unit | rounds_to (metres a) a.n (10_000Z * a.d) && 0Z <= metres a && (if metres a = 0Z then 2Z * a.n < 10_000Z * a.d else 10_000Z * a.d <= 2Z * a.n)} =
  metres_def a; let f = { n = a.n; d = 10_000Z * a.d } in nearest_says f; not_negative (nearest f) f.n f.d; rounds_to_def (nearest f) f.n f.d;
  if 1Z <= nearest f then grow 1Z (2Z * nearest f - 1Z) f.d else ()

let rec (villages_right @ total) (w : whole) (l : {l : met list | all_within w l}) : {u : unit | villages_say w l (villages_of w l)} =
  all_within_def w l; villages_of_def w l; villages_say_def w l (villages_of w l);
  match l with [] -> () | m :: later -> villages_right w later; metres_say m.amount; share_says m.amount w; share_range (share m.amount w) m.amount w
let[@def] area_list_says (m : measure) (f : figures) : bool =
  match f with Villages_are r -> rounds_to r.square_metres m.whole.n (10_000Z * m.whole.d) && 0Z <= r.square_metres && villages_say m.whole m.each r.villages
      && is_rest r.villages_double (total m.each) m.cover m.whole && 0Z <= r.villages_double
    | _ -> false
