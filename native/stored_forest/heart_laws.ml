(* What a reader would expect of the answers. [reply_to q] is the answer to the words of the question [q]. *)
open Bigint
open Word_spec
open Common_plain
open Asked_spec
open Sheet_spec
open Forest_spec
open Reading_laws
open Plain_range
open Plain_forest
open Range_laws
open Weather_laws
open Feature_laws
open Lead_laws
open Side_laws
open Walk_laws
open Forest_laws

(* The sheet of a question: each tree is given as its list of nodes. *)
let[@def] rec trees_listed (l : tree list) : given list = match l with [] -> [] | v :: r -> Listed v :: trees_listed r
let[@def] rec forests_listed (l : forest list) : given_forest list = match l with [] -> [] | v :: r -> { of_zone = v.zone; given = trees_listed v.trees } :: forests_listed r
let[@def] sheet_of (q : question) : sheet =
  { short = q.leave; sizes = q.scale; at = q.time; field = q.place; near = q.zones; days = q.images; stock = forests_listed q.forests; seen = q.pixels }
let rec (trees_listed_is @ total) (l : tree list) : {u : unit | trees_of (trees_listed l) === l && all_given (trees_listed l)} =
  trees_listed_def l; trees_of_def (trees_listed l); all_given_def (trees_listed l); match l with [] -> () | v :: r -> tree_of_def (Listed v); is_given_def (Listed v); trees_listed_is r
let rec (forests_listed_is @ total) (l : forest list) : {u : unit | forests_of (forests_listed l) === l && stock_given (forests_listed l)} =
  forests_listed_def l; forests_of_def (forests_listed l); stock_given_def (forests_listed l); match l with [] -> () | v :: r -> trees_listed_is v.trees; forests_listed_is r
let (sheet_is @ total) (q : question) : {u : unit | question_of (sheet_of q) === q && is_whole (sheet_of q) === is_even q} =
  sheet_of_def q; question_of_def (sheet_of q); is_whole_def (sheet_of q); is_even_def q; forests_listed_is q.forests

(* The answer to the line of a question, with its trees as lists of nodes. *)
let[@def] reply_to (q : question) : t option list = Question_spec.reply (written (sheet_of q))
(* The question fits in a line and is not refused. *)
let[@def] is_asked (q : question) : bool = is_even q && first_reason (checks_of q) = 0Z
let (replied @ total) (q : {q : question | is_even q}) : {u : unit | reply_to q === Question_spec.answer q} = reply_to_def q; sheet_is q; written_is_read (sheet_of q); Question_spec.reply_def (written (sheet_of q))
(* A line with the texts of trees is answered as the line with the lists of nodes that they say. *)
let (texts_as_lists @ total) (s : {s : sheet | is_whole s}) : {u : unit | is_even (question_of s) && Question_spec.reply (written s) === reply_to (question_of s)} =
  is_whole_def s; question_of_def s; is_even_def (question_of s); replied (question_of s); written_is_read s; Question_spec.reply_def (written s)

(* {1 Texts of another form}  Whether a text that says no list of nodes is among the trees. *)

let[@def] is_unread (g : given) : bool = match g with Listed _ -> false | Stored w -> (match Stored_spec.nodes_said w with Some _ -> false | None -> true)
let[@def] rec some_unread (l : given list) : bool = match l with [] -> false | g :: r -> is_unread g || some_unread r
let[@def] rec stock_unread (l : given_forest list) : bool = match l with [] -> false | g :: r -> some_unread g.given || stock_unread r
let rec (unread_is_bad @ total) (l : {l : given list | some_unread l}) : {u : unit | bad_trees (trees_of l)} =
  some_unread_def l; trees_of_def l; bad_trees_def (trees_of l);
  match l with
  | [] -> ()
  | g :: r -> is_unread_def g; tree_of_def g; bad_tree_def (tree_of g); amount_of_def ([] : node list); off_def 1Z 0Z 100_000Z; if is_unread g then () else unread_is_bad r
let rec (unread_forest_is_bad @ total) (l : {l : given_forest list | stock_unread l}) : {u : unit | bad_forests (forests_of l)} =
  stock_unread_def l; forests_of_def l; bad_forests_def (forests_of l); match l with [] -> () | g :: r -> if some_unread g.given then unread_is_bad g.given else unread_forest_is_bad r
(* A sheet with such a text gets the name of a refusal alone, and it is 17 when nothing before the trees is refused. *)
let (unread_refused @ total) (s : {s : sheet | is_whole s && stock_unread s.stock}) :
    {u : unit | let q = question_of s in let why = first_reason (checks_of q) in not (is_asked q) && Question_spec.reply (written s) === [ Some why ] && 11Z <= why && why <= 17Z
      && (why = 17Z || 101Z <= amount_of q.images || 21Z <= amount_of q.zones || 21Z <= amount_of q.forests || bad_scene q.pixels || bad_moment q.time || bad_times q.images || bad_weather q.images || bad_place q.place || some_outside q.place q.pixels
        || bad_zones q.zones || bad_zones (zones_with q.forests))} =
  let q = question_of s in texts_as_lists s; replied q; unread_forest_is_bad s.stock; question_of_def s; is_asked_def q; checks_of_def q; Question_spec.answer_def q; refused_is q; Cell_spec.refuse_def (Range_spec.refusal_of q);
  match checks_of q with
  | [ a; b; c; d; e; f; g; h ] ->
    first_reason_def [ a; b; c; d; e; f; g; h ]; first_reason_def [ b; c; d; e; f; g; h ]; first_reason_def [ c; d; e; f; g; h ]; first_reason_def [ d; e; f; g; h ]; first_reason_def [ e; f; g; h ]; first_reason_def [ f; g; h ]; first_reason_def [ g; h ]
  | _ -> ()

(* {1 Questions that are not refused} *)

(* None of the eight refusals holds. *)
let[@def] is_fine (q : question) : bool =
  not (101Z <= amount_of q.images || 21Z <= amount_of q.zones || 21Z <= amount_of q.forests) && not (bad_scene q.pixels) && not (bad_moment q.time || bad_times q.images) && not (bad_weather q.images) && not (bad_place q.place || some_outside q.place q.pixels)
  && not (bad_zones q.zones || bad_zones (zones_with q.forests)) && not (bad_forests q.forests) && not (bad_scale q.scale)
let (fine_is @ total) (q : question) : {u : unit | is_fine q === (first_reason (checks_of q) = 0Z)} =
  is_fine_def q; checks_of_def q;
  match checks_of q with
  | [ a; b; c; d; e; f; g; h ] ->
    first_reason_def [ a; b; c; d; e; f; g; h ]; first_reason_def [ b; c; d; e; f; g; h ]; first_reason_def [ c; d; e; f; g; h ]; first_reason_def [ d; e; f; g; h ]; first_reason_def [ e; f; g; h ]; first_reason_def [ f; g; h ];
    first_reason_def [ g; h ]; first_reason_def [ h ]; first_reason_def []
  | _ -> ()
let (asked_is @ total) (q : {q : question | is_asked q}) : {u : unit | is_even q && is_fine q && is_ready q && all_ready q q.pixels && reply_to q === Some 0Z :: values_for q q.pixels} =
  is_asked_def q; fine_is q; replied q; Question_spec.answer_def q; refused_is q; is_ready_for_all q; figures_are q

(* Two questions with the same first zone that give each pixel the same give one answer. *)
let rec (values_same @ total) (q : question) (r : {r : question | first_zone r === first_zone q}) (l : pixel list) (same : (p : pixel) -> {u : unit | told_for r p === told_for q p}) : {u : unit | values_for r l === values_for q l} =
  values_for_def q l; values_for_def r l; match l with [] -> () | p :: rest -> same p; values_same q r rest same

(* {1 One pixel after the other} *)

let[@def] alone (q : question) (p : pixel) : question = { q with pixels = [ p ] }
(* The three values of each pixel, from a question about this pixel alone. *)
let[@def] rec each_alone (q : question) (l : pixel list) : t option list = match l with [] -> [] | p :: r -> (match reply_to (alone q p) with [ _; n; why; zone ] -> n :: why :: zone :: each_alone q r | _ -> [])
let[@def] rec all_asked (q : question) (l : pixel list) : bool = match l with [] -> true | p :: r -> is_asked (alone q p) && all_asked q r
let (alone_told @ total) (q : question) (p : pixel) : {u : unit | told_for (alone q p) p === told_for q p && first_zone (alone q p) === first_zone q} =
  let r = alone q p in alone_def q p; told_for_def q p; told_for_def r p; first_zone_def q; first_zone_def r; day_of_def q; day_of_def r;
  match q.zones with [] -> () | z :: _ -> (match trees_for z q.forests with None -> () | Some v -> pixel_told_def q (day_of q) (has_day q.time q.images) v p; pixel_told_def r (day_of q) (has_day q.time q.images) v p)
let (alone_asked @ total) (q : {q : question | is_asked q}) (p : {p : pixel | not (bad_scene [ p ]) && not (some_outside q.place [ p ])}) : {u : unit | is_asked (alone q p)} =
  let r = alone q p in alone_def q p; asked_is q; is_fine_def q; is_fine_def r; fine_is r; is_asked_def r; is_even_def q; is_even_def r
let rec (pixels_alone @ total) (q : {q : question | is_asked q}) (l : {l : pixel list | not (bad_scene l) && not (some_outside q.place l)}) : {u : unit | all_asked q l && values_for q l === each_alone q l} =
  bad_scene_def l; some_outside_def q.place l; values_for_def q l; each_alone_def q l; all_asked_def q l;
  match l with
  | [] -> ()
  | p :: r ->
    bad_scene_def [ p ]; bad_scene_def []; some_outside_def q.place [ p ]; some_outside_def q.place []; alone_asked q p; let s = alone q p in asked_is s; alone_told q p; alone_def q p; values_for_def s [ p ]; values_for_def s []; pixels_alone q r
let (pixel_alone @ total) (q : {q : question | is_asked q}) : {u : unit | all_asked q q.pixels && reply_to q === Some 0Z :: each_alone q q.pixels} = asked_is q; is_fine_def q; pixels_alone q q.pixels

(* {1 The order of the trees} *)

(* [v] at place [k] of the later ones, or behind them. *)
let[@def] rec put_at (k : t) (v : ('a : immutable_data)) (l : ('a : immutable_data) list) : 'a list = match l with [] -> [ v ] | w :: r -> if k <= 0Z then v :: l else w :: put_at (k - 1Z) v r
let rec (amount_put @ total) (k : t) (v : ('a : immutable_data)) (l : ('a : immutable_data) list) : {u : unit | amount_of (put_at k v l) = amount_of l + 1Z} =
  put_at_def k v l; amount_of_def (put_at k v l); amount_of_def l; amount_of_def (v :: l); match l with [] -> amount_of_def ([] : 'a list) | _ :: r -> amount_put (k - 1Z) v r
let rec (sum_on @ total) (f : feature_value list) (l : tree list) (s : t) (d : t) : {u : unit | over_trees f l (s + d) = over_trees f l s + d} =
  over_trees_def f l (s + d); over_trees_def f l s; match l with [] -> () | v :: r -> leaf_given_def f v; sum_on f r (s + leaf_given f v) d
let rec (sum_put @ total) (f : feature_value list) (k : t) (v : tree) (l : tree list) (s : t) : {u : unit | over_trees f (put_at k v l) s = over_trees f l s + leaf_given f v} =
  put_at_def k v l; over_trees_def f (put_at k v l) s; over_trees_def f l s; leaf_given_def f v; over_trees_def f (v :: l) s; sum_on f l s (leaf_given f v); match l with [] -> over_trees_def f [] (s + leaf_given f v) | w :: r -> leaf_given_def f w; sum_put f (k - 1Z) v r (s + leaf_given f w)
let rec (bad_put @ total) (k : t) (v : tree) (l : tree list) : {u : unit | bad_trees (put_at k v l) === (bad_trees l || bad_tree v)} =
  put_at_def k v l; bad_trees_def (put_at k v l); bad_trees_def l; bad_trees_def (v :: l); match l with [] -> bad_trees_def [] | _ :: r -> bad_put (k - 1Z) v r
(* The first forest of the question has the trees [l]. *)
let[@def] with_trees (q : question) (zone : t) (l : tree list) (rest : forest list) : question = { q with forests = { zone; trees = l } :: rest }
let (order_told @ total) (q : question) (zone : t) (k : t) (v : tree) (l : tree list) (rest : forest list) (p : pixel) : {u : unit | told_for (with_trees q zone (put_at k v l) rest) p === told_for (with_trees q zone (v :: l) rest) p} =
  let r = with_trees q zone (put_at k v l) rest in let s = with_trees q zone (v :: l) rest in with_trees_def q zone (put_at k v l) rest; with_trees_def q zone (v :: l) rest; told_for_def r p; told_for_def s p; day_of_def r; day_of_def s;
  match q.zones with
  | [] -> ()
  | z :: _ ->
    trees_for_def z r.forests; trees_for_def z s.forests; let d = day_of r in let some = has_day q.time q.images in
    if zone = z then begin
      pixel_told_def r d some (put_at k v l) p; pixel_told_def s d some (v :: l) p; amount_put k v l; amount_is (put_at k v l); amount_is (v :: l); amount_of_def (v :: l);
      match bands_of p with
      | None -> ()
      | Some b -> (match quantities_at q.leave (weights_of q.place p.x p.y) d with None -> () | Some m -> let f = nine b m in sum_put f k v l 0Z; sum_put f 0Z v l 0Z; put_at_def 0Z v l; over_trees_def f (v :: l) 0Z; leaf_given_def f v; sum_on f l 0Z (leaf_given f v))
    end else (match trees_for z rest with None -> () | Some m -> pixel_told_def r d some m p; pixel_told_def s d some m p)
let (order_of_trees @ total) (q : {q : question | is_even q}) (zone : t) (k : t) (v : tree) (l : tree list) (rest : forest list) :
    {u : unit | is_even (with_trees q zone (v :: l) rest) && reply_to (with_trees q zone (put_at k v l) rest) === reply_to (with_trees q zone (v :: l) rest)} =
  let r = with_trees q zone (put_at k v l) rest in let s = with_trees q zone (v :: l) rest in with_trees_def q zone (put_at k v l) rest; with_trees_def q zone (v :: l) rest; is_even_def q; is_even_def r; is_even_def s;
  checks_of_def r; checks_of_def s; bad_forests_def r.forests; bad_forests_def s.forests; bad_put k v l; bad_trees_def (v :: l); amount_put k v l; amount_of_def (v :: l); zones_with_def r.forests; zones_with_def s.forests; amount_of_def r.forests; amount_of_def s.forests;
  refused_is r; refused_is s; replied r; replied s; Question_spec.answer_def r; Question_spec.answer_def s; figures_are r; figures_are s; first_zone_def r; first_zone_def s; values_same s r q.pixels (fun p -> order_told q zone k v l rest p)

(* {1 What has no effect}  Both questions are not refused. *)

let (told_alike @ total) (q : question) (r : {r : question | r.leave === q.leave && r.scale === q.scale && r.place === q.place && r.zones === q.zones && day_of r === day_of q && has_day r.time r.images === has_day q.time q.images
      && (match q.zones with [] -> true | z :: _ -> trees_for z r.forests === trees_for z q.forests)}) (p : pixel) : {u : unit | told_for r p === told_for q p} =
  told_for_def q p; told_for_def r p;
  match q.zones with [] -> () | z :: _ -> (match trees_for z q.forests with None -> () | Some v -> pixel_told_def q (day_of q) (has_day q.time q.images) v p; pixel_told_def r (day_of q) (has_day q.time q.images) v p)
(* An image outside the day. *)
let rec (day_put @ total) (time : t) (k : t) (i : {i : image | not (in_day time i.taken)}) (l : image list) (day : held_four list) : {u : unit | day_over time (put_at k i l) day === day_over time l day && has_day time (put_at k i l) === has_day time l} =
  let m = put_at k i l in put_at_def k i l; day_over_def time m day; day_over_def time l day; has_day_def time m; has_day_def time l; day_is time i;
  match l with [] -> () | j :: r -> day_put time (k - 1Z) i r (if is_of_day time j then with_image day j.quantities else day)
let[@def] with_images (q : question) (l : image list) : question = { q with images = l }
let (other_day @ total) (q : {q : question | is_asked q}) (k : t) (i : {i : image | not (in_day q.time i.taken) && is_asked (with_images q (put_at k i q.images))}) : {u : unit | reply_to (with_images q (put_at k i q.images)) === reply_to q} =
  let r = with_images q (put_at k i q.images) in with_images_def q (put_at k i q.images); asked_is q; asked_is r; day_of_def q; day_of_def r; day_put q.time k i q.images (nothings 17Z); first_zone_def q; first_zone_def r; values_same q r q.pixels (fun p -> told_alike q r p)
(* A forest of another zone than the first of the list. *)
let rec (trees_put @ total) (z : t) (k : t) (f : {f : forest | f.zone <> z}) (l : forest list) : {u : unit | trees_for z (put_at k f l) === trees_for z l} =
  let m = put_at k f l in put_at_def k f l; trees_for_def z m; trees_for_def z l; match l with [] -> () | _ :: r -> trees_put z (k - 1Z) f r
let[@def] with_forests (q : question) (l : forest list) : question = { q with forests = l }
let (other_forest @ total) (q : {q : question | is_asked q}) (k : t) (f : {f : forest | is_asked (with_forests q (put_at k f q.forests)) && (match q.zones with [] -> true | z :: _ -> f.zone <> z)}) :
    {u : unit | reply_to (with_forests q (put_at k f q.forests)) === reply_to q} =
  let r = with_forests q (put_at k f q.forests) in with_forests_def q (put_at k f q.forests); asked_is q; asked_is r; day_of_def q; day_of_def r; first_zone_def q; first_zone_def r; (match q.zones with [] -> () | z :: _ -> trees_put z k f q.forests);
  values_same q r q.pixels (fun p -> told_alike q r p)
(* The zones behind the first. *)
let[@def] with_zones (q : question) (l : t list) : question = { q with zones = l }
let (later_told @ total) (q : question) (z : t) (l : t list) (m : t list) (p : pixel) : {u : unit | told_for (with_zones q (z :: l)) p === told_for (with_zones q (z :: m)) p} =
  let r = with_zones q (z :: l) in let s = with_zones q (z :: m) in with_zones_def q (z :: l); with_zones_def q (z :: m); told_for_def r p; told_for_def s p; day_of_def r; day_of_def s;
  match trees_for z q.forests with None -> () | Some v -> pixel_told_def r (day_of r) (has_day q.time q.images) v p; pixel_told_def s (day_of r) (has_day q.time q.images) v p
let (later_zones @ total) (q : question) (z : t) (l : {l : t list | is_asked (with_zones q (z :: l))}) (m : {m : t list | is_asked (with_zones q (z :: m))}) : {u : unit | reply_to (with_zones q (z :: l)) === reply_to (with_zones q (z :: m))} =
  let r = with_zones q (z :: l) in let s = with_zones q (z :: m) in with_zones_def q (z :: l); with_zones_def q (z :: m); asked_is r; asked_is s; first_zone_def r; first_zone_def s; values_same s r q.pixels (fun p -> later_told q z l m p)

(* {1 A cell without a number}  Where [short] = none gives a number, [leave] gives the same. *)

let[@def] leaving (q : question) : question = { q with leave = true }
let[@def] number_in (a : t option list) : t option = Plain.out a 1Z
let (four_left @ total) (w : weights) (h : held_four) : {u : unit | match between_four false w h with None -> true | Some f -> between_four true w h === Some f} = between_four_def false w h; between_four_def true w h
let rec (quantities_left @ total) (w : weights) (day : held_four list) : {u : unit | match quantities_at false w day with None -> true | Some l -> quantities_at true w day === Some l} =
  quantities_at_def false w day; quantities_at_def true w day; match day with [] -> () | h :: r -> four_left w h; quantities_left w r
let (leave_same @ total) (q : {q : question | is_asked q && not q.leave && not (number_in (reply_to q) === None)}) (p : {p : pixel | q.pixels === [ p ]}) : {u : unit | is_asked (leaving q) && reply_to (leaving q) === reply_to q} =
  let r = leaving q in leaving_def q; asked_is q; is_fine_def q; is_fine_def r; fine_is r; is_asked_def r; is_even_def q; is_even_def r; asked_is r; let a = reply_to q in number_in_def a; Plain.out_def a 1Z; values_for_def q [ p ]; values_for_def q []; values_for_def r [ p ]; values_for_def r [];
  (match a with _ :: b -> Plain.out_def b 0Z | [] -> ()); first_zone_def q; first_zone_def r; told_for_def q p; told_for_def r p; day_of_def q; day_of_def r; without_def 1Z; without_def 2Z; without_def 3Z; without_def 4Z; without_def 5Z;
  match q.zones with
  | [] -> ()
  | z :: _ ->
    (match trees_for z q.forests with
      | None -> ()
      | Some v -> let d = day_of q in let some = has_day q.time q.images in pixel_told_def q d some v p; pixel_told_def r d some v p; quantities_left (weights_of q.place p.x p.y) d)

(* {1 Between the numbers that go in} *)

(* The mean of each cell that counts is at most [high] billionths, or at least [low]. *)
let[@def] rec all_below (high : t) (l : part list) : bool = match l with [] -> true | c :: r -> all_below high r && (c.heavy = 0Z || c.known = 0Z || c.adds <= high * c.known)
let[@def] rec all_above (low : t) (l : part list) : bool = match l with [] -> true | c :: r -> all_above low r && (c.heavy = 0Z || c.known = 0Z || low * c.known <= c.adds)
let (product_up @ total) (p : {p : t | 0Z <= p}) (q : {q : t | 0Z <= q}) : {u : unit | 0Z <= p * q} = ()
let rec (not_above @ total) (high : t) (l : {l : part list | are_parts l && all_below high l}) : {u : unit | excess high l <= 0Z && 0Z < unders l} =
  are_parts_def l; all_below_def high l; excess_def high l; unders_def l;
  match l with
  | [] -> ()
  | c :: r ->
    is_part_def c; not_above high r; if c.heavy = 0Z || c.known = 0Z then () else begin up_product c.known (unders r); product_up c.known (0Z - excess high r); product_up c.heavy (high * c.known - c.adds); product_up (c.heavy * (high * c.known - c.adds)) (unders r);
      let _ : {u : unit | c.heavy * (c.adds - high * c.known) * unders r = 0Z - c.heavy * (high * c.known - c.adds) * unders r && c.known * excess high r = 0Z - c.known * (0Z - excess high r)} = () in () end
let rec (above_all @ total) (low : t) (limit : {limit : t | limit < low}) (l : {l : part list | are_parts l && all_above low l}) : {u : unit | 0Z <= excess limit l && 0Z < unders l && (all_empty l || 0Z < excess limit l)} =
  are_parts_def l; all_above_def low l; excess_def limit l; unders_def l; all_empty_def l;
  match l with
  | [] -> ()
  | c :: r ->
    is_part_def c; above_all low limit r; if c.heavy = 0Z || c.known = 0Z then () else begin up_product c.known (unders r); product_up c.known (excess limit r); up_product (low - limit) c.known; up_product c.heavy (c.adds - limit * c.known); up_product (c.heavy * (c.adds - limit * c.known)) (unders r) end
let rec (all_below_more @ total) (high : t) (limit : {limit : t | high <= limit}) (l : {l : part list | are_parts l && all_below high l}) : {u : unit | all_below limit l} =
  are_parts_def l; all_below_def high l; all_below_def limit l; match l with [] -> () | c :: r -> is_part_def c; product_up (limit - high) c.known; all_below_more high limit r
(* A quantity of the weather lies between the means of the cells that count. [n] is the number of its feature. *)
let (quantity_within @ total) (q : {q : question | is_even q && not (bad_place q.place)}) (p : {p : pixel | not (some_outside q.place [ p ])}) (n : {n : t | 9Z <= n && n <= 25Z}) (low : t) (high : t) (limit : t) :
    {u : unit | let l = parts_of q p (n - 9Z) in (not (all_below high l && high <= limit) || not (is_above q p n limit)) && (not (all_above low l && limit < low && not (all_empty l)) || is_above q p n limit)} =
  some_outside_def q.place [ p ]; some_outside_def q.place []; place_is q.place; Range_spec.place_in_def q.place; is_inside_def q p; let l = parts_of q p (n - 9Z) in parts_are q p (n - 9Z); is_above_def q p n limit;
  (if limit < low && all_above low l then above_all low limit l else ()); if high <= limit && all_below high l then begin all_below_more high limit l; not_above limit l end else ()

(* The leaves of all trees that are kept for a zone lie between [low] and [high]. *)
let[@def] rec leaves_within (low : t) (high : t) (l : node list) : bool = match l with [] -> true | v :: r -> leaves_within low high r && (match v with Leaf n -> low <= n && n <= high | Split _ -> true)
let[@def] rec trees_within (low : t) (high : t) (l : tree list) : bool = match l with [] -> true | v :: r -> trees_within low high r && leaves_within low high v.nodes
let[@def] rec zone_within (low : t) (high : t) (zone : t) (l : forest list) : bool = match l with [] -> true | f :: r -> zone_within low high zone r && (f.zone <> zone || trees_within low high f.trees)
let rec (leaf_within @ total) (low : t) (high : t) (l : {l : node list | leaves_within low high l}) (e : {e : t | is_leaf (node_at l e)}) : {u : unit | low <= number_of (node_at l e) && number_of (node_at l e) <= high} =
  leaves_within_def low high l; node_at_def l e; is_leaf_def (node_at l e); number_of_def (node_at l e); match l with [] -> () | _ :: r -> if e <= 0Z then () else leaf_within low high r (e - 1Z)
let rec (sum_within @ total) (q : question) (p : pixel) (low : t) (high : t) (l : {l : tree list | trees_within low high l && not (bad_trees l)}) : {u : unit | low * amount_of l <= trees_sum q p l && trees_sum q p l <= high * amount_of l} =
  trees_within_def low high l; bad_trees_def l; trees_sum_def q p l; amount_of_def l;
  match l with
  | [] -> ()
  | v :: r -> let w = Way_laws.way_told q p v in let e = Way_laws.last_of w in is_leaf_of_def q p v.nodes e; is_leaf_def (node_at v.nodes e); leaf_within low high v.nodes e; sum_within q p low high r
let (nearest_order @ total) (p : t) (q : {q : t | 0Z < q}) (r : {r : t | Plain.is_nearest p q r}) (x : t) (y : {y : t | 0Z < y && p * y <= x * q}) (s : {s : t | Plain.is_nearest x y s}) : {u : unit | r <= s} =
  Plain.is_nearest_def p q r; Plain.is_nearest_def x y s;
  if s < r then begin
    let a = 2Z * p + q - 2Z * (r * q) in let b = 2Z * (s * y) - 2Z * x + y in up_product b q; product_up a y; product_up (r - s - 1Z) (q * y);
    let _ : {u : unit | a * y = 2Z * (p * y) + q * y - 2Z * (r * (q * y))} = () in let _ : {u : unit | b * q = 2Z * (s * (q * y)) - 2Z * (x * q) + q * y} = () in let _ : {u : unit | (r - s - 1Z) * (q * y) = r * (q * y) - s * (q * y) - q * y} = () in () end else ()
let (times_over @ total) (n : {n : t | 0Z <= n}) (s : t) (h : {h : t | s <= h * n}) (a : {a : t | 0Z <= a}) (b : {b : t | 0Z <= b}) : {u : unit | s * a * b <= h * a * (n * b)} =
  product_up (h * n - s) a; product_up ((h * n - s) * a) b; let _ : {u : unit | (h * n - s) * a * b = h * a * (n * b) - s * a * b} = () in ()
let (times_under @ total) (n : {n : t | 0Z <= n}) (s : t) (h : {h : t | h * n <= s}) (a : {a : t | 0Z <= a}) (b : {b : t | 0Z <= b}) : {u : unit | h * a * (n * b) <= s * a * b} =
  product_up (s - h * n) a; product_up ((s - h * n) * a) b; let _ : {u : unit | (s - h * n) * a * b = s * a * b - h * a * (n * b)} = () in ()
let rec (model_within @ total) (low : t) (high : t) (zone : t) (l : {l : forest list | zone_within low high zone l && not (bad_forests l)}) (v : {v : tree list | trees_for zone l === Some v}) : {u : unit | trees_within low high v && not (bad_trees v)} =
  zone_within_def low high zone l; bad_forests_def l; trees_for_def zone l; match l with [] -> () | f :: r -> if f.zone = zone then () else model_within low high zone r v
(* So the answer lies between them, each scaled and rounded as the answer is. *)
let (within_leaves @ total) (q : {q : question | is_asked q}) (p : {p : pixel | q.pixels === [ p ]}) (zone : {z : t | first_zone q === Some z}) (low : t) (high : {h : t | zone_within low h zone q.forests})
    (least : {r : t | Plain.is_nearest (low * q.scale.a) q.scale.b r}) (most : {r : t | Plain.is_nearest (high * q.scale.a) q.scale.b r}) : {u : unit | match number_in (reply_to q) with None -> true | Some n -> least <= n && n <= most} =
  asked_is q; is_fine_def q; all_ready_def q [ p ]; told_right q p; let a = reply_to q in number_in_def a; Plain.out_def a 1Z; (match a with _ :: b -> Plain.out_def b 0Z | [] -> ()); values_for_def q [ p ]; is_ready_def q; same_zones q.forests; zone_is q p zone q.forests;
  let t = told_for q p in says_pixel_def q p t.number (Some t.why) (first_zone q);
  match t.number, trees_for zone q.forests with
  | Some n, Some v ->
    let s = trees_sum q p v in let m = many v in model_within low high zone q.forests v; amount_is v; sum_within q p low high v; denominator m q.scale.b; times_over m s high q.scale.a q.scale.b; times_under m s low q.scale.a q.scale.b;
    nearest_order (s * q.scale.a) (m * q.scale.b) n (high * q.scale.a) q.scale.b most; nearest_order (low * q.scale.a) q.scale.b least (s * q.scale.a) (m * q.scale.b) n
  | None, _ -> ()
  | Some _, None -> reason_def q p
(* The leaves of a table that is not refused are from -10^9 to 10^9. So the answer is between these two, scaled and rounded as the answer is. *)
let rec (leaves_of_range @ total) (n : t) (i : t) (l : {l : node list | not (bad_nodes n i l)}) : {u : unit | leaves_within (-1_000_000_000Z) 1_000_000_000Z l} =
  bad_nodes_def n i l; leaves_within_def (-1_000_000_000Z) 1_000_000_000Z l; match l with [] -> () | v :: r -> bad_node_def n i v; (match v with Leaf v -> off_def (-1_000_000_000Z) v 1_000_000_000Z | Split _ -> ()); leaves_of_range n (i + 1Z) r
let rec (trees_of_range @ total) (l : {l : tree list | not (bad_trees l)}) : {u : unit | trees_within (-1_000_000_000Z) 1_000_000_000Z l} =
  bad_trees_def l; trees_within_def (-1_000_000_000Z) 1_000_000_000Z l; match l with [] -> () | v :: r -> bad_tree_def v; leaves_of_range (amount_of v.nodes) 0Z v.nodes; trees_of_range r
let rec (forests_of_range @ total) (zone : t) (l : {l : forest list | not (bad_forests l)}) : {u : unit | zone_within (-1_000_000_000Z) 1_000_000_000Z zone l} =
  bad_forests_def l; zone_within_def (-1_000_000_000Z) 1_000_000_000Z zone l; match l with [] -> () | f :: r -> trees_of_range f.trees; forests_of_range zone r
let (within_range @ total) (q : {q : question | is_asked q}) (p : {p : pixel | q.pixels === [ p ]}) (zone : {z : t | first_zone q === Some z}) (least : {r : t | Plain.is_nearest (-1_000_000_000Z * q.scale.a) q.scale.b r}) (most : {r : t | Plain.is_nearest (1_000_000_000Z * q.scale.a) q.scale.b r}) :
    {u : unit | match number_in (reply_to q) with None -> true | Some n -> least <= n && n <= most} =
  asked_is q; is_fine_def q; bad_scale_def q.scale; off_def 1Z q.scale.b 1_000_000_000Z; forests_of_range zone q.forests; within_leaves q p zone (-1_000_000_000Z) 1_000_000_000Z least most
