(* Laws for a reader on the answer for a pixel and on the words of a line, about the definition alone: when a number is missing, the mean over the trees, which forest is taken, what a reply has in it
   and in which order, and which word of a line is which number. *)
open Bigint
open Word_spec
open Asked_spec

(* {1 The weather} *)

(* An image is of the day of the pixels from 12 hours before them on, and up to and without 12 hours after them. Only such an image adds its numbers, each to its own cell of its own quantity, and a missing one adds nothing. *)
let (image_adds @ total) (time : t) (i : image) (r : image list) (day : Forest_spec.held_four list) (h : Forest_spec.held_four) (d : Forest_spec.held_four list) (v : four) (l : four list) :
    {u : unit | let more (h : Forest_spec.held) (v : t option) : Forest_spec.held = (match v with None -> h | Some v -> { Forest_spec.total = h.Forest_spec.total + v; count = h.Forest_spec.count + 1Z }) in
      Forest_spec.day_over time [] day === day && Forest_spec.day_over time (i :: r) day === Forest_spec.day_over time r (if time - 43_200_000Z <= i.taken && i.taken < time + 43_200_000Z then Forest_spec.with_image day i.quantities else day)
      && Forest_spec.with_image (h :: d) (v :: l)
        === { Forest_spec.h1 = more h.Forest_spec.h1 v.lower_left; h2 = more h.Forest_spec.h2 v.lower_right; h3 = more h.Forest_spec.h3 v.upper_left; h4 = more h.Forest_spec.h4 v.upper_right } :: Forest_spec.with_image d l} =
  Forest_spec.day_over_def time [] day; Forest_spec.day_over_def time (i :: r) day; Forest_spec.is_of_day_def time i; Forest_spec.with_image_def (h :: d) (v :: l); Forest_spec.with_number_def h.Forest_spec.h1 v.lower_left;
  Forest_spec.with_number_def h.Forest_spec.h2 v.lower_right; Forest_spec.with_number_def h.Forest_spec.h3 v.upper_left; Forest_spec.with_number_def h.Forest_spec.h4 v.upper_right
(* The weight of a cell is the piece on the other side of the pixel. A cell with a weight and a number adds weight times mean to the sum top / low, and one without a weight changes nothing. *)
let (cell_adds @ total) (p : place) (x : t) (y : t) (z : Forest_spec.line) (w : t) (h : Forest_spec.held) :
    {u : unit | Forest_spec.weights_of p x y === { Forest_spec.w1 = (p.right - x) * (p.above - y); w2 = (x - p.left) * (p.above - y); w3 = (p.right - x) * (y - p.below); w4 = (x - p.left) * (y - p.below) }
      && (let n = Forest_spec.with_cell z w h in let s = z.Forest_spec.sum in if w = 0Z then n === z else if h.Forest_spec.count = 0Z then n.Forest_spec.sum === s && n.Forest_spec.weight = z.Forest_spec.weight && n.Forest_spec.lost
        else n.Forest_spec.sum.Forest_spec.top = s.Forest_spec.top * h.Forest_spec.count + w * h.Forest_spec.total * s.Forest_spec.low && n.Forest_spec.sum.Forest_spec.low = s.Forest_spec.low * h.Forest_spec.count && n.Forest_spec.weight = z.Forest_spec.weight + w)} =
  Forest_spec.weights_of_def p x y; Forest_spec.with_cell_def z w h

(* {1 A missing number} *)

(* A quantity is missing: without [leave] when one cell with a weight has no number, and always when no cell has both. *)
let (quantity_missing @ total) (leave : bool) (w : {w : Forest_spec.weights | 0Z <= w.Forest_spec.w1 && 0Z <= w.Forest_spec.w2 && 0Z <= w.Forest_spec.w3 && 0Z <= w.Forest_spec.w4}) (h : Forest_spec.held_four) :
    {u : unit | let gap (w : t) (h : Forest_spec.held) : bool = w <> 0Z && h.Forest_spec.count = 0Z in let both (w : t) (h : Forest_spec.held) : bool = w <> 0Z && h.Forest_spec.count <> 0Z in
      (Forest_spec.between_four leave w h === None) === ((not leave && (gap w.Forest_spec.w1 h.Forest_spec.h1 || gap w.Forest_spec.w2 h.Forest_spec.h2 || gap w.Forest_spec.w3 h.Forest_spec.h3 || gap w.Forest_spec.w4 h.Forest_spec.h4))
        || not (both w.Forest_spec.w1 h.Forest_spec.h1 || both w.Forest_spec.w2 h.Forest_spec.h2 || both w.Forest_spec.w3 h.Forest_spec.h3 || both w.Forest_spec.w4 h.Forest_spec.h4))} =
  let y0 = { Forest_spec.sum = { Forest_spec.top = 0Z; low = 1Z }; weight = 0Z; lost = false } in let y1 = Forest_spec.with_cell y0 w.Forest_spec.w1 h.Forest_spec.h1 in let y2 = Forest_spec.with_cell y1 w.Forest_spec.w2 h.Forest_spec.h2 in
  let y3 = Forest_spec.with_cell y2 w.Forest_spec.w3 h.Forest_spec.h3 in Forest_spec.between_four_def leave w h; Forest_spec.with_cell_def y0 w.Forest_spec.w1 h.Forest_spec.h1; Forest_spec.with_cell_def y1 w.Forest_spec.w2 h.Forest_spec.h2;
  Forest_spec.with_cell_def y2 w.Forest_spec.w3 h.Forest_spec.h3; Forest_spec.with_cell_def y3 w.Forest_spec.w4 h.Forest_spec.h4
(* The reasons for a pixel in their order: 3 when one of its eight stored numbers is missing, 4 when no image is of its day, 5 when a quantity is missing, and else 0. It has a number exactly with 0. *)
let (reason_told @ total) (q : question) (day : Forest_spec.held_four list) (some : bool) (trees : tree list) (p : pixel) :
    {u : unit | let gone (v : t option) : bool = (match v with None -> true | Some _ -> false) in let a = Forest_spec.pixel_told q day some trees p in
      a.Forest_spec.why = (if gone p.b1 || gone p.b2 || gone p.b3 || gone p.b4 || gone p.b5 || gone p.b6 || gone p.b7 || gone p.heat then 3Z else if not some then 4Z
        else (match Forest_spec.quantities_at q.leave (Forest_spec.weights_of q.place p.x p.y) day with None -> 5Z | Some _ -> 0Z))
      && gone a.Forest_spec.number === (a.Forest_spec.why <> 0Z)} =
  Forest_spec.pixel_told_def q day some trees p; Forest_spec.bands_of_def p; Forest_spec.without_def 3Z; Forest_spec.without_def 4Z; Forest_spec.without_def 5Z

(* {1 The number} *)

(* The number n is the whole number nearest to the sum of the leaves over the number of the trees, times a / b, and a half goes up. *)
let (mean_told @ total) (q : {q : question | 1Z <= q.scale.b}) (day : Forest_spec.held_four list) (some : bool) (trees : {l : tree list | 1Z <= Node_laws.length l}) (p : pixel) :
    {u : unit | match (Forest_spec.pixel_told q day some trees p).Forest_spec.number with
      | None -> true
      | Some n ->
        (match p, Forest_spec.quantities_at q.leave (Forest_spec.weights_of q.place p.x p.y) day with
          | { b1 = Some v1; b2 = Some v2; b3 = Some v3; b4 = Some v4; b5 = Some v5; b6 = Some v6; b7 = Some v7; heat = Some v8; _ }, Some l ->
            let sum = Forest_spec.over_trees (Forest_spec.nine { Forest_spec.v1; v2; v3; v4; v5; v6; v7; v8 } l) trees 0Z in let over = sum * q.scale.a in let under = Node_laws.length trees * q.scale.b in
            2Z * over - under < 2Z * (n * under) && 2Z * (n * under) <= 2Z * over + under
          | _ -> false)} =
  Forest_spec.pixel_told_def q day some trees p; Forest_spec.bands_of_def p; Forest_spec.without_def 3Z; Forest_spec.without_def 4Z; Forest_spec.without_def 5Z; Node_laws.length_is trees; Forest_laws.denominator (many trees) q.scale.b;
  match Forest_spec.bands_of p, Forest_spec.quantities_at q.leave (Forest_spec.weights_of q.place p.x p.y) day with
  | Some v, Some l -> let over = Forest_spec.over_trees (Forest_spec.nine v l) trees 0Z * q.scale.a in let under = many trees * q.scale.b in Place_laws.nearest_is over under; Plain.is_nearest_def over under (Cell_spec.nearest over under)
  | _ -> ()
(* The trees are those of the first forest with the zone. *)
let (forest_first @ total) (zone : t) (f : forest) (r : forest list) : {u : unit | Forest_spec.trees_for zone [] === None && Forest_spec.trees_for zone (f :: r) === (if f.zone = zone then Some f.trees else Forest_spec.trees_for zone r)} =
  Forest_spec.trees_for_def zone []; Forest_spec.trees_for_def zone (f :: r)

(* {1 The reply} *)

(* A question that is refused has the name of its refusal alone, and a line that is no question 2 alone. *)
let (refused_alone @ total) (q : question) (l : {l : word list | Sheet_spec.reading l === None}) :
    {u : unit | (Range_spec.refusal_of q = 0Z || Question_spec.answer q === [ Some (Range_spec.refusal_of q) ]) && Question_spec.reply l === [ Some 2Z ]} =
  Question_spec.answer_def q; Cell_spec.refuse_def (Range_spec.refusal_of q); Question_spec.reply_def l; Cell_spec.refuse_def 2Z
let (turned @ total) (n : t option) (w : t option) (z : t option) : {u : unit | onto [ z; w; n ] [] === [ n; w; z ]} = let none : t option list = [] in onto_def [ z; w; n ] none; onto_def [ w; n ] [ z ]; onto_def [ n ] [ w; z ]; onto_def none [ n; w; z ]
(* The reply for one pixel: a 0, the number, the reason and the zone, and nothing behind them. Without a zone the reason is 1, and without a forest for the first zone 2. *)
let (pixel_reply @ total) (q : {q : question | Range_spec.refusal_of q = 0Z}) (p : {p : pixel | q.pixels === [ p ]}) :
    {u : unit | Question_spec.answer q === (match q.zones with
      | [] -> [ Some 0Z; None; Some 1Z; None ]
      | zone :: _ ->
        (match Forest_spec.trees_for zone q.forests with
          | None -> [ Some 0Z; None; Some 2Z; Some zone ]
          | Some trees -> let a = Forest_spec.pixel_told q (Forest_spec.day_over q.time q.images (Forest_spec.nothings 17Z)) (Forest_spec.has_day q.time q.images) trees p in [ Some 0Z; a.Forest_spec.number; Some a.Forest_spec.why; Some zone ]))} =
  Question_spec.answer_def q; Forest_spec.figures_def q; let none : t option list = [] in
  match q.zones with
  | [] -> turned None (Some 1Z) None; Forest_spec.each_without_def 1Z None [ p ] none; Forest_spec.each_without_def 1Z None [] (None :: Some 1Z :: None :: none)
  | zone :: _ ->
    let z = Some zone in
    (match Forest_spec.trees_for zone q.forests with
      | None -> turned None (Some 2Z) z; Forest_spec.each_without_def 2Z z [ p ] none; Forest_spec.each_without_def 2Z z [] (z :: Some 2Z :: None :: none)
      | Some trees ->
        let day = Forest_spec.day_over q.time q.images (Forest_spec.nothings 17Z) in let some = Forest_spec.has_day q.time q.images in let a = Forest_spec.pixel_told q day some trees p in let n = a.Forest_spec.number in let w = Some a.Forest_spec.why in
        turned n w z; Forest_spec.over_pixels_def q day some trees zone [ p ] none; Forest_spec.over_pixels_def q day some trees zone [] (z :: w :: n :: none))

(* {1 Which questions are refused} *)

(* The names of the refusals in their order, whatever else the question has or has not: 11 Size, 12 Scene, 13 Time, 14 Weather, 15 Place, 16 Zone, 17 Tree and 18 Scale. *)
let (refused_as @ total) (q : question) :
    {u : unit | let within (low : t) (v : t) (high : t) : bool = low <= v && v <= high in let p = q.place in let far (v : t) : bool = within (-1_000_000_000_000Z) v 1_000_000_000_000Z in
      Range_spec.refusal_of q = (if 100Z < Node_laws.length q.images || 20Z < Node_laws.length q.zones || 20Z < Node_laws.length q.forests then 11Z else if not (Range_spec.scenes_in q.pixels) then 12Z
        else if not (within (-100_000_000_000_000Z) q.time 100_000_000_000_000Z && Range_spec.times_rise (-100_000_000_000_001Z) q.images) then 13Z else if not (Range_spec.weathers_in q.images) then 14Z
        else if not (far p.left && far p.right && far p.below && far p.above && p.left < p.right && p.below < p.above && Range_spec.pixels_inside p q.pixels) then 15Z
        else if not (Range_spec.zones_in q.zones && Range_spec.zones_in (Range_spec.zones_of q.forests)) then 16Z else if not (Range_spec.forests_in q.forests) then 17Z
        else if not (within 1Z q.scale.a 1_000_000_000Z && within 1Z q.scale.b 1_000_000_000Z) then 18Z else 0Z)} =
  let p = q.place in Range_spec.refusal_of_def q; Node_laws.length_is q.images; Node_laws.length_is q.zones; Node_laws.length_is q.forests; Range_spec.time_in_def q.time; Range_spec.in__def (-100_000_000_000_000Z) q.time 100_000_000_000_000Z;
  Range_spec.place_in_def p; Range_spec.far_in_def p.left; Range_spec.far_in_def p.right; Range_spec.far_in_def p.below; Range_spec.far_in_def p.above; Range_spec.in__def (-1_000_000_000_000Z) p.left 1_000_000_000_000Z; Range_spec.in__def (-1_000_000_000_000Z) p.right 1_000_000_000_000Z;
  Range_spec.in__def (-1_000_000_000_000Z) p.below 1_000_000_000_000Z; Range_spec.in__def (-1_000_000_000_000Z) p.above 1_000_000_000_000Z; Range_spec.scale_in_def q.scale; Range_spec.in__def 1Z q.scale.a 1_000_000_000Z; Range_spec.in__def 1Z q.scale.b 1_000_000_000Z
(* The pixels, the images and the zones are looked at one by one, each number of them: a stored number from 0 to 65,535, a time later than the one before it and up to 10^14, a number of the weather from
   -10^18 to 10^18, a pixel in the field, and a zone from 1 to 100 that is not there twice. The zones of the forests are those that stand in front of their trees. *)
let (all_looked_at @ total) (place : place) (p : pixel) (pixels : pixel list) (last : t) (i : image) (images : image list) (v : four) (l : four list) (z : t) (w : t) (zones : t list) (f : forest) (forests : forest list) :
    {u : unit | let within (low : t) (v : t) (high : t) : bool = low <= v && v <= high in let stored (v : t option) : bool = (match v with None -> true | Some v -> within 0Z v 65_535Z) in
      let measured (v : t option) : bool = (match v with None -> true | Some v -> within (-1_000_000_000_000_000_000Z) v 1_000_000_000_000_000_000Z) in
      Range_spec.scenes_in [] && Range_spec.scenes_in (p :: pixels) === (stored p.b1 && stored p.b2 && stored p.b3 && stored p.b4 && stored p.b5 && stored p.b6 && stored p.b7 && stored p.heat && Range_spec.scenes_in pixels)
      && Range_spec.times_rise last [] && Range_spec.times_rise last (i :: images) === (last < i.taken && i.taken <= 100_000_000_000_000Z && Range_spec.times_rise i.taken images)
      && Range_spec.weathers_in [] && Range_spec.weathers_in (i :: images) === (Range_spec.fours_in i.quantities && Range_spec.weathers_in images)
      && Range_spec.fours_in [] && Range_spec.fours_in (v :: l) === (measured v.lower_left && measured v.lower_right && measured v.upper_left && measured v.upper_right && Range_spec.fours_in l)
      && Range_spec.pixels_inside place [] && Range_spec.pixels_inside place (p :: pixels) === (within place.left p.x place.right && within place.below p.y place.above && Range_spec.pixels_inside place pixels)
      && Range_spec.zones_in [] && Range_spec.zones_in (z :: zones) === (within 1Z z 100Z && Range_spec.is_new z zones && Range_spec.zones_in zones)
      && Range_spec.is_new z [] && Range_spec.is_new z (w :: zones) === (z <> w && Range_spec.is_new z zones) && Range_spec.zones_of [] === [] && Range_spec.zones_of (f :: forests) === f.zone :: Range_spec.zones_of forests} =
  let up (v : t option) : {u : unit | Range_spec.stored_in v === (match v with None -> true | Some v -> 0Z <= v && v <= 65_535Z)} = Range_spec.stored_in_def v; Range_spec.in_or_missing_def 0Z v 65_535Z; (match v with None -> () | Some v -> Range_spec.in__def 0Z v 65_535Z) in
  let far (v : t option) : {u : unit | Range_spec.weather_in v === (match v with None -> true | Some v -> -1_000_000_000_000_000_000Z <= v && v <= 1_000_000_000_000_000_000Z)} =
    Range_spec.weather_in_def v; Range_spec.in_or_missing_def (-1_000_000_000_000_000_000Z) v 1_000_000_000_000_000_000Z; (match v with None -> () | Some v -> Range_spec.in__def (-1_000_000_000_000_000_000Z) v 1_000_000_000_000_000_000Z) in
  Range_spec.scenes_in_def []; Range_spec.scenes_in_def (p :: pixels); up p.b1; up p.b2; up p.b3; up p.b4; up p.b5; up p.b6; up p.b7; up p.heat; Range_spec.times_rise_def last []; Range_spec.times_rise_def last (i :: images); Range_spec.weathers_in_def [];
  Range_spec.weathers_in_def (i :: images); Range_spec.fours_in_def []; Range_spec.fours_in_def (v :: l); far v.lower_left; far v.lower_right; far v.upper_left; far v.upper_right; Range_spec.pixels_inside_def place []; Range_spec.pixels_inside_def place (p :: pixels);
  Range_spec.in__def place.left p.x place.right; Range_spec.in__def place.below p.y place.above; Range_spec.zones_in_def []; Range_spec.zones_in_def (z :: zones); Range_spec.in__def 1Z z 100Z; Range_spec.is_new_def z []; Range_spec.is_new_def z (w :: zones);
  Range_spec.zones_of_def []; Range_spec.zones_of_def (f :: forests)

(* {1 The words of a line} *)

(* The words up to the lists, and the four lists in their order, each with its number in front. *)
let (words_are @ total) (s : Sheet_spec.sheet) :
    {u : unit | let w (v : t) = Word (Some v) in
      Sheet_spec.written s === w (if s.Sheet_spec.short then 1Z else 0Z) :: w s.Sheet_spec.sizes.a :: w s.Sheet_spec.sizes.b :: w s.Sheet_spec.at :: w s.Sheet_spec.field.left :: w s.Sheet_spec.field.right :: w s.Sheet_spec.field.below :: w s.Sheet_spec.field.above
        :: w (Node_laws.length s.Sheet_spec.near) :: put_numbers s.Sheet_spec.near (w (Node_laws.length s.Sheet_spec.days) :: put_images s.Sheet_spec.days (
          w (Node_laws.length s.Sheet_spec.stock) :: Sheet_spec.put_forests s.Sheet_spec.stock (w (Node_laws.length s.Sheet_spec.seen) :: put_pixels s.Sheet_spec.seen [])))} =
  Sheet_spec.written_def s; Sheet_spec.put_lists_def s; flag_word_def s.Sheet_spec.short; Node_laws.length_is s.Sheet_spec.near; Node_laws.length_is s.Sheet_spec.days; Node_laws.length_is s.Sheet_spec.stock; Node_laws.length_is s.Sheet_spec.seen
(* A zone; an image, with its time and the quantities one after the other, the first one first, each as lower left, lower right, upper left and upper right; and a pixel. *)
let (list_words @ total) (z : t) (zones : t list) (i : image) (images : image list) (v : four) (r : four list) (p : pixel) (pixels : pixel list) (l : word list) :
    {u : unit | let w (v : t) = Word (Some v) in put_numbers [] l === l && put_numbers (z :: zones) l === w z :: put_numbers zones l
      && put_images [] l === l && put_images (i :: images) l === w i.taken :: put_fours i.quantities (put_images images l)
      && put_fours [] l === l && put_fours (v :: r) l === Word v.lower_left :: Word v.lower_right :: Word v.upper_left :: Word v.upper_right :: put_fours r l
      && put_pixels [] l === l && put_pixels (p :: pixels) l === w p.x :: w p.y :: Word p.b1 :: Word p.b2 :: Word p.b3 :: Word p.b4 :: Word p.b5 :: Word p.b6 :: Word p.b7 :: Word p.heat :: put_pixels pixels l} =
  put_numbers_def [] l; put_numbers_def (z :: zones) l; put_images_def [] l; put_images_def (i :: images) l; put_fours_def [] l; put_fours_def (v :: r) l; put_pixels_def [] l; put_pixels_def (p :: pixels) l
(* A forest is its zone and its trees. A tree is the number of its nodes and the nodes, a leaf 0 and its number, a split 1, the feature, the limit and its two nodes, or -1, the number of characters and the text. *)
let (tree_words @ total) (f : Sheet_spec.given_forest) (forests : Sheet_spec.given_forest list) (g : Sheet_spec.given) (trees : Sheet_spec.given list) (v : tree) (text : Stored_spec.signs) (leaf : t) (s : split) (r : node list) (l : word list) :
    {u : unit | let w (v : t) = Word (Some v) in Sheet_spec.put_forests [] l === l && Sheet_spec.put_forests (f :: forests) l === w f.Sheet_spec.of_zone :: w (Node_laws.length f.Sheet_spec.given) :: Sheet_spec.put_trees f.Sheet_spec.given (Sheet_spec.put_forests forests l)
      && Sheet_spec.put_trees [] l === l && Sheet_spec.put_trees (g :: trees) l === Sheet_spec.put_given g (Sheet_spec.put_trees trees l)
      && Sheet_spec.put_given (Sheet_spec.Listed v) l === w (Node_laws.length v.nodes) :: put_nodes v.nodes l && Sheet_spec.put_given (Sheet_spec.Stored text) l === w (-1Z) :: w (Node_laws.length text) :: Sheet_spec.put_text text l
      && put_nodes [] l === l && put_nodes (Leaf leaf :: r) l === w 0Z :: w leaf :: put_nodes r l && put_nodes (Split s :: r) l === w 1Z :: w s.feature :: w s.limit :: w s.at_most :: w s.beyond :: put_nodes r l} =
  Sheet_spec.put_forests_def [] l; Sheet_spec.put_forests_def (f :: forests) l; Node_laws.length_is f.Sheet_spec.given; Sheet_spec.put_trees_def [] l; Sheet_spec.put_trees_def (g :: trees) l; Sheet_spec.put_given_def (Sheet_spec.Listed v) l;
  Sheet_spec.put_given_def (Sheet_spec.Stored text) l; Node_laws.length_is v.nodes; Node_laws.length_is text; put_nodes_def [] l; put_nodes_def (Leaf leaf :: r) l; put_nodes_def (Split s :: r) l; put_node_def (Leaf leaf) (put_nodes r l); put_node_def (Split s) (put_nodes r l)
