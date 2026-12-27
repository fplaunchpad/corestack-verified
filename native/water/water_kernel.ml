(* The code that ships. The pixels are sorted into bodies once, and every total of a body is
   taken from its own pixels. [answer_of] gives exactly [Water_valid.answer]. *)
open Values
open Water_groups
open Water_spec
open Water_valid

(* {1 The pixels of each body} *)

(* [group x.body b (down n)] are the pixels of body [b] among the first [n], the last one first. *)

let[@def] rec sum_list (n : int) (x : pixels) (h : place) (t : total) (l : int list) : number =
  match l with
  | [] -> 0Z
  | p :: later ->
    Bigint.add (sum_list n x h t later) (if lies x h p && counts n x t p then Bigint.of_int (item x.ground p) else 0Z)

let[@def] rec some_list (n : int) (x : pixels) (q : question) (l : int list) =
  match l with
  | [] -> false
  | p :: later -> holds n x q p || some_list n x q later

type count = {k : int | 0 <= k}

let rec (sum_group @ total) (n : int) (x : pixels) (b : int) (h : place) (t : total) (k : count) :
    {u : unit | sum_list n x h t (group x.body b (down k)) === sum n x b h t k} =
  down_def k; group_def x.body b (down k); sum_list_def n x h t (group x.body b (down k)); sum_def n x b h t k;
  if k = 0 then () else sum_group n x b h t (k - 1)
[@@decreases let k : int = k in k]

let rec (some_group @ total) (n : int) (x : pixels) (b : int) (q : question) (k : count) :
    {u : unit | some_list n x q (group x.body b (down k)) = some n x b q k} =
  down_def k; group_def x.body b (down k); some_list_def n x q (group x.body b (down k)); some_def n x b q k;
  if k = 0 then () else some_group n x b q (k - 1)
[@@decreases let k : int = k in k]

(* {1 The areas of the bodies} *)

(* What the code keeps for a body: its pixels, or nothing for a layer. *)
let[@def] piece (i : input) (b : int) : int list =
  match i.source with Pixels x -> group x.body b (down (size x)) | Layer _ -> []

(* For the bodies [b] and later. *)
let[@def] rec pieces (i : input) (b : int) : int list list =
  if b <= Iarray.length i.lists then piece i b :: pieces i (b + 1) else []
[@@decreases let b : int = b in let n : int = Iarray.length i.lists in if b <= n then Bigint.sub (Bigint.of_int (n + 1)) (Bigint.of_int b) else 0Z]

type natural = {b : int | 0 <= b}

let rec (pieces_are_groups @ total) (i : input) (x : {x : pixels | i.source === Pixels x})
    (b : {b : int | 0 <= b && b <= Iarray.length i.lists + 1}) :
    {u : unit | groups x.body b (Iarray.length i.lists + 1) (down (size x)) [] === pieces i b} =
  groups_def x.body b (Iarray.length i.lists + 1) (down (size x)) []; pieces_def i b; piece_def i b;
  if b <= Iarray.length i.lists then pieces_are_groups i x (b + 1) else ()
[@@decreases let b : int = b in Iarray.length i.lists + 1 - b]

let rec (no_pieces @ total) (i : {i : input | match i.source with Pixels _ -> false | Layer _ -> true})
    (b : natural) : {l : int list list | l === pieces i b} =
  ghost_ (pieces_def i b; piece_def i b);
  if b <= Iarray.length i.lists then [] :: no_pieces i (b + 1) else []
[@@decreases let b : int = b in let n : int = Iarray.length i.lists in if b <= n then n + 1 - b else 0]

let (pieces_of @ total) (i : {i : input | Iarray.length i.lists < 1_000_000_000_000_000_000}) :
    {l : int list list | l === pieces i 1} =
  match i.source with
  | Pixels x ->
    ghost_ (pieces_are_groups i x 1);
    sort x.body 1 (Iarray.length i.lists + 1) (down (size x)) []
  | Layer _ -> no_pieces i 1

let (some_of @ total) (i : input) (x : {x : pixels | i.source === Pixels x}) (b : int)
    (g : {g : int list | g === piece i b}) (q : question) : {r : bool | r = some i.years x b q (size x)} =
  ghost_ (piece_def i b; size_def x; some_group i.years x b q (size x));
  some_list i.years x q g

let (total_of @ total) (i : input) (b : int) (g : {g : int list | g === piece i b}) (t : total) :
    {v : number | v === body_total i b t} =
  ghost_ (body_total_def i b t);
  match i.source with
  | Layer l -> layer_total i.years l b t
  | Pixels x ->
    ghost_ (pixel_total_def i x b t; missing_def i x b t; piece_def i b; size_def x;
            sum_group i.years x b Everywhere t (size x));
    let gone = match t with
      | Area (_, y) -> if i.gaps = 0 then not (some_of i x b g (Seen y)) else some_of i x b g (Unseen y)
      | Extent -> not (some_of i x b g Ever_seen) in
    if gone then (-1Z) else sum_list i.years x Everywhere t g

let rec (years_of @ total) (i : input) (b : int) (g : {g : int list | g === piece i b}) (y : natural) :
    {l : seasons list | l === body_years i b y} =
  ghost_ (body_years_def i b y);
  if y < i.years then
    let kharif = total_of i b g (Area (Kharif, y)) in
    let rabi = total_of i b g (Area (Rabi, y)) in
    let zaid = total_of i b g (Area (Zaid, y)) in
    { kharif; rabi; zaid } :: years_of i b g (y + 1)
  else []
[@@decreases let y : int = y in let n : int = i.years in if y < n then n - y else 0]

let rec (bodies_of @ total) (i : input) (b : natural) (gs : {l : int list list | l === pieces i b}) :
    {l : areas list | l === all_bodies i b} =
  ghost_ (all_bodies_def i b; pieces_def i b; body_areas_def i b);
  match gs with
  | [] -> []
  | g :: later ->
    let each = years_of i b g 0 in
    let extent = total_of i b g Extent in
    { each; extent } :: bodies_of i (b + 1) later

(* {1 The areas of the watersheds} *)

let (has_part_of @ total) (i : input) (b : int) (g : {g : int list | g === piece i b}) (w : int) :
    {r : bool | r = has_part i b w} =
  ghost_ (has_part_def i b w);
  (match list_of i b with None -> false | Some l -> listed l w (Iarray.length l))
  || (match i.source with Pixels x -> i.split = 1 && some_of i x b g (Lies w) | Layer _ -> false)

let (part_of @ total) (i : input) (b : int) (g : {g : int list | g === piece i b}) (w : int) (t : total)
    (v : number) : {r : number | r === part i b w t v} =
  ghost_ (part_def i b w t v);
  match i.source with
  | Pixels x when i.split = 1 ->
    ghost_ (piece_def i b; size_def x; sum_group i.years x b (Held w) t (size x));
    sum_list i.years x (Held w) t g
  | _ -> (match list_of i b with None -> 0Z | Some l -> equal_parts l v w (Iarray.length l))

(* The three questions of step 7 in one pass over the bodies. *)
type step = { some_part : bool; some_gone : bool; parts : number }

let rec (pass @ total) (i : input) (w : int) (t : total) (b : natural)
    (gs : {l : int list list | l === pieces i b}) (l : {l : areas list | l === all_bodies i b}) :
    {s : step | s.some_part = any_part i w l b && s.some_gone = any_missing i w t l b
      && s.parts === add_parts i w t l b} =
  ghost_ (all_bodies_def i b; pieces_def i b; any_part_def i w l b; any_missing_def i w t l b;
          add_parts_def i w t l b);
  match gs, l with
  | g :: gs, a :: later ->
    let s = pass i w t (b + 1) gs later in
    if has_part_of i b g w then
      let v = look a t in
      let p = part_of i b g w t v in
      { some_part = true; some_gone = gone v || s.some_gone; parts = Bigint.add p s.parts }
    else s
  | _ -> { some_part = false; some_gone = false; parts = 0Z }

type sorted = {i : input | Iarray.length i.lists < 1_000_000_000_000_000_000}

let (shed_total_of @ total) (i : input) (gs : {l : int list list | l === pieces i 1})
    (l : {l : areas list | l === all_bodies i 1}) (w : int) (t : total) :
    {v : number | v === shed_total i l w t} =
  ghost_ (shed_total_def i l w t);
  let s = pass i w t 1 gs l in
  if s.some_gone then (-1Z) else if w = 0 || i.bare = 1 || s.some_part then s.parts else (-1Z)

let rec (shed_years_of @ total) (i : input) (gs : {l : int list list | l === pieces i 1})
    (l : {l : areas list | l === all_bodies i 1}) (w : int) (y : natural) :
    {r : seasons list | r === shed_years i l w y} =
  ghost_ (shed_years_def i l w y);
  if y < i.years then
    let kharif = shed_total_of i gs l w (Area (Kharif, y)) in
    let rabi = shed_total_of i gs l w (Area (Rabi, y)) in
    let zaid = shed_total_of i gs l w (Area (Zaid, y)) in
    { kharif; rabi; zaid } :: shed_years_of i gs l w (y + 1)
  else []
[@@decreases let y : int = y in let n : int = i.years in if y < n then n - y else 0]

let (shed_areas_of @ total) (i : input) (gs : {l : int list list | l === pieces i 1})
    (l : {l : areas list | l === all_bodies i 1}) (w : int) : {a : areas | a === shed_areas i l w} =
  ghost_ (shed_areas_def i l w);
  let each = shed_years_of i gs l w 0 in
  let extent = shed_total_of i gs l w Extent in
  { each; extent }

let rec (sheds_of @ total) (i : input) (gs : {l : int list list | l === pieces i 1})
    (l : {l : areas list | l === all_bodies i 1}) (w : natural) :
    {r : shed_result list | r === shed_results i l w} =
  ghost_ (shed_results_def i l w);
  if w < i.watersheds then
    let a = shed_areas_of i gs l (w + 1) in
    shed_result i (w + 1) a :: sheds_of i gs l (w + 1)
  else []
[@@decreases let w : int = w in let n : int = i.watersheds in if w < n then n - w else 0]

(* {1 The whole calculation} *)

let rec (all_have_pixels_of @ total) (i : input) (x : {x : pixels | i.source === Pixels x}) (b : natural)
    (gs : {l : int list list | l === pieces i b}) : {r : bool | r = all_have_pixels i x b} =
  ghost_ (all_have_pixels_def i x b; pieces_def i b);
  match gs with
  | [] -> true
  | g :: later -> some_of i x b g Exists && all_have_pixels_of i x (b + 1) later

let (results_of @ total) (i : input) (gs : {l : int list list | l === pieces i 1}) : {r : results | r === results i} =
  ghost_ (results_def i);
  let l = bodies_of i 1 gs in
  let sheds = sheds_of i gs l 0 in
  let left_over = shed_areas_of i gs l 0 in
  { bodies = body_results l; sheds; left_over }

(* The answer of the rule: refused, or all results of section 6. *)
let (answer_of @ total) (i : sorted) : {a : answer | a === answer i} =
  ghost_ (answer_def i; accepted_def i);
  if good_common i then
    match i.source with
    | Pixels x ->
      if good_pixels i x then
        let gs = pieces_of i in
        if all_have_pixels_of i x 1 gs then Accepted (results_of i gs) else Refused
      else Refused
    | Layer l -> if good_layer i l then Accepted (results_of i (pieces_of i)) else Refused
  else Refused
