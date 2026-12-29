(* The answer to a question without a search of a whole layer for each watershed and village: each is answered from its own lines, which a tree gives. *)
open Bigint
open Cell_spec
open Rule_spec
open Question_spec
open Tree

(* {1 The cells of one key} *)

type indexed = Without | Kept of index
let[@def] indexed (layer : layer) : indexed = match layer with Absent -> Without | Lines l -> Kept (index l)
(* The lines of one key alone, as a layer. *)
let[@def] few (i : indexed) (key : t) : layer = match i with Without -> Absent | Kept i -> Lines (lines_at i key)
let rec (found_told @ total) (key : t) (j : t) (l : line list) : {u : unit | found key j (those key l) === found key j l} =
  those_def key l; found_def key j l; found_def key j (those key l); match l with [] -> () | _ :: rest -> found_told key j rest
let (cell_told @ total) (layer : layer) (key : t) (j : t) : {u : unit | cell (few (indexed layer) key) key j === cell layer key j} =
  indexed_def layer; few_def (indexed layer) key; cell_def layer key j; cell_def (few (indexed layer) key) key j; match layer with Absent -> () | Lines l -> index_told l key; found_told key j l

(* {1 Two lines for each key}  Many watersheds can have one village, and a village many lines. Its lines are compared once: the first stays, and a second has
   in each of the four fields that a line can have the first value that differs from it, or the same value when none does. So the two have the cells of all. *)

let rec (same_self @ total) (l : t list) : {u : unit | same_list l l} = same_list_def l l; match l with [] -> () | _ :: rest -> same_self rest
let[@def] rec odd_one (v : value) (l : value list) : value = match l with [] -> v | w :: rest -> if same_value v w then odd_one v rest else w
let rec (odd_told @ total) (v : value) (l : value list) : {u : unit | all_same v l === same_value v (odd_one v l)} =
  all_same_def v l; odd_one_def v l; same_value_def v v; match l with [] -> (match v with Entries e -> same_self e | Blank | Num _ -> ()) | _ :: rest -> odd_told v rest
let[@def] differing (key : t) (j : t) (l : line list) : value = match found key j l with [] -> Blank | v :: rest -> odd_one v rest
let[@def] second (key : t) (l : line list) : line = { key; fields = [ differing key 0Z l; differing key 1Z l; differing key 2Z l; differing key 3Z l ]; odd = false }
let[@def] squeeze (key : t) (l : line list) : line list = match l with x :: _ :: _ -> [ x; second key l ] | _ -> l
let[@def] rec all_key (key : t) (l : line list) : bool = match l with [] -> true | x :: rest -> x.key = key && all_key key rest
let rec (those_key @ total) (key : t) (l : line list) : {u : unit | all_key key (those key l)} = those_def key l; all_key_def key (those key l); match l with [] -> () | _ :: rest -> those_key key rest
let (squeeze_key @ total) (key : t) (l : {l : line list | all_key key l}) : {u : unit | all_key key (squeeze key l)} =
  squeeze_def key l; second_def key l; all_key_def key l; all_key_def key (squeeze key l); all_key_def key [ second key l ]; all_key_def key []
let (squeeze_cell @ total) (key : t) (l : {l : line list | all_key key l}) (j : {j : t | 0Z <= j && j < 4Z}) : {u : unit | cell (Lines (squeeze key l)) key j === cell (Lines l) key j} =
  squeeze_def key l; all_key_def key l;
  match l with
  | x :: _ :: _ ->
    let y = second key l in let a = differing key 0Z l in let b = differing key 1Z l in let c = differing key 2Z l in let d = differing key 3Z l in let v = field x.fields j in let w = field y.fields j in
    second_def key l; field_def [ a; b; c; d ] j; field_def [ b; c; d ] (j - 1Z); field_def [ c; d ] (j - 2Z); field_def [ d ] (j - 3Z); differing_def key j l;
    cell_def (Lines l) key j; cell_def (Lines [ x; y ]) key j; found_def key j l; found_def key j [ x; y ]; found_def key j [ y ]; found_def key j [];
    (match found key j l with [] -> () | _ :: rest -> odd_told v rest); all_same_def v [ w ]; all_same_def v []
  | _ -> ()

let[@def] rec keep_all (l : line list) (i : index) : index = match l with [] -> i | x :: rest -> keep x (keep_all rest i)
(* [i] has all lines of the layer. Each key of [l] gets its two lines, or one, when it is met first. *)
let[@def] rec squeezed (i : index) (l : line list) : index =
  match l with [] -> index [] | x :: rest -> let r = squeezed i rest in if member r x.key then r else keep_all (squeeze x.key (lines_at i x.key)) r
let rec (keep_all_told @ total) (k : t) (l : {l : line list | all_key k l}) (i : index) (key : t) :
    {u : unit | if key = k then (match lines_at i key with [] -> lines_at (keep_all l i) key === l | _ -> true) else lines_at (keep_all l i) key === lines_at i key} =
  all_key_def k l; keep_all_def l i; match l with [] -> () | x :: rest -> keep_all_told k rest i key; keep_told x (keep_all rest i) key
let rec (squeezed_told @ total) (all : line list) (l : line list) (key : t) :
    {u : unit | lines_at (squeezed (index all) l) key === (match those key l with [] -> [] | _ -> squeeze key (those key all))} =
  squeezed_def (index all) l; those_def key l;
  match l with
  | [] -> index_told [] key
  | x :: rest ->
    let k = x.key in let r = squeezed (index all) rest in
    squeezed_told all rest key; squeezed_told all rest k; member_is r k; index_told all k; those_key k all; squeeze_key k (those k all); keep_all_told k (squeeze k (those k all)) r key
let[@def] compact (layer : layer) : indexed = match layer with Absent -> Without | Lines l -> Kept (squeezed (index l) l)
let (compact_told @ total) (layer : layer) (key : t) (j : {j : t | 0Z <= j && j < 4Z}) : {u : unit | cell (few (compact layer) key) key j === cell layer key j} =
  compact_def layer; few_def (compact layer) key; cell_told layer key j; indexed_def layer; few_def (indexed layer) key;
  match layer with Absent -> () | Lines l -> squeezed_told l l key; index_told l key; those_key key l; squeeze_cell key (those key l) j; squeeze_def key []

(* {1 Section 3} *)

let rec (of_villages_quick @ total) (what : t) (of_ : t) (layer : layer @ ghost) (i : {i : indexed | i === compact layer}) (l : t list) : {r : figure list | r === of_villages what of_ layer l} =
  ghost_ (of_villages_def what of_ layer l);
  match l with
  | [] -> []
  | v :: rest ->
    let own = few i v in
    ghost_ (of_village_def what of_ layer v; of_village_def what of_ own v; compact_told layer v 0Z; compact_told layer v 1Z; compact_told layer v 2Z; compact_told layer v 3Z);
    let f = of_village what of_ own v in f :: of_villages_quick what of_ (ghost_ layer) i rest
let rec (watersheds_quick @ total) (of_ : t) (over : t) (gaps : t) (lists : layer @ ghost) (distances : layer @ ghost) (animals : layer @ ghost) (people : layer @ ghost)
    (i : {i : indexed | i === compact lists}) (d : {i : indexed | i === compact distances}) (a : {i : indexed | i === compact animals}) (p : {i : indexed | i === compact people}) (asked : t list) :
    {r : t list | r === watersheds of_ over gaps lists distances animals people asked} =
  ghost_ (watersheds_def of_ over gaps lists distances animals people asked);
  match asked with
  | [] -> []
  | w :: rest ->
    let list = cell (few i w) w 0Z in
    let more = watersheds_quick of_ over gaps (ghost_ lists) (ghost_ distances) (ghost_ animals) (ghost_ people) i d a p rest in
    ghost_ (compact_told lists w 0Z; watershed_def of_ over gaps list distances animals people more);
    let l = villages (entries list) in
    over_villages over gaps list (of_villages_quick 1Z of_ (ghost_ distances) d l)
      (over_villages over gaps list (of_villages_quick 2Z of_ (ghost_ distances) d l)
        (over_villages over gaps list (of_villages_quick 3Z of_ (ghost_ animals) a l) (over_villages over gaps list (of_villages_quick 4Z of_ (ghost_ people) p l) more)))

(* {1 Section 4} *)

let rec (key_told @ total) (l : line list) (key : t) : {u : unit | with_key l key = how_many (those key l)} =
  with_key_def l key; those_def key l; one_if_def true; one_if_def false; how_many_def (those key l); match l with [] -> () | _ :: rest -> key_told rest key
let rec (flags_quick @ total) (there : bool) (l : line list @ ghost) (i : {i : index | i === index l}) (v : t) (w : t) (rest : t list) : {r : t list | r === flags there l v w rest} =
  ghost_ (flags_def there l v w rest);
  if w < v then rest
  else begin
    let n = how_many (lines_at i v) in ghost_ (index_told l v; key_told l v);
    let more = flags_quick there (ghost_ l) i (v + 1Z) w rest in put (feature there (one_if (1Z <= n))) (put (feature there n) more) end
[@@decreases if w < v then 0Z else w - v + 1Z]
(* The lines once more, with the sector as the key. *)
let[@def] rec by_sector (l : line list) : line list =
  match l with [] -> [] | x :: rest -> (match field x.fields 1Z with Num s -> { key = s; fields = []; odd = false } :: by_sector rest | _ -> by_sector rest)
let rec (sector_told @ total) (l : line list) (s : t) : {u : unit | with_sector l (Num s) = how_many (those s (by_sector l))} =
  with_sector_def l (Num s); by_sector_def l; those_def s (by_sector l); one_if_def true; one_if_def false; how_many_def (those s (by_sector l));
  match l with [] -> () | x :: rest -> same_value_def (field x.fields 1Z) (Num s); sector_told rest s
let rec (sectors_quick @ total) (there : bool) (l : line list) (i : {i : index | i === index (by_sector l)}) (v : t) (s : t) : {r : t list | r === sectors there l v s} =
  ghost_ (sectors_def there l v s);
  if s < v then put (feature there (with_sector l Blank)) []
  else begin
    ghost_ (index_told (by_sector l) v; sector_told l v);
    let n = how_many (lines_at i v) in let more = sectors_quick there l i (v + 1Z) s in put (feature there n) more end
[@@decreases if s < v then 0Z else s - v + 1Z]
let (features_quick @ total) (w : t) (s : t) (layer : layer) : {r : t list | r === features w s layer} =
  ghost_ (features_def w s layer);
  let l = (match layer with Absent -> [] | Lines l -> full l) in let there = is_there layer in let here = inside w l in
  flags_quick there (ghost_ l) (index l) 1Z w (sectors_quick there here (index (by_sector here)) 1Z s)

(* {1 Section 5} *)

let rec (spots_quick @ total) (heights : layer @ ghost) (areas : layer @ ghost) (h : {i : indexed | i === compact heights}) (a : {i : indexed | i === compact areas}) (v : t) (w : t) : {r : spot list | r === spots heights areas v w} =
  ghost_ (spots_def heights areas v w);
  if w < v then []
  else begin
    ghost_ (spot_def heights areas v; spot_def (few h v) (few a v) v; compact_told heights v 0Z; compact_told heights v 1Z; compact_told heights v 2Z; compact_told areas v 0Z);
    let x = spot (few h v) (few a v) v in x :: spots_quick (ghost_ heights) (ghost_ areas) h a (v + 1Z) w end
[@@decreases if w < v then 0Z else w - v + 1Z]

(* {1 Section 6} *)

(* A set of numbers. *)
let[@def] rec as_lines (l : t list) : line list = match l with [] -> [] | v :: rest -> { key = v; fields = []; odd = false } :: as_lines rest
let rec (those_in @ total) (l : t list) (v : t) : {u : unit | is_in v l === (match those v (as_lines l) with [] -> false | _ -> true)} =
  as_lines_def l; is_in_def v l; those_def v (as_lines l); match l with [] -> () | _ :: rest -> those_in rest v
let (member_told @ total) (l : t list) (v : t) : {u : unit | member (index (as_lines l)) v === is_in v l} = member_is (index (as_lines l)) v; index_told (as_lines l) v; those_in l v

let rec (ours_quick @ total) (ours : t list @ ghost) (i : {i : index | i === index (as_lines ours)}) (l : pair list) : {r : pair list | r === ours_of ours l} =
  ghost_ (ours_of_def ours l);
  match l with [] -> [] | p :: rest -> ghost_ (member_told ours p.village); if member i p.village then p :: ours_quick (ghost_ ours) i rest else ours_quick (ghost_ ours) i rest
let rec (added_quick @ total) (ours : t list @ ghost) (gps : t list @ ghost) (i : {i : index | i === index (as_lines ours)}) (g : {i : index | i === index (as_lines gps)}) (l : pair list) : {r : pair list | r === added ours gps l} =
  ghost_ (added_def ours gps l);
  match l with
  | [] -> []
  | p :: rest -> ghost_ (member_told ours p.village; member_told gps p.gp); let more = added_quick (ghost_ ours) (ghost_ gps) i g rest in if not (member i p.village) && member g p.gp then p :: more else more
let rec (left_quick @ total) (covered : t list @ ghost) (i : {i : index | i === index (as_lines covered)}) (l : t list) : {r : pair list | r === left_out covered l} =
  ghost_ (left_out_def covered l);
  match l with [] -> [] | v :: rest -> ghost_ (member_told covered v); let more = left_quick (ghost_ covered) i rest in if member i v then more else { village = v; gp = m () } :: more

let[@def] rec pair_lines (l : pair list) : line list = match l with [] -> [] | p :: rest -> { key = p.village; fields = [ Num p.gp ]; odd = false } :: pair_lines rest
let[@def] rec first_fields (l : line list) : t list = match l with [] -> [] | x :: rest -> (match x.fields with [ Num g ] -> g :: first_fields rest | _ -> first_fields rest)
let rec (gps_told @ total) (v : t) (l : pair list) : {u : unit | gps_of v l === first_fields (those v (pair_lines l))} =
  gps_of_def v l; pair_lines_def l; those_def v (pair_lines l); first_fields_def (those v (pair_lines l)); match l with [] -> () | _ :: rest -> gps_told v rest
type counted = { n : t; set : index }
let rec (two_quick @ total) (l : pair list @ ghost) (i : {i : index | i === index (pair_lines l)}) (ours : t list) : {r : counted | r.n = with_two l ours && r.set === index (as_lines ours)} =
  ghost_ (with_two_def l ours; as_lines_def ours; index_def (as_lines ours));
  match ours with
  | [] -> { n = 0Z; set = index [] }
  | v :: rest ->
    let r = two_quick (ghost_ l) i rest in ghost_ (member_told rest v; index_told (pair_lines l) v; gps_told v l);
    { n = one_if (not (member r.set v) && has_two (first_fields (lines_at i v))) + r.n; set = keep { key = v; fields = []; odd = false } r.set }

let (panchayats_quick @ total) (list : t list) (source : line list) : {r : t list | r === panchayats list source} =
  let ours = numbered list in let l = pairs source in let set = index (as_lines ours) in
  let one = ours_quick (ghost_ ours) set l in let gps = gps_in one in let covered = villages_in one in
  ghost_ (panchayats_def list source; all_rows_def ours l);
  let two = two_quick (ghost_ one) (index (pair_lines one)) ours in
  let all = rows 1Z one (rows 2Z (added_quick (ghost_ ours) (ghost_ gps) set (index (as_lines gps)) l) (rows 3Z (left_quick (ghost_ covered) (index (as_lines covered)) ours) [])) in
  unnumbered list :: two.n :: told (Sort.quick all)

(* {1 The answer} *)

let (quick_answer @ total) (q : question) : {r : t list | r === answer q} =
  ghost_ (answer_def q);
  match q with
  | Villages v ->
    watersheds_quick v.of_ v.over v.gaps (ghost_ v.lists) (ghost_ v.distances) (ghost_ v.animals) (ghost_ v.people) (compact v.lists) (compact v.distances) (compact v.animals) (compact v.people) v.asked
  | Features f -> features_quick f.w f.s f.layer
  | Heights h -> relief_and_height h.gaps h.weigh (spots_quick (ghost_ h.heights) (ghost_ h.areas) (compact h.heights) (compact h.areas) 1Z h.w)
  | Panchayats p -> panchayats_quick p.ours p.source
let (quick_reply @ total) (l : word list) : {r : t list | r === reply l} =
  ghost_ (reply_def l);
  match read l with None -> [ 2Z ] | Some q -> let why = refusal q in if why <> 0Z then [ why ] else 0Z :: quick_answer q
