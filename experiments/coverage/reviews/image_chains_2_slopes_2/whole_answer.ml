(* What a line gets as its answer, in plain numbers, for the words of a question that are written out. These speak of [Question_spec.reply], which is what the program gives. *)
open Bigint
let[@def] off (low : t) (v : t option) (high : t) : bool = match v with Some v -> v < low || high < v | None -> false
(* The first name that a cell is refused by, or 0. *)
let[@def] fault (own : t option) (west : t option) (east : t option) (south : t option) (north : t option) (per : t) (edge : t) (row : t) (degree : t) (top : t) (under : t) : t =
  if off (-1_000Z) own 10_000Z || off (-1_000Z) west 10_000Z || off (-1_000Z) east 10_000Z || off (-1_000Z) south 10_000Z || off (-1_000Z) north 10_000Z then 31Z
  else if per < 1Z || 1_000_000Z < per || degree < 1Z || 112_000_000Z < degree then 33Z
  else if edge < -59Z || 60Z < edge || row < 0Z || (edge + 60Z) * per <= row then 32Z
  else if top < 1Z || 1_000_000_000Z < top || under < 1Z || 1_000_000_000Z < under then 34Z
  else 0Z
(* 1, 0 or M, and why it is M. [decided] is what Lean speaks of. *)
let[@def] slope_said (own : t option) (west : t option) (east : t option) (south : t option) (north : t option) (per : t) (edge : t) (row : t) (degree : t) (top : t) (under : t) : t option * t =
  match own, west, east, south, north with
  | Some _, Some west, Some east, Some south, Some north -> let d = Cosine_spec.decided (2Z * per * edge - (2Z * row + 1Z)) (2Z * per) (east - west) (north - south) per degree top under in if d = 2Z then (None, 5Z) else (Some d, 0Z)
  | _ -> (None, 1Z)
let (fault_is @ total) (own : t option) (west : t option) (east : t option) (south : t option) (north : t option) (per : t) (edge : t) (row : t) (degree : t) (top : t) (under : t) :
    {u : unit | Slope_spec.cell_refusal { Slope_spec.own; west; east; south; north; per; edge; row; degree; top; under } = fault own west east south north per edge row degree top under} =
  let c = { Slope_spec.own; west; east; south; north; per; edge; row; degree; top; under } in Slope_spec.cell_refusal_def c; fault_def own west east south north per edge row degree top under;
  let (height @ total) (v : t option) : {u : unit | Slope_spec.is_height v === not (off (-1_000Z) v 10_000Z)} = Slope_spec.is_height_def v; Row_spec.is_between_def (-1_000Z) 10_000Z v; off_def (-1_000Z) v 10_000Z; (match v with Some v -> Window_spec.from_to_def (-1_000Z) v 10_000Z | None -> ()) in
  height own; height west; height east; height south; height north; Window_spec.from_to_def 1Z per 1_000_000Z; Window_spec.from_to_def 1Z degree 112_000_000Z; Window_spec.from_to_def (-59Z) edge 60Z; Window_spec.from_to_def 0Z row ((edge + 60Z) * per - 1Z);
  Window_spec.from_to_def 1Z top 1_000_000_000Z; Window_spec.from_to_def 1Z under 1_000_000_000Z
let (slope_is @ total) (own : t option) (west : t option) (east : t option) (south : t option) (north : t option) (per : t) (edge : t) (row : t) (degree : t) (top : t) (under : t) :
    {u : unit | let s = Slope_spec.steep_of { Slope_spec.own; west; east; south; north; per; edge; row; degree; top; under } in let (v, why) = slope_said own west east south north per edge row degree top under in s.Slope_spec.steep_is === v && s.Slope_spec.why = why} =
  let c = { Slope_spec.own; west; east; south; north; per; edge; row; degree; top; under } in Slope_spec.steep_of_def c; Slope_spec.from_equator_def c; Slope_spec.per_half_def c; slope_said_def own west east south north per edge row degree top under
(* The words of a cell behind the first word of a line. *)
let[@def] cell_words (own : t option) (west : t option) (east : t option) (south : t option) (north : t option) (per : t) (edge : t) (row : t) (degree : t) (top : t) (under : t) (more : Word_spec.word list) : Word_spec.word list =
  Word_spec.Word own :: Word_spec.Word west :: Word_spec.Word east :: Word_spec.Word south :: Word_spec.Word north :: Word_spec.Word (Some per) :: Word_spec.Word (Some edge) :: Word_spec.Word (Some row) :: Word_spec.Word (Some degree) :: Word_spec.Word (Some top) :: Word_spec.Word (Some under) :: more
let (past_cell @ total) (k : t) (own : t option) (west : t option) (east : t option) (south : t option) (north : t option) (per : t) (edge : t) (row : t) (degree : t) (top : t) (under : t) (more : Word_spec.word list) :
    {u : unit | let l = Word_spec.Word (Some k) :: cell_words own west east south north per edge row degree top under more in Row_spec.past 12Z l === more && Slope_spec.cell_in l === Some { Slope_spec.own; west; east; south; north; per; edge; row; degree; top; under }} =
  cell_words_def own west east south north per edge row degree top under more;
  let l11 = Word_spec.Word (Some under) :: more in let l10 = Word_spec.Word (Some top) :: l11 in let l9 = Word_spec.Word (Some degree) :: l10 in let l8 = Word_spec.Word (Some row) :: l9 in let l7 = Word_spec.Word (Some edge) :: l8 in let l6 = Word_spec.Word (Some per) :: l7 in let l5 = Word_spec.Word north :: l6 in let l4 = Word_spec.Word south :: l5 in let l3 = Word_spec.Word east :: l4 in
  let l2 = Word_spec.Word west :: l3 in let l1 = Word_spec.Word own :: l2 in let l = Word_spec.Word (Some k) :: l1 in Slope_spec.cell_in_def l;
  Row_spec.past_def 12Z l; Row_spec.past_def 11Z l1; Row_spec.past_def 10Z l2; Row_spec.past_def 9Z l3; Row_spec.past_def 8Z l4; Row_spec.past_def 7Z l5; Row_spec.past_def 6Z l6; Row_spec.past_def 5Z l7; Row_spec.past_def 4Z l8; Row_spec.past_def 3Z l9; Row_spec.past_def 2Z l10; Row_spec.past_def 1Z l11; Row_spec.past_def 0Z more

(* A question of a slope: refused by the first name that holds, and by nothing else, and else the 0, the slope and why it is missing. *)
let (whole_slope @ total) (own : t option) (west : t option) (east : t option) (south : t option) (north : t option) (per : t) (edge : t) (row : t) (degree : t) (top : t) (under : t) :
    {u : unit | Question_spec.reply (Word_spec.Word (Some 1Z) :: cell_words own west east south north per edge row degree top under [])
      === (let f = fault own west east south north per edge row degree top under in if f <> 0Z then [ Some f ] else let (v, why) = slope_said own west east south north per edge row degree top under in [ Some 0Z; v; Some why ])} =
  let l = Word_spec.Word (Some 1Z) :: cell_words own west east south north per edge row degree top under [] in past_cell 1Z own west east south north per edge row degree top under [];
  Question_spec.reply_def l; Slope_spec.steep_reply_def l; fault_is own west east south north per edge row degree top under; slope_is own west east south north per edge row degree top under; Cell_spec.refuse_def (fault own west east south north per edge row degree top under)

(* The words of the images of Sentinel-2. *)
let[@def] rec image_words (l : Image_spec.scene list) : Word_spec.word list =
  match l with [] -> [] | x :: r -> Word_spec.Word (Some x.Image_spec.at_) :: Word_spec.Word x.Image_spec.share :: Word_spec.Word x.Image_spec.marks :: Word_spec.Word x.Image_spec.b3 :: Word_spec.Word x.Image_spec.b4 :: Word_spec.Word x.Image_spec.b8 :: image_words r
let[@def] rec many (l : Image_spec.scene list) : t = match l with [] -> 0Z | _ :: r -> many r + 1Z
let[@def] rec odd_time (l : Image_spec.scene list) : bool = match l with [] -> false | x :: r -> x.Image_spec.at_ < 0Z || 10_000_000_000_000Z < x.Image_spec.at_ || odd_time r
let[@def] rec odd_value (l : Image_spec.scene list) : bool =
  match l with [] -> false | x :: r -> off 0Z x.Image_spec.share 100_000_000Z || off 0Z x.Image_spec.marks 65_535Z || off (-1_000_000_000Z) x.Image_spec.b3 1_000_000_000Z || off (-1_000_000_000Z) x.Image_spec.b4 1_000_000_000Z || off (-1_000_000_000Z) x.Image_spec.b8 1_000_000_000Z || odd_value r
let[@def] label_fault (start : t option) (y : t) (zone : t) (cloud : t) (l : Image_spec.scene list) : t =
  if off 0Z start 255Z then 27Z else if y < 1_970Z || 2_199Z < y then 30Z else if zone < -720Z || 840Z < zone then 12Z else if 10_000Z < many l then 13Z else if odd_time l then 14Z else if cloud < 0Z || 100_000_000Z < cloud || odd_value l then 15Z else 0Z
let rec (images_told @ total) (l : Image_spec.scene list) :
    {u : unit | let w = image_words l in let n = many l in 0Z <= n && Cell_spec.words w = 6Z * n && Image_spec.up_to (6Z * n) w === w && Row_spec.past (6Z * n) w === [] && Image_spec.are_scenes w && Image_spec.scenes_of w === l && Image_spec.scene_times l === not (odd_time l) && Image_spec.scene_values l === not (odd_value l)} =
  image_words_def l; many_def l; odd_time_def l; odd_value_def l; Image_spec.scene_times_def l; Image_spec.scene_values_def l; let w = image_words l in Image_spec.are_scenes_def w; Image_spec.scenes_of_def w; Cell_spec.words_def w;
  match l with
  | [] -> Image_spec.up_to_def 0Z w; Row_spec.past_def 0Z w
  | x :: r ->
    images_told r; let k = 6Z * many l in let l6 = image_words r in let l5 = Word_spec.Word x.Image_spec.b8 :: l6 in let l4 = Word_spec.Word x.Image_spec.b4 :: l5 in let l3 = Word_spec.Word x.Image_spec.b3 :: l4 in let l2 = Word_spec.Word x.Image_spec.marks :: l3 in let l1 = Word_spec.Word x.Image_spec.share :: l2 in
    Cell_spec.words_def l1; Cell_spec.words_def l2; Cell_spec.words_def l3; Cell_spec.words_def l4; Cell_spec.words_def l5;
    Image_spec.up_to_def k w; Image_spec.up_to_def (k - 1Z) l1; Image_spec.up_to_def (k - 2Z) l2; Image_spec.up_to_def (k - 3Z) l3; Image_spec.up_to_def (k - 4Z) l4; Image_spec.up_to_def (k - 5Z) l5;
    Row_spec.past_def k w; Row_spec.past_def (k - 1Z) l1; Row_spec.past_def (k - 2Z) l2; Row_spec.past_def (k - 3Z) l3; Row_spec.past_def (k - 4Z) l4; Row_spec.past_def (k - 5Z) l5;
    let (between @ total) (low : t) (v : t option) (high : t) : {u : unit | Row_spec.is_between low high v === not (off low v high)} = Row_spec.is_between_def low high v; off_def low v high; (match v with Some v -> Window_spec.from_to_def low v high | None -> ()) in
    Window_spec.is_time_def x.Image_spec.at_; Window_spec.from_to_def 0Z x.Image_spec.at_ 10_000_000_000_000Z; Image_spec.is_share_def x.Image_spec.share; Image_spec.is_quality_def x.Image_spec.marks; Image_spec.is_band_def x.Image_spec.b3; Image_spec.is_band_def x.Image_spec.b4; Image_spec.is_band_def x.Image_spec.b8;
    between 0Z x.Image_spec.share 100_000_000Z; between 0Z x.Image_spec.marks 65_535Z; between (-1_000_000_000Z) x.Image_spec.b3 1_000_000_000Z; between (-1_000_000_000Z) x.Image_spec.b4 1_000_000_000Z; between (-1_000_000_000Z) x.Image_spec.b8 1_000_000_000Z

(* The index of an image, or M: when the image is not of the year from 1 July of [y] to 29 June, both ends in the zone, when its share of clouds is not below [cloud], when the bit 1,024 or 2,048 of QA60 is
   set, or when a band is missing or below 0. A year begins 365 days after the one before, and one more behind each 29 February. *)
let[@def] july_first (y : t) : t = 365Z * (y - 1_970Z) + (y / 4Z - y / 100Z + y / 400Z - 477Z) + 181Z
let[@def] in_year (y : t) (zone : t) (time : t) : bool = let local = time + 60_000Z * zone in 86_400_000Z * july_first y <= local && local < 86_400_000Z * (july_first (y + 1Z) - 1Z)
let[@def] seen (y : t) (zone : t) (cloud : t) (x : Image_spec.scene) : bool =
  in_year y zone x.Image_spec.at_ && (match x.Image_spec.share with Some c -> c < cloud | None -> false) && (match x.Image_spec.marks with Some q -> 0Z <= q && (q / 1_024Z) mod 2Z = 0Z && (q / 2_048Z) mod 2Z = 0Z | None -> false)
(* [r] is (a - b) / (a + b) in millionths, a half up. *)
let[@def] index_right (a : t option) (b : t option) (r : t option) : bool =
  match a, b, r with
  | Some a, Some b, Some r -> 0Z <= a && 0Z <= b && (if a + b = 0Z then r = 0Z else (2Z * r - 1Z) * (a + b) <= 2_000_000Z * (a - b) && 2_000_000Z * (a - b) < (2Z * r + 1Z) * (a + b))
  | Some a, Some b, None -> a < 0Z || b < 0Z
  | _, _, None -> true
  | _ -> false
let[@def] higher (a : t option) (b : t option) : t option = match a, b with Some v, Some w -> if v < w then b else a | None, _ -> b | _, None -> a
let (year_is @ total) (y : {y : t | 1_970Z <= y}) : {u : unit | let w = Image_spec.label_year y in w.Window_spec.from = july_first y && w.Window_spec.behind = july_first (y + 1Z) - 1Z} =
  Image_spec.label_year_def y; Image_spec.short_window_def (Window_spec.count_of y 7Z) (Window_spec.count_of (y + 1Z) 7Z); Window_spec.count_of_def y 7Z; Window_spec.count_of_def (y + 1Z) 7Z; july_first_def y; july_first_def (y + 1Z);
  let (one @ total) (y : {y : t | 1_970Z <= y}) : {u : unit | Window_spec.month_start (12Z * y + 6Z) = 365Z * (y - 1_970Z) + (y / 4Z - y / 100Z + y / 400Z - 477Z) + 181Z} =
    let k = 12Z * y + 6Z in Window_spec.month_start_def k; let _ : {u : unit | k / 12Z = y && k mod 12Z = 6Z} = () in Window_spec.year_start_def y; Window_spec.days_before_def y 7Z; Window_spec.is_leap_def y;
    let _ : {u : unit | y / 4Z - (y - 1Z) / 4Z = (if y mod 4Z = 0Z then 1Z else 0Z)} = () in let _ : {u : unit | y / 100Z - (y - 1Z) / 100Z = (if y mod 100Z = 0Z then 1Z else 0Z)} = () in let _ : {u : unit | y / 400Z - (y - 1Z) / 400Z = (if y mod 400Z = 0Z then 1Z else 0Z)} = () in
    let _ : {u : unit | (y mod 400Z <> 0Z || y mod 100Z = 0Z) && (y mod 100Z <> 0Z || y mod 4Z = 0Z)} = () in () in one y; one (y + 1Z)
(* One image more: the largest index is that of the image or that of the others, and without an image it is M. By these two it is fixed for a list of any length. *)
let (no_image_no_index @ total) (wet : bool) (cloud : t) (zone : t) (y : t) : {u : unit | Image_spec.top_index wet cloud zone (Image_spec.label_year y) [] === None} =
  let w = Image_spec.label_year y in Image_spec.top_index_def wet cloud zone w []; Image_spec.indices_def wet cloud zone w []; Image_spec.top_of_def []; Figure_spec.known_values_def []
let (one_image_more @ total) (wet : bool) (cloud : t) (zone : t) (y : {y : t | 1_970Z <= y}) (x : Image_spec.scene) (r : Image_spec.scene list) :
    {i : t option | Image_spec.top_index wet cloud zone (Image_spec.label_year y) (x :: r) === higher i (Image_spec.top_index wet cloud zone (Image_spec.label_year y) r)
      && (if seen y zone cloud x then (if wet then index_right x.Image_spec.b3 x.Image_spec.b8 i else index_right x.Image_spec.b8 x.Image_spec.b4 i) else i === None)} =
  let w = Image_spec.label_year y in year_is y; Image_spec.top_index_def wet cloud zone w (x :: r); Image_spec.top_index_def wet cloud zone w r; Image_spec.indices_def wet cloud zone w (x :: r); let g = Image_spec.indices wet cloud zone w r in
  Window_spec.is_in_def zone w x.Image_spec.at_; seen_def y zone cloud x; in_year_def y zone x.Image_spec.at_; Image_spec.index_of_def wet cloud x; Image_spec.is_seen_def cloud x; (match x.Image_spec.marks with Some q -> Image_spec.no_cloud_bits_def q; let _ : {u : unit | ((q / 1_024Z) mod 4Z = 0Z) === ((q / 1_024Z) mod 2Z = 0Z && (q / 2_048Z) mod 2Z = 0Z)} = (let d = q / 1_024Z in let _ : {u : unit | q / 2_048Z = d / 2Z} = () in ()) in () | None -> ());
  let i = if Window_spec.is_in zone w x.Image_spec.at_ then Image_spec.index_of wet cloud x else None in Image_spec.top_of_def g; Image_spec.top_of_def (i :: g); Figure_spec.known_values_def (i :: g); let k = Figure_spec.known_values g in higher_def i (Image_spec.top_of g);
  (match i with Some v -> Figure_spec.largest_def (v :: k) | None -> ());
  let (index @ total) (a : t option) (b : t option) : {u : unit | index_right a b (Value_spec.difference 1Z a b)} = let r = Value_spec.difference 1Z a b in Value_spec.difference_def 1Z a b; index_right_def a b r;
    (match a, b with Some a, Some b -> if 0Z <= a && 0Z <= b && 0Z < a + b then begin Place_laws.nearest_is (1_000_000Z * (a - b)) (a + b); let v = Cell_spec.nearest (1_000_000Z * (a - b)) (a + b) in Plain.is_nearest_def (1_000_000Z * (a - b)) (a + b) v; let _ : {u : unit | (2Z * v - 1Z) * (a + b) = 2Z * (v * (a + b)) - (a + b) && (2Z * v + 1Z) * (a + b) = 2Z * (v * (a + b)) + (a + b)} = () in () end else () | _ -> ()) in
  index x.Image_spec.b3 x.Image_spec.b8; index x.Image_spec.b8 x.Image_spec.b4; i

(* A question of a label: refused by the first name that holds, and by nothing else, and else the slope as above, the two indices of the year of the question, with its zone and its share of clouds, and what [label_told] and
   [steps_told] speak of. *)
let (whole_label @ total) (own : t option) (west : t option) (east : t option) (south : t option) (north : t option) (per : t) (edge : t) (row : t) (degree : t) (top : t) (under : t) (start : t option) (y : t) (zone : t) (cloud : t) (l : Image_spec.scene list) :
    {u : unit | 
      Question_spec.reply (Word_spec.Word (Some 2Z) :: cell_words own west east south north per edge row degree top under (Word_spec.Word start :: Word_spec.Word (Some y) :: Word_spec.Word (Some zone) :: Word_spec.Word (Some cloud) :: Word_spec.Word (Some (many l)) :: image_words l))
      === (let f = fault own west east south north per edge row degree top under in let g = label_fault start y zone cloud l in if f <> 0Z then [ Some f ] else if g <> 0Z then [ Some g ] else
        let (v, why) = slope_said own west east south north per edge row degree top under in let green = Image_spec.top_index false cloud zone (Image_spec.label_year y) l in
        Some 0Z :: v :: Some why :: Image_spec.top_index true cloud zone (Image_spec.label_year y) l :: green :: Slope_spec.label_told { Slope_spec.steep_is = v; why } start green)} =
  let r = image_words l in let n = many l in let t = Word_spec.Word start :: Word_spec.Word (Some y) :: Word_spec.Word (Some zone) :: Word_spec.Word (Some cloud) :: Word_spec.Word (Some n) :: r in let q = Word_spec.Word (Some 2Z) :: cell_words own west east south north per edge row degree top under t in
  past_cell 2Z own west east south north per edge row degree top under t; Question_spec.reply_def q; Slope_spec.label_reply_def q; fault_is own west east south north per edge row degree top under; slope_is own west east south north per edge row degree top under; images_told l;
  Image_spec.images_read_def 0Z n 0Z r; Image_spec.up_to_def 0Z r; Row_spec.past_def 0Z r; Image_spec.up_to_def 0Z []; Window_spec.are_images_def []; Window_spec.images_of_def []; let _ : {u : unit | Image_spec.up_to 0Z r === [] && Row_spec.past 0Z r === r} = () in
  let x = { Image_spec.radar = []; scenes = l; world = [] } in Image_spec.images_refusal_def y zone cloud 0Z n 0Z x; Window_spec.are_times_def []; Image_spec.radar_values_def []; Class_spec.are_classes_def []; label_fault_def start y zone cloud l;
  Window_spec.from_to_def 1_970Z y 2_199Z; Window_spec.is_zone_def zone; Window_spec.from_to_def (-720Z) zone 840Z; Image_spec.is_share_def (Some cloud); Row_spec.is_between_def 0Z 100_000_000Z (Some cloud); Window_spec.from_to_def 0Z cloud 100_000_000Z;
  Row_spec.is_class_def start; Row_spec.is_between_def 0Z 255Z start; off_def 0Z start 255Z; (match start with Some v -> Window_spec.from_to_def 0Z v 255Z | None -> ());
  let c = { Slope_spec.own; west; east; south; north; per; edge; row; degree; top; under } in Slope_spec.label_answer_def (Slope_spec.steep_of c) start y zone cloud l; Cell_spec.refuse_def (fault own west east south north per edge row degree top under); Cell_spec.refuse_def (label_fault start y zone cloud l); Cell_spec.refuse_def 27Z

(* The steps of an answer whose slope is decided or has no height. A step is for one label. Its state is 5 without a label, 0 for another label, 3 without a figure, 2 when it changes the label and else 1, and its
   distance, the figure less the limit, is there with 1 and 2. The first asks a label 5 whether the slope is steep, the second a label 5 and the third a label 6 whether green is below 150,000 and 300,000. *)
let[@def] state_said (label : t option) (from : t) (seen : t option) (changes : bool) : t = match label with None -> 5Z | Some v -> if v <> from then 0Z else (match seen with None -> 3Z | Some _ -> if changes then 2Z else 1Z)
let[@def] distance_said (state : t) (seen : t option) (limit : t) : t option = if state = 1Z || state = 2Z then (match seen with Some v -> Some (v - limit) | None -> None) else None
let[@def] below_limit (green : t option) (limit : t) : bool = match green with Some g -> g < limit | None -> false
let (known_steps @ total) (s : {s : Slope_spec.steep | s.Slope_spec.why <> 5Z}) (start : t option) (green : t option) :
    {u : unit | let v = s.Slope_spec.steep_is in
      let s1 = state_said start 5Z v (match v with Some v -> v = 1Z | None -> false) in let l1 = if s1 = 2Z then Some 6Z else start in
      let s2 = state_said l1 5Z green (below_limit green 150_000Z) in let l2 = if s2 = 2Z then Some 7Z else l1 in
      let s3 = state_said l2 6Z green (below_limit green 300_000Z) in let l3 = if s3 = 2Z then Some 7Z else l2 in
      Slope_spec.label_told s start green === [ l3; Some 0Z; Some (if s3 = 2Z then 3Z else if s2 = 2Z then 2Z else if s1 = 2Z then 1Z else 0Z); Some s1; distance_said s1 v 1Z; Some s2; distance_said s2 green 150_000Z; Some s3; distance_said s3 green 300_000Z ]} =
  let v = s.Slope_spec.steep_is in Slope_spec.label_told_def s start green; Slope_spec.followed_def start v green; Slope_spec.the_steps_def (); let f = [ v; green ] in Step_spec.steps_answer_def start f (Slope_spec.the_steps ());
  Step_spec.figure_at_def f 1Z; Step_spec.figure_at_def f 2Z; Step_spec.figure_at_def [ green ] 1Z; below_limit_def green 150_000Z; below_limit_def green 300_000Z;
  let a = { Step_spec.among = [ 5Z ]; figure = 1Z; test = 4Z; limit = 1Z; to_ = 6Z; drop = false } in let b = { Step_spec.among = [ 5Z ]; figure = 2Z; test = 0Z; limit = 150_000Z; to_ = 7Z; drop = false } in let c = { Step_spec.among = [ 6Z ]; figure = 2Z; test = 0Z; limit = 300_000Z; to_ = 7Z; drop = false } in
  let (step @ total) (label : t option) (from : t) (seen : t option) (sign : {x : t | x = 0Z || x = 4Z}) (limit : t) (new_ : t) (figure : t) :
      {u : unit | let s = { Step_spec.among = [ from ]; figure; test = sign; limit; to_ = new_; drop = false } in let changes = (match seen with Some v -> if sign = 0Z then v < limit else v = limit | None -> false) in let k = Step_spec.state_of label seen s in
        k = state_said label from seen changes && Step_spec.distance_of seen k s === distance_said k seen limit && Step_spec.label_after label k s === (if k = 2Z then Some new_ else label) && k <> 4Z} =
    let s = { Step_spec.among = [ from ]; figure; test = sign; limit; to_ = new_; drop = false } in let changes = (match seen with Some v -> if sign = 0Z then v < limit else v = limit | None -> false) in Step_spec.state_of_def label seen s; let k = Step_spec.state_of label seen s in
    state_said_def label from seen changes; distance_said_def k seen limit; Step_spec.distance_of_def seen k s; Step_spec.label_after_def label k s; (match label with Some v -> Class_spec.is_among_def v [ from ]; Class_spec.is_among_def v [] | None -> ()); (match seen with Some v -> Step_spec.passes_def sign v limit | None -> ()) in
  step start 5Z v 4Z 1Z 6Z 1Z; let s1 = Step_spec.state_of start v a in let l1 = Step_spec.label_after start s1 a in step l1 5Z green 0Z 150_000Z 7Z 2Z; let s2 = Step_spec.state_of l1 green b in let l2 = Step_spec.label_after l1 s2 b in step l2 6Z green 0Z 300_000Z 7Z 2Z;
  let s3 = Step_spec.state_of l2 green c in let l3 = Step_spec.label_after l2 s3 c in let k1 = if s1 = 2Z then 1Z else 0Z in let k2 = if s2 = 2Z then 2Z else k1 in let k3 = if s3 = 2Z then 3Z else k2 in
  Step_spec.course_of_def f start 0Z 1Z [ a; b; c ]; Step_spec.course_of_def f l1 k1 2Z [ b; c ]; Step_spec.course_of_def f l2 k2 3Z [ c ]; Step_spec.course_of_def f l3 k3 4Z []
