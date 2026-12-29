(* A line says a sheet exactly when it is written for it: [reading (written q)] is [q], and a line with a sheet is [written] for that one. *)
open Bigint
open Word_spec
open Asked_spec
open Sheet_spec

(* {1 Lists} *)

let rec (many_more @ total) (k : t) (l : ('a : immutable_data) list) : {u : unit | many_from k l = k + many l && 0Z <= many l} =
  many_from_def k l; many_def l; many_from_def 0Z l; match l with [] -> () | _ :: r -> many_more (k + 1Z) r; many_more 1Z r
let (many_step @ total) (v : ('a : immutable_data)) (l : ('a : immutable_data) list) : {u : unit | many (v :: l) = 1Z + many l && 0Z <= many l} = many_def (v :: l); many_from_def 0Z (v :: l); many_more 1Z l
let (many_none @ total) (l : ('a : immutable_data) list) : {u : unit | (many l = 0Z) === (l === []) && 0Z <= many l} = many_def l; many_from_def 0Z l; match l with [] -> () | v :: r -> many_step v r

let (flag_is @ total) (b : bool) : {u : unit | flag_in (flag_word b) === Some b} = flag_word_def b; flag_in_def (flag_word b)
let (flag_back @ total) (w : word) : {u : unit | match flag_in w with Some b -> w === flag_word b | None -> true} = flag_in_def w; match flag_in w with Some b -> flag_word_def b | None -> ()

(* {1 Lists of a line}  What is written for a list is read as this list, behind those of the pile. *)

let rec (numbers_there @ total) (front : t list) (n : t list) (l : word list) : {u : unit | take_numbers front (many n) (put_numbers n l) === Some { numbers_ = onto front n; behind_numbers = l }} =
  put_numbers_def n l; take_numbers_def front (many n) (put_numbers n l); many_none n; match n with [] -> () | v :: r -> many_step v r; onto_def (v :: front) r; numbers_there (v :: front) r l
let rec (fours_there @ total) (front : four list) (n : four list) (l : word list) : {u : unit | take_fours front (many n) (put_fours n l) === Some { fours_ = onto front n; behind_fours = l }} =
  put_fours_def n l; take_fours_def front (many n) (put_fours n l); many_none n; match n with [] -> () | v :: r -> many_step v r; onto_def (v :: front) r; fours_there (v :: front) r l
let rec (images_there @ total) (front : image list) (n : {n : image list | images_even n}) (l : word list) : {u : unit | take_images front (many n) (put_images n l) === Some { images_ = onto front n; behind_images = l }} =
  put_images_def n l; take_images_def front (many n) (put_images n l); images_even_def n; many_none n;
  match n with [] -> () | v :: r -> many_step v r; onto_def (v :: front) r; fours_there [] v.quantities (put_images r l); onto_def [] v.quantities; images_there (v :: front) r l
let rec (nodes_there @ total) (front : node list) (n : node list) (l : word list) : {u : unit | take_nodes front (many n) (put_nodes n l) === Some { nodes_ = onto front n; behind_nodes = l }} =
  put_nodes_def n l; take_nodes_def front (many n) (put_nodes n l); many_none n;
  match n with [] -> () | v :: r -> put_node_def v (put_nodes r l); many_step v r; onto_def (v :: front) r; nodes_there (v :: front) r l; (match v with Leaf _ | Split _ -> ())
let rec (text_there @ total) (front : Stored_spec.signs) (n : {n : Stored_spec.signs | all_characters n}) (l : word list) : {u : unit | take_text front (many n) (put_text n l) === Some { text_ = onto front n; behind_text = l }} =
  put_text_def n l; take_text_def front (many n) (put_text n l); all_characters_def n; many_none n; match n with [] -> () | v :: r -> many_step v r; onto_def (v :: front) r; text_there (v :: front) r l
let (given_there @ total) (g : {g : given | is_given g}) (l : word list) : {u : unit | take_given (put_given g l) === Some { given_ = g; behind_given = l }} =
  put_given_def g l; take_given_def (put_given g l); is_given_def g;
  match g with Listed v -> many_none v.nodes; nodes_there [] v.nodes l; onto_def [] v.nodes | Stored w -> many_none w; text_there [] w l; onto_def [] w
let rec (trees_there @ total) (front : given list) (n : {n : given list | all_given n}) (l : word list) : {u : unit | take_trees front (many n) (put_trees n l) === Some { trees_ = onto front n; behind_trees = l }} =
  put_trees_def n l; take_trees_def front (many n) (put_trees n l); all_given_def n; many_none n;
  match n with [] -> () | v :: r -> many_step v r; onto_def (v :: front) r; given_there v (put_trees r l); trees_there (v :: front) r l
let rec (forests_there @ total) (front : given_forest list) (n : {n : given_forest list | stock_given n}) (l : word list) : {u : unit | take_forests front (many n) (put_forests n l) === Some { forests_ = onto front n; behind_forests = l }} =
  put_forests_def n l; take_forests_def front (many n) (put_forests n l); stock_given_def n; many_none n;
  match n with [] -> () | v :: r -> many_step v r; onto_def (v :: front) r; trees_there [] v.given (put_forests r l); onto_def [] v.given; forests_there (v :: front) r l
let rec (pixels_there @ total) (front : pixel list) (n : pixel list) (l : word list) : {u : unit | take_pixels front (many n) (put_pixels n l) === Some { pixels_ = onto front n; behind_pixels = l }} =
  put_pixels_def n l; take_pixels_def front (many n) (put_pixels n l); many_none n; match n with [] -> () | v :: r -> many_step v r; onto_def (v :: front) r; pixels_there (v :: front) r l

(* What is read was written for some list, which is given. *)

let rec (numbers_back @ total) (front : t list) (n : t) (l : word list) : {m : t list | match take_numbers front n l with Some g -> g.numbers_ === onto front m && l === put_numbers m g.behind_numbers && n = many m | None -> true} =
  take_numbers_def front n l;
  if n = 0Z then begin put_numbers_def [] l; many_none ([] : t list); [] end
  else match l with
    | Word (Some v) :: r -> let m = numbers_back (v :: front) (n - 1Z) r in onto_def (v :: front) m; many_step v m; (match take_numbers front n l with Some g -> put_numbers_def (v :: m) g.behind_numbers | None -> ()); v :: m
    | _ -> []
let rec (fours_back @ total) (front : four list) (n : t) (l : word list) : {m : four list | match take_fours front n l with Some g -> g.fours_ === onto front m && l === put_fours m g.behind_fours && n = many m | None -> true} =
  take_fours_def front n l;
  if n = 0Z then begin put_fours_def [] l; many_none ([] : four list); [] end
  else match l with
    | Word lower_left :: Word lower_right :: Word upper_left :: Word upper_right :: r ->
      let v = { lower_left; lower_right; upper_left; upper_right } in let m = fours_back (v :: front) (n - 1Z) r in onto_def (v :: front) m; many_step v m;
      (match take_fours front n l with Some g -> put_fours_def (v :: m) g.behind_fours | None -> ()); v :: m
    | _ -> []
let rec (images_back @ total) (front : image list) (n : t) (l : word list) :
    {m : image list | match take_images front n l with Some g -> g.images_ === onto front m && l === put_images m g.behind_images && n = many m && images_even m | None -> true} =
  take_images_def front n l;
  if n <= 0Z then begin put_images_def [] l; many_none ([] : image list); images_even_def []; [] end
  else match l with
    | Word (Some taken) :: r ->
      let w = fours_back [] 17Z r in
      (match take_fours [] 17Z r with
        | Some h ->
          onto_def [] w; let v = { taken; quantities = h.fours_ } in let m = images_back (v :: front) (n - 1Z) h.behind_fours in
          onto_def (v :: front) m; many_step v m; images_even_def (v :: m); (match take_images front n l with Some g -> put_images_def (v :: m) g.behind_images | None -> ()); v :: m
        | None -> [])
    | _ -> []
[@@decreases if n <= 0Z then 0Z else n]
let rec (nodes_back @ total) (front : node list) (n : t) (l : word list) : {m : node list | match take_nodes front n l with Some g -> g.nodes_ === onto front m && l === put_nodes m g.behind_nodes && n = many m | None -> true} =
  take_nodes_def front n l;
  if n = 0Z then begin put_nodes_def [] l; many_none ([] : node list); [] end
  else match l with
    | Word (Some k) :: Word (Some v) :: r ->
      if k = 0Z then begin
        let v = Leaf v in let m = nodes_back (v :: front) (n - 1Z) r in onto_def (v :: front) m; many_step v m;
        (match take_nodes front n l with Some g -> put_nodes_def (v :: m) g.behind_nodes; put_node_def v (put_nodes m g.behind_nodes) | None -> ()); v :: m
      end else if k = 1Z then
        (match r with
          | Word (Some limit) :: Word (Some at_most) :: Word (Some beyond) :: r ->
            let v = Split { feature = v; limit; at_most; beyond } in let m = nodes_back (v :: front) (n - 1Z) r in onto_def (v :: front) m; many_step v m;
            (match take_nodes front n l with Some g -> put_nodes_def (v :: m) g.behind_nodes; put_node_def v (put_nodes m g.behind_nodes) | None -> ()); v :: m
          | _ -> [])
      else []
    | _ -> []
let rec (text_back @ total) (front : Stored_spec.signs) (n : t) (l : word list) :
    {m : Stored_spec.signs | match take_text front n l with Some g -> g.text_ === onto front m && l === put_text m g.behind_text && n = many m && all_characters m | None -> true} =
  take_text_def front n l;
  if n = 0Z then begin put_text_def [] l; many_none ([] : Stored_spec.signs); all_characters_def []; [] end
  else match l with
    | Word (Some v) :: r ->
      if is_character v then
        (match to_int_opt v with
          | Some c -> let m = text_back (c :: front) (n - 1Z) r in onto_def (c :: front) m; many_step c m; all_characters_def (c :: m); (match take_text front n l with Some g -> put_text_def (c :: m) g.behind_text | None -> ()); c :: m
          | None -> [])
      else []
    | _ -> []
let (given_back @ total) (l : word list) : {u : unit | match take_given l with Some g -> l === put_given g.given_ g.behind_given && is_given g.given_ | None -> true} =
  take_given_def l;
  match take_given l with
  | None -> ()
  | Some g ->
    put_given_def g.given_ g.behind_given; is_given_def g.given_;
    (match l with
      | Word (Some k) :: r -> if k = -1Z then (match r with Word (Some n) :: r -> let m = text_back [] n r in onto_def [] m | _ -> ()) else begin let m = nodes_back [] k r in onto_def [] m end
      | _ -> ())
let rec (trees_back @ total) (front : given list) (n : t) (l : word list) :
    {m : given list | match take_trees front n l with Some g -> g.trees_ === onto front m && l === put_trees m g.behind_trees && n = many m && all_given m | None -> true} =
  take_trees_def front n l;
  if n <= 0Z then begin put_trees_def [] l; many_none ([] : given list); all_given_def []; [] end
  else match take_given l with
    | Some h ->
      given_back l; let v = h.given_ in let m = trees_back (v :: front) (n - 1Z) h.behind_given in
      onto_def (v :: front) m; many_step v m; all_given_def (v :: m); (match take_trees front n l with Some g -> put_trees_def (v :: m) g.behind_trees | None -> ()); v :: m
    | None -> []
[@@decreases if n <= 0Z then 0Z else n]
let rec (forests_back @ total) (front : given_forest list) (n : t) (l : word list) :
    {m : given_forest list | match take_forests front n l with Some g -> g.forests_ === onto front m && l === put_forests m g.behind_forests && n = many m && stock_given m | None -> true} =
  take_forests_def front n l;
  if n <= 0Z then begin put_forests_def [] l; many_none ([] : given_forest list); stock_given_def []; [] end
  else match l with
    | Word (Some of_zone) :: Word (Some k) :: r ->
      let w = trees_back [] k r in
      (match take_trees [] k r with
        | Some h ->
          onto_def [] w; let v = { of_zone; given = h.trees_ } in let m = forests_back (v :: front) (n - 1Z) h.behind_trees in
          onto_def (v :: front) m; many_step v m; stock_given_def (v :: m); (match take_forests front n l with Some g -> put_forests_def (v :: m) g.behind_forests | None -> ()); v :: m
        | None -> [])
    | _ -> []
[@@decreases if n <= 0Z then 0Z else n]
let rec (pixels_back @ total) (front : pixel list) (n : t) (l : word list) : {m : pixel list | match take_pixels front n l with Some g -> g.pixels_ === onto front m && l === put_pixels m g.behind_pixels && n = many m | None -> true} =
  take_pixels_def front n l;
  if n = 0Z then begin put_pixels_def [] l; many_none ([] : pixel list); [] end
  else match l with
    | Word (Some x) :: Word (Some y) :: Word b1 :: Word b2 :: Word b3 :: Word b4 :: Word b5 :: Word b6 :: Word b7 :: Word heat :: r ->
      let v = { x; y; b1; b2; b3; b4; b5; b6; b7; heat } in let m = pixels_back (v :: front) (n - 1Z) r in onto_def (v :: front) m; many_step v m;
      (match take_pixels front n l with Some g -> put_pixels_def (v :: m) g.behind_pixels | None -> ()); v :: m
    | _ -> []

(* {1 The sheet of a line} *)

let (numbers_all @ total) (n : t list) (l : word list) : {u : unit | counted_numbers (Word (Some (many n)) :: put_numbers n l) === Some { numbers_ = n; behind_numbers = l }} =
  counted_numbers_def (Word (Some (many n)) :: put_numbers n l); numbers_there [] n l; onto_def [] n
let (images_all @ total) (n : {n : image list | images_even n}) (l : word list) : {u : unit | counted_images (Word (Some (many n)) :: put_images n l) === Some { images_ = n; behind_images = l }} =
  counted_images_def (Word (Some (many n)) :: put_images n l); images_there [] n l; onto_def [] n
let (forests_all @ total) (n : {n : given_forest list | stock_given n}) (l : word list) : {u : unit | counted_forests (Word (Some (many n)) :: put_forests n l) === Some { forests_ = n; behind_forests = l }} =
  counted_forests_def (Word (Some (many n)) :: put_forests n l); forests_there [] n l; onto_def [] n
let (pixels_all @ total) (n : pixel list) : {u : unit | counted_pixels (Word (Some (many n)) :: put_pixels n []) === Some n} = counted_pixels_def (Word (Some (many n)) :: put_pixels n []); pixels_there [] n []; onto_def [] n

(* The sheet [q] with the lists of [n]. *)
let[@def] with_lists (q : sheet) (n : sheet) : sheet = { q with near = n.near; days = n.days; stock = n.stock; seen = n.seen }
let (lists_there @ total) (q : sheet) (n : {n : sheet | is_whole n}) : {u : unit | lists_in q (put_lists n) === Some (with_lists q n)} =
  is_whole_def n; put_lists_def n; with_lists_def q n; lists_in_def q (put_lists n);
  let p = Word (Some (many n.seen)) :: put_pixels n.seen [] in let f = Word (Some (many n.stock)) :: put_forests n.stock p in let i = Word (Some (many n.days)) :: put_images n.days f in
  numbers_all n.near i; images_all n.days f; forests_all n.stock p; pixels_all n.seen
(* The arguments of [q] without its lists. *)
let[@def] bare (q : sheet) : sheet = { q with near = []; days = []; stock = []; seen = [] }
let (whole @ total) (q : sheet) : {u : unit | with_lists (bare q) q === q} = bare_def q; with_lists_def (bare q) q
let (written_is_read @ total) (q : {q : sheet | is_whole q}) : {u : unit | reading (written q) === Some q} =
  written_def q; reading_def (written q); flag_is q.short; bare_def q; lists_there (bare q) q; whole q

let (numbers_all_back @ total) (l : word list) : {u : unit | match counted_numbers l with Some g -> l === Word (Some (many g.numbers_)) :: put_numbers g.numbers_ g.behind_numbers | None -> true} =
  counted_numbers_def l; match l with Word (Some n) :: r -> let m = numbers_back [] n r in onto_def [] m | _ -> ()
let (images_all_back @ total) (l : word list) : {u : unit | match counted_images l with Some g -> l === Word (Some (many g.images_)) :: put_images g.images_ g.behind_images && images_even g.images_ | None -> true} =
  counted_images_def l; match l with Word (Some n) :: r -> let m = images_back [] n r in onto_def [] m | _ -> ()
let (forests_all_back @ total) (l : word list) : {u : unit | match counted_forests l with Some g -> l === Word (Some (many g.forests_)) :: put_forests g.forests_ g.behind_forests && stock_given g.forests_ | None -> true} =
  counted_forests_def l; match l with Word (Some n) :: r -> let m = forests_back [] n r in onto_def [] m | _ -> ()
let (pixels_all_back @ total) (l : word list) : {u : unit | match counted_pixels l with Some p -> l === Word (Some (many p)) :: put_pixels p [] | None -> true} =
  counted_pixels_def l; match l with Word (Some n) :: r -> let m = pixels_back [] n r in onto_def [] m | _ -> ()
let (lists_back @ total) (q : sheet) (l : word list) : {u : unit | match lists_in q l with Some n -> l === put_lists n && is_whole n && n === with_lists q n | None -> true} =
  lists_in_def q l;
  match lists_in q l with
  | Some n ->
    put_lists_def n; is_whole_def n; with_lists_def q n; numbers_all_back l;
    (match counted_numbers l with
      | Some z ->
        images_all_back z.behind_numbers;
        (match counted_images z.behind_numbers with
          | Some i -> forests_all_back i.behind_images; (match counted_forests i.behind_images with Some f -> pixels_all_back f.behind_forests | None -> ())
          | None -> ())
      | None -> ())
  | None -> ()
let (read_is_written @ total) (l : word list) : {u : unit | match reading l with Some q -> l === written q && is_whole q | None -> true} =
  reading_def l;
  match reading l with
  | Some n ->
    written_def n;
    (match l with
      | s :: Word (Some a) :: Word (Some b) :: Word (Some at) :: Word (Some left) :: Word (Some right) :: Word (Some below) :: Word (Some above) :: r ->
        flag_back s;
        (match flag_in s with
          | Some short -> let q = { short; sizes = { a; b }; at; field = { left; right; below; above }; near = []; days = []; stock = []; seen = [] } in lists_back q r; with_lists_def q n
          | None -> ())
      | _ -> ())
  | None -> ()
