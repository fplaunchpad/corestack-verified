(* One pass over all pixels for each figure. The four sums of all watersheds stand in one array, one kind after another. *)
open Values
open Borrow_iarray
open Area_spec
open Area_facts
open Area_pixel

(* {1 The array of sums}  Kind [j] of the watershed [k] stands at [j * sheds + k - 1]. *)

let[@def] kind (sheds : int) (i : int) = if i < sheds then 0 else if i < 2 * sheds then 1 else if i < 3 * sheds then 2 else 3
let[@def] shed (sheds : int) (i : int) = if i < sheds then i + 1 else if i < 2 * sheds then i - sheds + 1 else if i < 3 * sheds then i - 2 * sheds + 1 else i - 3 * sheds + 1

(* The number at place [i] is right after the rows before [r] and [n] pixels of [r]. *)
let[@def] slot : input @ immutable total -> (figure -> (int -> (int -> (int -> int -> bool) @ total stateless) @ total stateless) @ total stateless) @ total stateless =
  fun x f r n i v -> Bigint.of_int v = quantity x f (kind x.sheds i) (shed x.sheds i) r n

type owned = int Owned_array.t

let[@inline] (bump @ total) (a : owned @ unique) (i : {i : int | 0 <= i && i < Iarray.length (Owned_array.contents a)}) (d : int) :
    {r : owned | Owned_array.contents r === Vox_iarray.updated (Owned_array.contents a) i (item (Owned_array.contents a) i + d)} @ unique =
  let before = ghost_ (Owned_array.contents (borrow_ a)) in
  ghost_ (item_def before i; Vox_iarray.at_get before i);
  if d = 0 then begin
    ghost_ (Vox_iarray.extensional before (Vox_iarray.updated before i (item before i + d)) (fun j ->
      Vox_iarray.updated_read before i (item before i + d) j; Vox_iarray.updated_length before i (item before i + d)));
    a
  end else begin
    let v = Owned_array.get_int (borrow_ a) i in
    Owned_array.set_int a i (v + d)
  end

(* What one pixel changes: the four numbers of its watershed, each by what the pixel adds. *)
let[@def] bumped (a : int iarray) (sheds : int) (k : int) (d0 : int) (d1 : int) (d2 : int) (d3 : int) : int iarray @ ghost = ghost_ (
  let i = k - 1 in
  let b = Vox_iarray.updated a i (item a i + d0) in
  let c = Vox_iarray.updated b (i + sheds) (item b (i + sheds) + d1) in
  let d = Vox_iarray.updated c (i + 2 * sheds) (item c (i + 2 * sheds) + d2) in
  Vox_iarray.updated d (i + 3 * sheds) (item d (i + 3 * sheds) + d3))

type sheds = {w : int | 1 <= w && w <= 1_000_000}

let (bumped_at @ total) (w : sheds) (a : {a : int iarray | Iarray.length a = 4 * w}) (k : {k : int | 1 <= k && k <= w}) (d0 : int) (d1 : int) (d2 : int) (d3 : int)
    (i : {i : int | 0 <= i && i < 4 * w}) :
    {u : unit | Iarray.length (bumped a w k d0 d1 d2 d3) = 4 * w
      && Vox_iarray.at (bumped a w k d0 d1 d2 d3) i
        === Some (item a i + (if shed w i = k then (let j = kind w i in if j = 0 then d0 else if j = 1 then d1 else if j = 2 then d2 else d3) else 0))} =
  bumped_def a w k d0 d1 d2 d3; kind_def w i; shed_def w i;
  let p = k - 1 in
  let b = Vox_iarray.updated a p (item a p + d0) in
  let c = Vox_iarray.updated b (p + w) (item b (p + w) + d1) in
  let d = Vox_iarray.updated c (p + 2 * w) (item c (p + 2 * w) + d2) in
  Vox_iarray.updated_length a p (item a p + d0); Vox_iarray.updated_length b (p + w) (item b (p + w) + d1);
  Vox_iarray.updated_length c (p + 2 * w) (item c (p + 2 * w) + d2); Vox_iarray.updated_length d (p + 3 * w) (item d (p + 3 * w) + d3);
  Vox_iarray.updated_read d (p + 3 * w) (item d (p + 3 * w) + d3) i;
  let look (n : {n : int | 0 <= n && n < 4 * w}) :
      {u : unit | item b n = (if n = p then item a p + d0 else item a n) && item c n = (if n = p + w then item b n + d1 else item b n)
        && item d n = (if n = p + 2 * w then item c n + d2 else item c n) && Vox_iarray.at d n === Some (item d n) && Vox_iarray.at a n === Some (item a n)} =
    Vox_iarray.updated_read a p (item a p + d0) n; Vox_iarray.updated_read b (p + w) (item b (p + w) + d1) n;
    Vox_iarray.updated_read c (p + 2 * w) (item c (p + 2 * w) + d2) n;
    Vox_iarray.at_get a n; Vox_iarray.at_get b n; Vox_iarray.at_get c n; Vox_iarray.at_get d n; item_def a n; item_def b n; item_def c n; item_def d n in
  look i; look p; look (p + w); look (p + 2 * w); look (p + 3 * w)

type table_input = {x : input | pixels_ok x}

let (slot_at @ total) (x : table_input) (f : figure) (r : int) (n : int) (a : {a : int iarray | Iarray.length a = 4 * x.sheds && Fill.every ((((slot x) f) r) n) a 0 (4 * x.sheds)})
    (i : {i : int | 0 <= i && i < 4 * x.sheds}) :
    {u : unit | Bigint.of_int (item a i) = quantity x f (kind x.sheds i) (shed x.sheds i) r n && Vox_iarray.at a i === Some (item a i)} =
  Fill.every_at ((((slot x) f) r) n) a i 0 (4 * x.sheds); item_def a i; Vox_iarray.at_get a i; slot_def x f r n i (Iarray.Refined.get a i)

(* The sums are right one pixel further when each number has grown by what the pixel adds. *)
let (forward @ total) (x : table_input) (f : {f : figure | figure_ok (Iarray.length x.maps) f}) (r : {r : int | 0 <= r && r < x.rows}) (n : {n : int | 0 <= n && n < x.cols})
    (a : {a : int iarray | Iarray.length a = 4 * x.sheds && Fill.every ((((slot x) f) r) n) a 0 (4 * x.sheds)}) (k : {k : int | k = cell x.ids r n && 1 <= k})
    (d0 : {d : int | Bigint.of_int d = adds x f 0 r n}) (d1 : {d : int | Bigint.of_int d = adds x f 1 r n}) (d2 : {d : int | Bigint.of_int d = adds x f 2 r n}) (d3 : {d : int | Bigint.of_int d = adds x f 3 r n}) :
    {u : unit | Iarray.length (bumped a x.sheds k d0 d1 d2 d3) = 4 * x.sheds && Fill.every ((((slot x) f) r) (n + 1)) (bumped a x.sheds k d0 d1 d2 d3) 0 (4 * x.sheds)} =
  ghost_ (pixels_ok_def x; ids_at x r n;
  let w = x.sheds in let b = bumped a w k d0 d1 d2 d3 in
  bumped_at w a k d0 d1 d2 d3 0;
  Fill.every_from ((((slot x) f) r) (n + 1)) b 0 (4 * w) (fun i ->
    let j = kind w i in let q = shed w i in
    kind_def w i;
    bumped_at w a k d0 d1 d2 d3 i; slot_at x f r n a i; quantity_next x f j q r n; quantity_range x (Iarray.length x.maps) f j q r n; adds_range x (Iarray.length x.maps) f j r n;
    match Vox_iarray.at b i with Some v -> slot_def x f r (n + 1) i v | None -> ()))

(* A pixel of no watershed adds nothing. *)
let (passed @ total) (x : table_input) (f : figure) (r : {r : int | 0 <= r && r < x.rows}) (n : {n : int | 0 <= n && n < x.cols && cell x.ids r n = 0})
    (a : {a : int iarray | Iarray.length a = 4 * x.sheds && Fill.every ((((slot x) f) r) n) a 0 (4 * x.sheds)}) :
    {u : unit | Fill.every ((((slot x) f) r) (n + 1)) a 0 (4 * x.sheds)} =
  pixels_ok_def x;
  let w = x.sheds in
  Fill.every_from ((((slot x) f) r) (n + 1)) a 0 (4 * w) (fun i ->
    let j = kind w i in let q = shed w i in
    shed_def w i; slot_at x f r n a i; quantity_next x f j q r n; slot_def x f r (n + 1) i (item a i))

let (next_line @ total) (x : table_input) (f : figure) (r : {r : int | 0 <= r && r < x.rows})
    (a : {a : int iarray | Iarray.length a = 4 * x.sheds && Fill.every ((((slot x) f) r) x.cols) a 0 (4 * x.sheds)}) :
    {u : unit | Fill.every ((((slot x) f) (r + 1)) 0) a 0 (4 * x.sheds)} =
  pixels_ok_def x;
  let w = x.sheds in
  Fill.every_from ((((slot x) f) (r + 1)) 0) a 0 (4 * w) (fun i ->
    slot_at x f r x.cols a i; quantity_row x f (kind w i) (shed w i) r; slot_def x f (r + 1) 0 i (item a i))

(* {1 The passes} *)

(* [below] bound to a row. *)
type bound = { sort : int; tests : probe list }
type base = Nothing | Base of bound

let[@def] is_base (x : input @ immutable total) (r : int) (b : selection option) (p : base) : bool @ ghost = ghost_ (
  match b, p with None, Nothing -> true | Some b, Base p -> p.sort = b.word && are_probes x r b.tests p.tests | _ -> false)

let rec (along @ total) (x : table_input @ ghost) (sheds : {w : int | w = x.sheds}) (cols : {n : int | n = x.cols}) (f : {f : figure | figure_ok (Iarray.length x.maps) f} @ ghost)
    (r : {r : int | 0 <= r && r < x.rows} @ ghost) (area : {a : int | a = item x.ground r})
    (ids : {ids : int iarray | Vox_iarray.at x.ids r === Some ids && Iarray.length ids = x.cols}) (parts : {p : part list | are_parts x r f.terms p}) (base : {p : base | is_base x r f.below p})
    (n : {n : int | 0 <= n && n <= x.cols})
    (a : {a : owned | Iarray.length (Owned_array.contents a) = 4 * x.sheds && Fill.every ((((slot x) f) r) n) (Owned_array.contents a) 0 (4 * x.sheds)} @ unique) :
    {a : owned | Iarray.length (Owned_array.contents a) = 4 * x.sheds && Fill.every ((((slot x) f) r) x.cols) (Owned_array.contents a) 0 (4 * x.sheds)} @ unique =
  if n = cols then a
  else begin
    let k = Iarray.Refined.get ids n in
    let before = ghost_ (Owned_array.contents (borrow_ a)) in
    ghost_ (pixels_ok_def x; ids_at x r n; item_def ids n);
    if k = 0 then begin
      ghost_ (passed x f r n before);
      along x sheds cols f r area ids parts base (n + 1) a
    end else begin
      ghost_ (figure_ok_def (Iarray.length x.maps) f; ground_at x r; gain_range x (Iarray.length x.maps) 20 f.terms None r n; is_base_def x r f.below base;
        adds_def x f 0 r n; adds_def x f 1 r n; adds_def x f 2 r n; adds_def x f 3 r n; counts_def x (Unknown f) r n);
      let goal = ghost_ (gain x f.terms None r n) in
      let terms = ghost_ f.terms in
      let #{ plus; unknown } = scan x r (ghost_ (Iarray.length x.maps)) (ghost_ 20) terms parts n goal 0 false in
      let state = (match base with
        | Nothing -> No
        | Base { sort; tests } ->
          let b = ghost_ (match f.below with Some b -> b | None -> { word = 0; tests = [] }) in
          try_probes x r b sort tests n) in
      ghost_ (same_def state Yes; same_def state Open);
      let d1 = (match state with Open -> area | _ -> if unknown then area else 0) in
      let d2 = (match state with Yes -> area | _ -> 0) in
      let d3 = (match state with Yes -> plus | _ -> 0) in
      ghost_ (bumped_def before sheds k plus d1 d2 d3; forward x f r n before k plus d1 d2 d3;
        let b = Vox_iarray.updated before (k - 1) (item before (k - 1) + plus) in
        let c = Vox_iarray.updated b (k - 1 + sheds) (item b (k - 1 + sheds) + d1) in
        Vox_iarray.updated_length before (k - 1) (item before (k - 1) + plus); Vox_iarray.updated_length b (k - 1 + sheds) (item b (k - 1 + sheds) + d1);
        Vox_iarray.updated_length c (k - 1 + 2 * sheds) (item c (k - 1 + 2 * sheds) + d2));
      let a = bump a (k - 1) plus in
      let a = bump a (k - 1 + sheds) d1 in
      let a = bump a (k - 1 + 2 * sheds) d2 in
      let a = bump a (k - 1 + 3 * sheds) d3 in
      along x sheds cols f r area ids parts base (n + 1) a
    end
  end
[@@decreases let n : int = n in let m : int = x.cols in m - n]

let rec (down @ total) (x : table_input) (f : {f : figure | figure_ok (Iarray.length x.maps) f}) (r : {r : int | 0 <= r && r <= x.rows})
    (a : {a : owned | Iarray.length (Owned_array.contents a) = 4 * x.sheds && Fill.every ((((slot x) f) r) 0) (Owned_array.contents a) 0 (4 * x.sheds)} @ unique) :
    {a : owned | Iarray.length (Owned_array.contents a) = 4 * x.sheds && Fill.every ((((slot x) f) x.rows) 0) (Owned_array.contents a) 0 (4 * x.sheds)} @ unique =
  if r = x.rows then a
  else begin
    ghost_ (pixels_ok_def x; ids_at x r 0; figure_ok_def (Iarray.length x.maps) f; Vox_iarray.at_outside x.ids r);
    let ids = Iarray.Refined.get x.ids r in
    ghost_ (Vox_iarray.at_get x.ids r);
    let parts = bind_terms x r 20 f.terms in
    let base = (match f.below with
      | None -> Nothing
      | Some b -> ghost_ (selection_ok_def (Iarray.length x.maps) b); Base { sort = b.word; tests = bind_tests x r 20 b.tests }) in
    ghost_ (is_base_def x r f.below base);
    let a = along x x.sheds x.cols f r (get x.ground r) ids parts base 0 a in
    ghost_ (next_line x f r (Owned_array.contents (borrow_ a)));
    down x f (r + 1) a
  end
[@@decreases let r : int = r in let n : int = x.rows in n - r]

(* All sums of a figure. [room] gives the array. *)
let (sums @ total) (x : table_input) (f : {f : figure | figure_ok (Iarray.length x.maps) f}) (room : {t : int iarray | Iarray.length t = 4 * x.sheds}) :
    {a : int iarray | Iarray.length a = 4 * x.sheds && Fill.every ((((slot x) f) x.rows) 0) a 0 (4 * x.sheds)} =
  ghost_ (pixels_ok_def x);
  let zero = Fill.tabulate ((((slot x) f) 0) 0) (4 * x.sheds) (fun i -> ghost_ (slot_def x f 0 0 i 0; quantity_begins x f (kind x.sheds i) (shed x.sheds i)); 0) room in
  Owned_array.into_iarray (down x f 0 (Owned_array.of_iarray zero))
