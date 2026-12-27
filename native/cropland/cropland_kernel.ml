(* The code. The columns of a row of the maps that an image pixel holds are found by one division, so that a byte is
   looked at only for the image pixel that holds its centre. *)
open Cropland_spec
open Cropland_spec.Outline_spec
open Cropland_laws

(* {1 Rows and columns} *)

(* What is needed of row [r] of the maps: the place of its first byte, and the two products in [Side.east]. *)
type base = { start : int; west_ : Bigint.t; step : Bigint.t }
let[@def] is_base (t : cover) (r : int) (b : base) =
  b.start = Outline_map.start t.raster r && b.step = Bigint.( * ) (units (half t.frame.wide)) (stretch t.frame r)
  && b.west_ = Bigint.( + ) (Bigint.( * ) (units t.frame.left) (stretch t.frame r)) b.step

let (row_cut @ total) (t : map) (l : number) : {k : int | first_row t l k} =
  let f = t.frame in let step = Bigint.( * ) (units (half f.high)) (Sphere.great ()) in let n = Side.south f l in
  ghost_ (fits_def t; sizes f; scales (); Exact.above (units (half f.high)) (Sphere.great ()));
  let q = Exact.first n step in
  let h = t.raster.down in
  let k = if Bigint.( <= ) q 0Z then 0 else match Bigint.to_int_opt q with Some k -> if k <= h then k else h | None -> h in
  ghost_ (first_row_def t l k; row_says f k 0 l; row_says f (k - 1) 0 l;
          let two (a : number) (b : {b : number | Bigint.( <= ) a b}) : {u : unit | Bigint.( <=
            ) (Bigint.( * ) (Bigint.( * ) 2Z a) step) (Bigint.( * ) (Bigint.( * ) 2Z b) step)} =
            Exact.order (Bigint.( * ) 2Z a) (Bigint.( * ) 2Z b) step in
          (if Bigint.( <= ) q (Bigint.of_int k) then two q (Bigint.of_int k) else ());
          (if 0 < k then two (Bigint.of_int (k - 1)) (Bigint.( - ) q 1Z) else ()));
  k

let (column_cut @ total) (t : map) (r : {r : int | 0 <= r && r < t.raster.down}) (b : {b : base | is_base t r b})
    (scale : {m : number | m = scale ()}) (l : number) :
    {k : int | first_column t r l k} =
  let f = t.frame in let step = b.step in let n = Bigint.( - ) (Bigint.( * ) l scale) b.west_ in
  ghost_ (fits_def t; is_base_def t r b; sizes f; above_the_plane f t.raster.down r; stretch_def f r; scales ();
          Exact.above (Sphere.great ()) (cosine_of f r); Exact.above (units (half f.wide)) (stretch f r);
            Side.east_def f (stretch f r) l);
  let q = Exact.first n step in
  let w = t.raster.across in
  let k = if Bigint.( <= ) q 0Z then 0 else match Bigint.to_int_opt q with Some k -> if k <= w then k else w | None -> w in
  ghost_ (first_column_def t r l k; column_says f r k l; column_says f r (k - 1) l;
          let two (a : number) (b : {b : number | Bigint.( <= ) a b}) : {u : unit | Bigint.( <=
            ) (Bigint.( * ) (Bigint.( * ) 2Z a) step) (Bigint.( * ) (Bigint.( * ) 2Z b) step)} =
            Exact.order (Bigint.( * ) 2Z a) (Bigint.( * ) 2Z b) step in
          (if Bigint.( <= ) q (Bigint.of_int k) then two q (Bigint.of_int k) else ());
          (if 0 < k then two (Bigint.of_int (k - 1)) (Bigint.( - ) q 1Z) else ()));
  k

(* The rows from [r] up to and without [bottom]. *)
let[@def] rec are_bases (t : cover) (l : base list) (r : int) (bottom : int) =
  match l with [] -> r = bottom | b :: rest -> r < bottom && is_base t r b && are_bases t rest (r + 1) bottom

let rec (bases @ total) (t : map) (r : {r : int | 0 <= r}) (bottom : {b : int | r <= b && b <= t.raster.down}) :
    {l : base list | are_bases t l r bottom} =
  if r = bottom then begin let l : base list = [] in ghost_ (are_bases_def t l r bottom); l end
  else begin
    let s = stretch t.frame r in let step = Bigint.( * ) (units (half t.frame.wide)) s in
    let b = { start = Outline_map.start t.raster r; step; west_ = Bigint.( + ) (Bigint.( * ) (units t.frame.left) s) step } in
    let l = b :: bases t (r + 1) bottom in ghost_ (is_base_def t r b; are_bases_def t l r bottom); l
  end
[@@decreases let r : int = r in let b : int = bottom in b - r]

(* The columns of a row that the image pixel holds, from [from] up to and without [upto]. *)
type line = { first : int; from : int; upto : int }
let[@def] is_line (g : grid) (t : cover) (q : int) (r : int) (x : line) =
  x.first = Outline_map.start t.raster r && span g t q r x.from x.upto && x.from <= x.upto
let[@def] rec are_lines (g : grid) (t : cover) (q : int) (l : line list) (r : int) (bottom : int) =
  match l with [] -> r = bottom | x :: rest -> r < bottom && is_line g t q r x && are_lines g t q rest (r + 1) bottom

type near = {q : int | -2_000_000 <= q && q <= 2_000_000}

(* [west] and [east] are the sides of column [q]. *)
let rec (lines @ total) (g : grid) (t : map) (q : near) (west : {w : number | w = Centre.west g q}) (east : {w : number | w =
  Centre.west g (q + 1)})
    (scale : {m : number | m = scale ()})
    (r : {r : int | 0 <= r}) (bottom : {b : int | r <= b && b <= t.raster.down}) (bs : {l : base list | are_bases t l r bottom}) :
    {l : line list | are_lines g t q l r bottom} =
  ghost_ (are_bases_def t bs r bottom);
  match bs with
  | [] -> let l : line list = [] in ghost_ (are_lines_def g t q l r bottom); l
  | b :: rest ->
    let from = column_cut t r b scale west in let upto = column_cut t r b scale east in
    let x = { first = b.start; from; upto } in
    ghost_ (is_base_def t r b; span_def g t q r from upto; span_grows g t q r from upto; is_line_def g t q r x);
    let l = x :: lines g t q west east scale (r + 1) bottom rest in ghost_ (are_lines_def g t q l r bottom); l
[@@decreases let r : int = r in let b : int = bottom in b - r]

(* {1 Another year on the same grid} *)

let[@def] alike (t : cover) (u : cover) =
  same_frame t.frame u.frame && t.raster.across = u.raster.across && t.raster.down = u.raster.down

let (same_line @ total) (g : grid) (t : cover) (u : {u : cover | alike t u}) (q : int) (r : int) (x : line) :
    {v : unit | is_line g t q r x === is_line g u q r x} =
  alike_def t u; same_frame_def t.frame u.frame; same_def t.frame.left u.frame.left; same_def t.frame.top u.frame.top;
  same_def t.frame.wide u.frame.wide; same_def t.frame.high u.frame.high;
  is_line_def g t q r x; is_line_def g u q r x; Outline_map.start_def t.raster r; Outline_map.start_def u.raster r;
  span_def g t q r x.from x.upto; span_def g u q r x.from x.upto;
  first_column_def t r (Centre.west g q) x.from; first_column_def u r (Centre.west g q) x.from;
  first_column_def t r (Centre.west g (q + 1)) x.upto; first_column_def u r (Centre.west g (q + 1)) x.upto

let (same_band @ total) (g : grid) (t : cover) (u : {u : cover | alike t u}) (p : int) (top : int) (bottom : int) :
    {v : unit | band g t p top bottom === band g u p top bottom && fits t === fits u} =
  alike_def t u; same_frame_def t.frame u.frame; same_def t.frame.left u.frame.left; same_def t.frame.top u.frame.top;
  same_def t.frame.wide u.frame.wide; same_def t.frame.high u.frame.high; fits_def t; fits_def u;
  band_def g t p top bottom; band_def g u p top bottom;
  first_row_def t (Centre.north g p) top; first_row_def u (Centre.north g p) top;
  first_row_def t (Centre.north g (p + 1)) bottom; first_row_def u (Centre.north g (p + 1)) bottom

(* {1 Counting}  Four classes at a time. *)

type four = #{ a : int; b : int; c : int; d : int }

let[@inline] (one_if @ total) (b : bool) : {v : int | v = (if b then 1 else 0)} = if b then 1 else 0
let[@inline] (kind_of @ total) (v : int) : {k : int | k = kind v} =
  ghost_ (kind_def v); if v = 13 then 6 else if 1 <= v && v <= 12 then v else 0

(* The bytes of one row that the image pixel holds. *)
let (in_line @ total) (g : grid) (u : map) (p : int) (q : int) (top : int) (bottom : {b : int | band g u p top b})
    (r : {r : int | 0 <= r && r < u.raster.down && top <= r && r < bottom}) (x : {x : line | is_line g u q r x})
    (i : int) (j : int) (k : int) (l : int) :
    {f : four | f.#a = along g u p q i r u.raster.across && f.#b = along g u p q j r u.raster.across
      && f.#c = along g u p q k r u.raster.across && f.#d = along g u p q l r u.raster.across} =
  let first = x.first in let upto = x.upto in let raster = u.raster in
  ghost_ (is_line_def g u q r x; span_def g u q r x.from x.upto; first_column_def u r (Centre.west g q) x.from;
    first_column_def u r (Centre.west g (q + 1)) x.upto; fits_def u);
  let rec (go @ total) (n : {n : int | x.from <= n && n <= upto}) (a : {v : int | v = along g u p q i r n}) (b : {v : int | v =
    along g u p q j r n})
      (c : {v : int | v = along g u p q k r n}) (d : {v : int | v = along g u p q l r n}) :
      {f : four | f.#a = along g u p q i r upto && f.#b = along g u p q j r upto
        && f.#c = along g u p q k r upto && f.#d = along g u p q l r upto} =
    if n = upto then #{ a; b; c; d }
    else begin
      let v = kind_of (Outline_map.value raster r first n) in
      ghost_ (held g u p q top bottom r x.from upto n;
        along_def g u p q i r (n + 1); along_def g u p q j r (n + 1); along_def g u p q k r (n + 1);
          along_def g u p q l r (n + 1);
        votes_def g u p q i r n; votes_def g u p q j r n; votes_def g u p q k r n; votes_def g u p q l r n;
        along_range g u p q i r n; along_range g u p q j r n; along_range g u p q k r n; along_range g u p q l r n);
      go (n + 1) (a + one_if (v = i)) (b + one_if (v = j)) (c + one_if (v = k)) (d + one_if (v = l))
    end
  [@@decreases let n : int = n in upto - n] in
  ghost_ (before g u p q i top bottom r x.from upto x.from; before g u p q j top bottom r x.from upto x.from;
    before g u p q k top bottom r x.from upto x.from; before g u p q l top bottom r x.from upto x.from;
    after g u p q i top bottom r x.from upto u.raster.across; after g u p q j top bottom r x.from upto u.raster.across;
    after g u p q k top bottom r x.from upto u.raster.across; after g u p q l top bottom r x.from upto u.raster.across);
  go x.from 0 0 0 0

(* The rows from [r] on. [t] is the map for which the lines were worked out. *)
let rec (in_lines @ total) (g : grid) (t : cover) (u : {u : map | alike t u}) (p : int) (q : int) (top : int)
    (bottom : {b : int | band g u p top b && b <= u.raster.down}) (r : {r : int | 0 <= r && top <= r && r <= bottom})
    (ls : {l : line list | are_lines g t q l r bottom}) (i : int) (j : int) (k : int) (l : int)
    (a : {v : int | v = down g u p q i r}) (b : {v : int | v = down g u p q j r})
    (c : {v : int | v = down g u p q k r}) (d : {v : int | v = down g u p q l r}) :
    {f : four | f.#a = down g u p q i bottom && f.#b = down g u p q j bottom
      && f.#c = down g u p q k bottom && f.#d = down g u p q l bottom} =
  ghost_ (are_lines_def g t q ls r bottom; fits_def u);
  match ls with
  | [] -> #{ a; b; c; d }
  | x :: rest ->
    ghost_ (same_line g t u q r x);
    let #{ a = a1; b = b1; c = c1; d = d1 } = in_line g u p q top bottom r x i j k l in
    ghost_ (down_def g u p q i (r + 1); down_def g u p q j (r + 1); down_def g u p q k (r + 1); down_def g u p q l (r + 1);
      down_range g u p q i r; down_range g u p q j r; down_range g u p q k r; down_range g u p q l r;
      along_range g u p q i r u.raster.across; along_range g u p q j r u.raster.across;
      along_range g u p q k r u.raster.across; along_range g u p q l r u.raster.across);
    in_lines g t u p q top bottom (r + 1) rest i j k l (a + a1) (b + b1) (c + c1) (d + d1)
[@@decreases let r : int = r in let b : int = bottom in b - r]

let (numbers @ total) (g : grid) (t : cover) (u : {u : map | alike t u}) (p : near) (q : int) (top : int)
  (bottom : {b : int | band g u p top b})
    (ls : {l : line list | are_lines g t q l top bottom}) (i : int) (j : int) (k : int) (l : int) :
    {f : four | f.#a = number g u p q i && f.#b = number g u p q j && f.#c = number g u p q k && f.#d = number g u p q l} =
  ghost_ (band_def g u p top bottom; band_grows g u p top bottom; first_row_def u (Centre.north g p) top;
    first_row_def u (Centre.north g (p + 1)) bottom;
    above_all g u p q i top bottom top; above_all g u p q j top bottom top; above_all g u p q k top bottom top;
      above_all g u p q l top bottom top;
    let h = u.raster.down in
    below_all g u p q i top bottom h; below_all g u p q j top bottom h; below_all g u p q k top bottom h;
      below_all g u p q l top bottom h;
    number_def g u p q i; number_def g u p q j; number_def g u p q k; number_def g u p q l);
  in_lines g t u p q top bottom top ls i j k l 0 0 0 0

let (tally_of @ total) (g : grid) (t : cover) (u : {u : map | alike t u}) (p : near) (q : int) (top : int)
  (bottom : {b : int | band g u p top b})
    (ls : {l : line list | are_lines g t q l top bottom}) : {y : tally | y === tally g u p q} =
  ghost_ (tally_def g u p q);
  let #{ a = n1; b = n2; c = n3; d = n4 } = numbers g t u p q top bottom ls 1 2 3 4 in
  let #{ a = n5; b = n6; c = n7; d = n8 } = numbers g t u p q top bottom ls 5 6 7 8 in
  let #{ a = n9; b = n10; c = n11; d = n12 } = numbers g t u p q top bottom ls 9 10 11 12 in
  { n1; n2; n3; n4; n5; n6; n7; n8; n9; n10; n11; n12 }

(* The maps of all years are like [t]. *)
let[@def] rec all_alike (t : cover) (l : cover list) = match l with [] -> true | u :: rest -> alike t u && all_alike t rest

let rec (tallies_of @ total) (g : grid) (t : map) (l : {l : cover list | all_alike t l}) (p : near) (q : int) (top : int)
    (bottom : {b : int | band g t p top b}) (ls : {l : line list | are_lines g t q l top bottom}) :
    {y : tally list | y === tallies g l p q} =
  ghost_ (tallies_def g l p q; all_alike_def t l);
  match l with
  | [] -> []
  | u :: rest -> ghost_ (same_band g t u p top bottom); tally_of g t u p q top bottom ls :: tallies_of g t rest p q top bottom ls

(* {1 The figures of all image pixels} *)

type fit = {i : input | good i}
type all = { flags : int list; counts : int list; amounts : int list }

let (first_map @ total) (i : fit) : {t : map | (match i.covers with u :: _ -> u === t | [] -> false) && all_alike t i.covers} =
  ghost_ (good_def i; satisfies_def i Years; satisfies_def i Numbers; satisfies_def i Frames; satisfies_def i Bytes;
    satisfies_def i Poles; satisfies_def i Longitudes);
  match i.covers with
  | [] -> let _never : {u : unit | false} = ghost_ (one_a_year_def i.covers 2017) in
    { year = 0; frame = { left = { m = 0; e = 0 }; top = { m = 0; e = 0 }; wide = { m = 0; e = 0 }; high = { m = 0; e = 0 } };
      raster = { across = 0; down = 0; bytes = "" } }
  | t :: _ ->
    ghost_ (
      let rec like (l : {l : cover list | same_frames l t.frame t.raster.across t.raster.down}) : {u : unit | all_alike t l} =
        same_frames_def l t.frame t.raster.across t.raster.down; all_alike_def t l;
        match l with [] -> () | u :: rest ->
          alike_def t u; same_frame_def t.frame u.frame; same_frame_def u.frame t.frame;
          same_def t.frame.left u.frame.left; same_def t.frame.top u.frame.top; same_def t.frame.wide u.frame.wide;
            same_def t.frame.high u.frame.high;
          same_def u.frame.left t.frame.left; same_def u.frame.top t.frame.top; same_def u.frame.wide t.frame.wide;
            same_def u.frame.high t.frame.high;
          like rest in
      like i.covers; all_whole_def i.covers; fits_def t);
    t

(* The pixels of row [r] from column [c] on, in front of those of the rows below. [top], [bottom] and [bs] are the rows of the
   maps for row [p] of the grid. *)
let rec (row_of @ total) (i : fit) (t : {t : map | all_alike t i.covers}) (r : {r : int | 0 <= r && r < i.images.down})
    (p : {p : near | p = i.images.row + r}) (top : {k : int | 0 <= k}) (bottom : {b : int | band i.grid t p top b && top <=
      b && b <= t.raster.down})
    (bs : {l : base list | are_bases t l top bottom}) (scale : {m : number | m = scale ()}) (c : {c : int | 0 <= c && c <=
      i.images.across})
    (below : {b : all | b.flags === rows i Flag (r + 1) && b.counts === rows i Seen (r + 1) && b.amounts === rows i Known (r + 1)}) :
    {b : all | b.flags === row i Flag r c (rows i Flag (r + 1)) && b.counts === row i Seen r c (rows i Seen (r + 1))
      && b.amounts === row i Known r c (rows i Known (r + 1))} =
  ghost_ (row_def i Flag r c (rows i Flag (r + 1)); row_def i Seen r c (rows i Seen (r + 1));
    row_def i Known r c (rows i Known (r + 1)); good_def i; satisfies_def i Place;
    Cells_spec.good_part_def i.images);
  if c = i.images.across then below
  else begin
    let q : near = i.images.col + c in let g = i.grid in
    let ls = lines g t q (Centre.west g q) (Centre.west g (q + 1)) scale top bottom bs in
    let l = tallies_of g t i.covers p q top bottom ls in
    let flag = if is_cropland l then 1 else 0 in let seen = years l in let known = pixels l in
    ghost_ (figure_def i Flag p q; figure_def i Seen p q; figure_def i Known p q);
    let b = row_of i t r p top bottom bs scale (c + 1) below in
    { flags = flag :: b.flags; counts = seen :: b.counts; amounts = known :: b.amounts }
  end
[@@decreases let c : int = c in i.images.across - c]

let rec (rows_of @ total) (i : fit) (t : {t : map | all_alike t i.covers}) (r : {r : int | 0 <= r && r <= i.images.down}) :
    {b : all | b.flags === rows i Flag r && b.counts === rows i Seen r && b.amounts === rows i Known r} =
  ghost_ (rows_def i Flag r; rows_def i Seen r; rows_def i Known r; good_def i; satisfies_def i Place; Cells_spec.good_part_def i.images);
  if r = i.images.down then { flags = []; counts = []; amounts = [] }
  else begin
    let p : near = i.images.row + r in let g = i.grid in
    let north = Centre.north g p in let south = Centre.north g (p + 1) in
    let top = row_cut t north in let bottom = row_cut t south in
    ghost_ (band_def g t p top bottom; band_grows g t p top bottom; first_row_def t north top; first_row_def t south bottom);
    row_of i t r p top bottom (bases t top bottom) (scale ()) 0 (rows_of i t (r + 1))
  end
[@@decreases let r : int = r in i.images.down - r]

(* {1 The answer} *)

let (fault @ total) (i : input) : {o : condition option | match o with None -> good i | Some c -> satisfies i c = false} =
  ghost_ (good_def i);
  if not (satisfies i Years) then Some Years else if not (satisfies i Numbers) then Some Numbers
  else if not (satisfies i Frames) then Some Frames else if not (satisfies i Bytes) then Some Bytes
  else if not (satisfies i Poles) then Some Poles else if not (satisfies i Longitudes) then Some Longitudes
  else if not (satisfies i Place) then Some Place else None

(* An array with a place for each pixel of the images, whatever its numbers are. For input that is refused it can have any length. *)
let[@def] is_room (i : input) (s : int iarray) =
  if Cells_spec.good_part i.images then Iarray.length s = Cells_spec.size i.images else true

(* The contract. It is total: it answers every input, given an array to write to. *)
let (run @ total) (i : input) (s : {s : int iarray | is_room i s}) : {a : answer | right i a} =
  match fault i with
  | Some c -> let a = Refused c in ghost_ (right_def i a); a
  | None ->
    ghost_ (good_def i; satisfies_def i Place; is_room_def i s; Cells_spec.good_part_def i.images; Cells_spec.size_def i.images;
      Indices_spec.times_def i.images.across 0; times_small i.images.across i.images.down;
      rows_reach i Flag 0; rows_reach i Seen 0; rows_reach i Known 0);
    let b = rows_of i (first_map i) 0 in
    let f = { cropland = Cropland_fill.array_of b.flags s; seen = Cropland_fill.array_of b.counts s;
      known = Cropland_fill.array_of b.amounts s } in
    let a = Pixels f in ghost_ (right_def i a); a

(* The array for [run]. This is the one function here that is not total: library code makes it, and stops when there is no memory. *)
let room (i : input) : {s : int iarray | is_room i s} =
  ghost_ (Cells_spec.good_part_def i.images; Cells_spec.size_def i.images);
  if Cells_spec.good_part i.images then begin
    ghost_ (times_small i.images.across i.images.down);
    let n = Cells_spec.size i.images in
    let s = (Iarray.init : int -> local_ (int -> int) -> int iarray) n (fun _ -> 0) in ghost_ (is_room_def i s); s
  end else begin let s : int iarray = [: :] in ghost_ (is_room_def i s); s end
