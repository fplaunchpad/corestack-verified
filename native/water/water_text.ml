(* The text of the input and of the output, as words and numbers. [rows] gives the lines that are
   printed, and the laws say for every number of every line which result of the second description
   it is. [reads] compares an input with the words of its file. Characters are the business of
   run.ml. *)
open Values
open Water_spec
open Water_valid
open Water_laws
open Water_accept
open Water_figures
open Water_second
open Water_whole

(* {1 The output} *)

type label = Body | Watershed | Left | No_answer

type row = { label : label; numbers : number list }

let[@def] three (s : seasons) (later : number list) : number list = s.kharif :: s.rabi :: s.zaid :: later

let[@def] rec all_years (l : seasons list) (later : number list) : number list =
  match l with [] -> later | s :: rest -> three s (all_years rest later)

let[@def] body_row (b : int) (r : body_result) : row =
  { label = Body; numbers = Bigint.of_int b :: Bigint.of_int r.class_ :: r.areas.extent
      :: all_years r.areas.each (all_years r.shares []) }

let[@def] shed_row (w : int) (r : shed_result) : row =
  { label = Watershed; numbers = Bigint.of_int w :: r.water.extent
      :: all_years r.water.each (three r.of_water (three r.of_crops (r.mean_kharif :: r.mean_rabi :: r.rabi_ratio :: []))) }

let[@def] left_row (a : areas) : row = { label = Left; numbers = a.extent :: all_years a.each [] }

(* Lines for the bodies [b] and later, up to [last], and for the watersheds after them. *)
let[@def] rec body_rows (l : body_result list) (b : int) (last : int) (later : row list) : row list =
  match l with
  | r :: rest when b < last -> body_row b r :: body_rows rest (b + 1) last later
  | r :: _ -> body_row b r :: later
  | [] -> later

let[@def] rec shed_rows (l : shed_result list) (w : int) (last : int) (later : row list) : row list =
  match l with
  | r :: rest when w < last -> shed_row w r :: shed_rows rest (w + 1) last later
  | r :: _ -> shed_row w r :: later
  | [] -> later

let[@def] rows (i : input) (a : answer) : row list =
  match a with
  | Refused -> [{ label = No_answer; numbers = [] }]
  | Accepted r ->
    body_rows r.bodies 1 (Iarray.length i.lists) (shed_rows r.sheds 1 i.watersheds [left_row r.left_over])

(* {2 What stands where} *)

let[@def] rec row_at (l : row list) (k : int) : row option =
  match l with [] -> None | r :: later -> if k = 0 then Some r else row_at later (k - 1)

let[@def] rec number_at (l : number list) (k : int) : number option =
  match l with [] -> None | v :: later -> if k = 0 then Some v else number_at later (k - 1)

let[@def transparent] rank (s : season) = match s with Kharif -> 0 | Rabi -> 1 | Zaid -> 2

type few = {k : int | 0 <= k && k <= 1_000}

let (at_three @ total) (s : seasons) (later : number list) (k : {k : int | 0 <= k && k <= 2_000}) :
    {u : unit | number_at (three s later) k ===
      (if k = 0 then Some s.kharif else if k = 1 then Some s.rabi else if k = 2 then Some s.zaid else number_at later (k - 3))} =
  three_def s later; number_at_def (three s later) k;
  number_at_def (s.rabi :: s.zaid :: later) (k - 1); number_at_def (s.zaid :: later) (k - 2)

let rec (at_years @ total) (l : seasons list) (later : number list)
    (n : {n : int | 0 <= n && n <= 100 && years_in l === Bigint.of_int n}) (s : season) (y : {y : int | 0 <= y && y < n}) :
    {u : unit | number_at (all_years l later) (3 * y + rank s) === Some (in_year l s y)} =
  all_years_def l later; years_in_def l; in_year_def l s y;
  match l with
  | [] -> ()
  | a :: rest ->
    at_three a (all_years rest later) (3 * y + rank s);
    if y = 0 then of_season_def a s else at_years rest later (n - 1) s (y - 1)

let rec (some_years @ total) (l : seasons list) : {u : unit | not (more 0Z (years_in l))} =
  years_in_def l; match l with [] -> () | _ :: rest -> some_years rest

let rec (after_years @ total) (l : seasons list) (later : number list)
    (n : {n : int | 0 <= n && n <= 100 && years_in l === Bigint.of_int n}) (k : few) :
    {u : unit | number_at (all_years l later) (3 * n + k) === number_at later k} =
  all_years_def l later; years_in_def l;
  match l with
  | [] -> ()
  | a :: rest ->
    some_years rest;
    if n = 0 then () else begin at_three a (all_years rest later) (3 * n + k); after_years rest later (n - 1) k end

type place_ = {n : int | 0 <= n && n <= 1_000_000_000_000_000_000}

let rec (body_row_at @ total) (l : body_result list) (b : {b : place_ | 1 <= b}) (last : place_) (later : row list)
    (k : {k : int | 0 <= k && k <= last - b})
    (r : {r : body_result | body_number l k === Some r}) :
    {u : unit | row_at (body_rows l b last later) k === Some (body_row (b + k) r)} =
  body_rows_def l b last later; body_number_def l k; row_at_def (body_rows l b last later) k;
  match l with
  | [] -> ()
  | _ :: rest -> if k = 0 then () else body_row_at rest (b + 1) last later (k - 1) r

let rec (shed_row_at @ total) (l : shed_result list) (w : {w : place_ | 1 <= w}) (last : place_) (later : row list)
    (k : {k : int | 0 <= k && k <= last - w})
    (r : {r : shed_result | shed_number l k === Some r}) :
    {u : unit | row_at (shed_rows l w last later) k === Some (shed_row (w + k) r)} =
  shed_rows_def l w last later; shed_number_def l k; row_at_def (shed_rows l w last later) k;
  match l with
  | [] -> ()
  | _ :: rest -> if k = 0 then () else shed_row_at rest (w + 1) last later (k - 1) r

(* The lines after those of the bodies, and after those of the watersheds. *)
let rec (no_fewer_bodies @ total) (l : body_result list) : {u : unit | not (more 0Z (bodies_in l))} =
  bodies_in_def l; match l with [] -> () | _ :: rest -> no_fewer_bodies rest

let rec (no_fewer_sheds @ total) (l : shed_result list) : {u : unit | not (more 0Z (sheds_in l))} =
  sheds_in_def l; match l with [] -> () | _ :: rest -> no_fewer_sheds rest

let rec (after_bodies @ total) (l : body_result list) (b : {b : int | 1 <= b})
    (last : {n : place_ | b <= n + 1 && bodies_in l === Bigint.of_int (n + 1 - b)}) (later : row list) (k : place_) :
    {u : unit | row_at (body_rows l b last later) (last + 1 - b + k) === row_at later k} =
  body_rows_def l b last later; bodies_in_def l; row_at_def (body_rows l b last later) (last + 1 - b + k);
  match l with
  | [] -> ()
  | _ :: rest -> no_fewer_bodies rest; if b < last then after_bodies rest (b + 1) last later k else ()

let rec (after_sheds @ total) (l : shed_result list) (w : {w : int | 1 <= w})
    (last : {n : place_ | w <= n + 1 && sheds_in l === Bigint.of_int (n + 1 - w)}) (later : row list) (k : place_) :
    {u : unit | row_at (shed_rows l w last later) (last + 1 - w + k) === row_at later k} =
  shed_rows_def l w last later; sheds_in_def l; row_at_def (shed_rows l w last later) (last + 1 - w + k);
  match l with
  | [] -> ()
  | _ :: rest -> no_fewer_sheds rest; if w < last then after_sheds rest (w + 1) last later k else ()

(* {2 Every number that is printed}  By the second description, for any accepted input. The three
   laws after these say which line has them. The last part of each says that the line ends there. *)

(* Line of body [b]: its number and class, the extent, the areas, and their shares of the extent. *)
let (body_line @ total) (i : {i : input | accepted i}) (b : {b : int | 1 <= b && b <= Iarray.length i.lists}) (s : season)
    (y : {y : int | 0 <= y && y < i.years}) :
    {r : body_result | body_number (results i).bodies (b - 1) === Some r
      && (let l = (body_row b r).numbers in
        number_at l 0 === Some (Bigint.of_int b)
        && number_at l 1 === Some (Bigint.of_int (class_again (body_again i b Extent)))
        && number_at l 2 === Some (body_again i b Extent)
        && number_at l (3 + 3 * y + rank s) === Some (body_again i b (Area (s, y)))
        && number_at l (3 + 3 * i.years + 3 * y + rank s) === Some (percent (body_again i b (Area (s, y))) (body_again i b Extent))
        && number_at l (3 + 6 * i.years) === None)} =
  ghost_ (arguments_ok i; results_def i);
  let r = body_stands i 1 b in
  ghost_ (let n = i.years in let each = r.areas.each in
          let v = body_again i b (Area (s, y)) in let e = body_again i b Extent in
          body_areas_def i b; all_the_years i b 0; shares_of_all_years r.areas.extent each;
          look_body i b (Area (s, y)); look_body i b Extent; look_def (body_areas i b) (Area (s, y)); look_def (body_areas i b) Extent;
          share_in_year r.areas.extent each s y; body_is i b (Area (s, y)); body_is i b Extent; class_is e; percent_is v e;
          let last = all_years r.shares [] in
          let l3 = all_years each last in
          let l2 = r.areas.extent :: l3 in
          let l1 = Bigint.of_int r.class_ :: l2 in
          let l0 = Bigint.of_int b :: l1 in
          body_row_def b r; at_years each last n s y; after_years each last n (3 * y + rank s); at_years r.shares [] n s y;
          let (skip @ total) (k : {k : int | 3 <= k && k <= 1_000}) : {u : unit | number_at l0 k === number_at l3 (k - 3)} =
            number_at_def l0 k; number_at_def l1 (k - 1); number_at_def l2 (k - 2) in
          skip (3 + 3 * y + rank s); skip (3 + 3 * n + 3 * y + rank s); skip (3 + 6 * n);
          after_years each last n (3 * n); after_years r.shares [] n 0; number_at_def [] 0;
          number_at_def l0 0; number_at_def l0 1; number_at_def l1 0; number_at_def l0 2; number_at_def l1 1; number_at_def l2 0);
  r

(* What follows the areas in the line of a watershed. *)
let[@def transparent] figure_place (f : figure) = match f with
  | Water s -> rank s | Per_crops s -> 3 + rank s | Mean_area Kharif -> 6 | Mean_area Rabi -> 7 | Mean_area Zaid -> 9

(* Line of watershed [w]: its number, the extent, the areas, 8a, 8b, 8c and 8d. *)
let (shed_line @ total) (i : {i : input | accepted i}) (w : {w : int | 1 <= w && w <= i.watersheds}) (s : season)
    (y : {y : int | 0 <= y && y < i.years}) (f : {f : figure | match f with Mean_area Zaid -> false | _ -> true}) :
    {r : shed_result | shed_number (results i).sheds (w - 1) === Some r
      && (let l = (shed_row w r).numbers in
        number_at l 0 === Some (Bigint.of_int w)
        && number_at l 1 === Some (shed_again i w Extent)
        && number_at l (2 + 3 * y + rank s) === Some (shed_again i w (Area (s, y)))
        && number_at l (2 + 3 * i.years + figure_place f) === Some (mean_again i w f)
        && number_at l (2 + 3 * i.years + 8) === Some (ratio_again i w)
        && number_at l (2 + 3 * i.years + 9) === None)} =
  ghost_ (arguments_ok i; results_def i);
  let r = shed_stands i (all_bodies i 1) 0 w in
  ghost_ (let n = i.years in let a = shed_areas i (all_bodies i 1) w in
          shed_result_def i w a; shed_areas_def i (all_bodies i 1) w; years_of_shed i (all_bodies i 1) w 0;
          look_shed i (all_bodies i 1) w (Area (s, y)); look_shed i (all_bodies i 1) w Extent;
          look_def a (Area (s, y)); look_def a Extent;
          shed_is i w (Area (s, y)); shed_is i w Extent; mean_is i w f; ratio_is i w;
          let f2 = r.mean_rabi :: r.rabi_ratio :: [] in
          let f3 = r.mean_kharif :: f2 in
          let f4 = three r.of_crops f3 in
          let f5 = three r.of_water f4 in
          let l2 = all_years r.water.each f5 in
          let l1 = r.water.extent :: l2 in
          let l0 = Bigint.of_int w :: l1 in
          let (skip @ total) (k : {k : int | 2 <= k && k <= 1_000}) : {u : unit | number_at l0 k === number_at l2 (k - 2)} =
            number_at_def l0 k; number_at_def l1 (k - 1) in
          let p = figure_place f in
          shed_row_def w r; at_years r.water.each f5 n s y; after_years r.water.each f5 n p; after_years r.water.each f5 n 8;
          skip (2 + 3 * y + rank s); skip (2 + 3 * n + p); skip (2 + 3 * n + 8); skip (2 + 3 * n + 9);
          after_years r.water.each f5 n 9; at_three r.of_water f4 9; at_three r.of_crops f3 6; number_at_def f3 3; number_at_def f2 2;
          number_at_def (r.rabi_ratio :: []) 1; number_at_def [] 0;
          at_three r.of_water f4 p; at_three r.of_water f4 8; at_three r.of_crops f3 5;
          if 3 <= p then at_three r.of_crops f3 (p - 3) else ();
          number_at_def f3 0; number_at_def f3 1; number_at_def f3 2; number_at_def f2 0; number_at_def f2 1;
          number_at_def (r.rabi_ratio :: []) 0;
          number_at_def l0 0; number_at_def l0 1; number_at_def l1 0);
  r

(* Line of the left-over. *)
let (left_line @ total) (i : {i : input | accepted i}) (s : season) (y : {y : int | 0 <= y && y < i.years}) :
    {u : unit | (let l = (left_row (results i).left_over).numbers in
      number_at l 0 === Some (shed_again i 0 Extent) && number_at l (1 + 3 * y + rank s) === Some (shed_again i 0 (Area (s, y)))
      && number_at l (1 + 3 * i.years) === None)} =
  let a = shed_areas i (all_bodies i 1) 0 in
  arguments_ok i; results_def i; left_row_def a; shed_areas_def i (all_bodies i 1) 0; years_of_shed i (all_bodies i 1) 0 0;
  look_shed i (all_bodies i 1) 0 (Area (s, y)); look_shed i (all_bodies i 1) 0 Extent; look_def a (Area (s, y)); look_def a Extent;
  shed_is i 0 (Area (s, y)); shed_is i 0 Extent;
  let later = all_years a.each [] in
  at_years a.each [] i.years s y; after_years a.each [] i.years 0; number_at_def [] 0;
  number_at_def (a.extent :: later) (1 + 3 * i.years); number_at_def (a.extent :: later) 0; number_at_def (a.extent :: later) (1 + 3 * y + rank s)

(* {2 Which line it is}  First the bodies, then the watersheds, then the left-over. *)

type printable = {i : input | accepted i && Iarray.length i.lists <= 1_000_000_000_000_000_000 && i.watersheds < 1_000_000_000_000_000_000}

let (line_of_body @ total) (i : printable) (b : {b : int | 1 <= b && b <= Iarray.length i.lists})
    (r : {r : body_result | body_number (results i).bodies (b - 1) === Some r}) :
    {u : unit | row_at (rows i (answer i)) (b - 1) === Some (body_row b r)} =
  answer_def i; rows_def i (answer i);
  let z = results i in
  body_row_at z.bodies 1 (Iarray.length i.lists) (shed_rows z.sheds 1 i.watersheds [left_row z.left_over]) (b - 1) r

let (line_of_shed @ total) (i : printable) (w : {w : int | 1 <= w && w <= i.watersheds})
    (r : {r : shed_result | shed_number (results i).sheds (w - 1) === Some r}) :
    {u : unit | row_at (rows i (answer i)) (Iarray.length i.lists + w - 1) === Some (shed_row w r)} =
  answer_def i; rows_def i (answer i); results_def i; all_the_bodies i 1;
  let z = results i in
  let later = [left_row z.left_over] in
  after_bodies z.bodies 1 (Iarray.length i.lists) (shed_rows z.sheds 1 i.watersheds later) (w - 1);
  shed_row_at z.sheds 1 i.watersheds later (w - 1) r

(* The left-over has the last line. *)
let (line_of_left @ total) (i : printable) :
    {u : unit | row_at (rows i (answer i)) (Iarray.length i.lists + i.watersheds) === Some (left_row (results i).left_over)
      && row_at (rows i (answer i)) (Iarray.length i.lists + i.watersheds + 1) === None} =
  answer_def i; rows_def i (answer i); results_def i; arguments_ok i; all_the_bodies i 1; all_the_sheds i (all_bodies i 1) 0;
  let z = results i in
  let last = left_row z.left_over in
  let later = [last] in
  let s = shed_rows z.sheds 1 i.watersheds later in
  after_bodies z.bodies 1 (Iarray.length i.lists) s i.watersheds; after_bodies z.bodies 1 (Iarray.length i.lists) s (i.watersheds + 1);
  after_sheds z.sheds 1 i.watersheds later 0; after_sheds z.sheds 1 i.watersheds later 1;
  row_at_def later 0; row_at_def later 1; row_at_def [] 0

(* {1 The input}  The format, as the words that stand in the file in this order. *)

type name =
  | Years_ | Watersheds_ | Gaps_ | Split_ | Base_ | Bare_ | Bodies_
  | Only_kharif | Only_other | Double | Triple
  | Pixels_ | Layer_ | Extent_ | Total_ | Area_ | K_ | Kr_ | Krz_

let[@def] code (n : name) = match n with
  | Years_ -> 0 | Watersheds_ -> 1 | Gaps_ -> 2 | Split_ -> 3 | Base_ -> 4 | Bare_ -> 5 | Bodies_ -> 6
  | Only_kharif -> 7 | Only_other -> 8 | Double -> 9 | Triple -> 10 | Pixels_ -> 11 | Layer_ -> 12
  | Extent_ -> 13 | Total_ -> 14 | Area_ -> 15 | K_ -> 16 | Kr_ -> 17 | Krz_ -> 18

type word = Name of name | Number of int

(* What is left of the words after the given ones, or nothing if other words stand there. *)
type rest = word list option

let[@def] number (v : int) (w : rest) : rest =
  match w with Some (Number x :: later) -> if x = v then Some later else None | _ -> None

let[@def] name (n : name) (w : rest) : rest =
  match w with Some (Name m :: later) -> if code m = code n then Some later else None | _ -> None

let[@def] named (n : name) (v : int) (w : rest) : rest = number v (name n w)

(* The items of [a] from [j] on. *)
let[@def] rec items (a : int iarray) (j : int) (w : rest) : rest =
  match w with
  | None -> None
  | Some _ -> if 0 <= j && j < Iarray.length a then items a (j + 1) (number (item a j) w) else w
[@@decreases let j : int = j in let n : int = Iarray.length a in if 0 <= j && j < n then n - j else 0]

(* The lines from [y] on of a table that has [years] lines of [n] numbers. *)
let[@def] rec table_lines (t : table) (years : int) (n : int) (y : int) (w : rest) : rest =
  if 0 <= y && y < years then
    match line t y with
    | None -> None
    | Some l -> if Iarray.length l = n then table_lines t years n (y + 1) (items l 0 w) else None
  else w
[@@decreases let y : int = y in let n : int = years in if 0 <= y && y < n then n - y else 0]

let[@def] whole_table (k : name) (t : table) (years : int) (n : int) (w : rest) : rest =
  if Iarray.length t = years then table_lines t years n 0 (name k w) else None

(* For each body the length of its list, and the list. *)
let[@def] rec list_lines (i : input) (b : int) (w : rest) : rest =
  if 1 <= b && b <= Iarray.length i.lists then
    match list_of i b with
    | None -> None
    | Some l -> list_lines i (b + 1) (items l 0 (number (Iarray.length l) w))
  else w
[@@decreases let b : int = b in let n : int = Iarray.length i.lists in if 1 <= b && b <= n then Bigint.sub (Bigint.of_int (n + 1)) (Bigint.of_int b) else 0Z]

(* The classes of pixel [p] from year [y] on. *)
let[@def] rec classes_of (t : table) (p : int) (years : int) (y : int) (w : rest) : rest =
  if 0 <= y && y < years then classes_of t p years (y + 1) (number (cell t y p) w) else w
[@@decreases let y : int = y in let n : int = years in if 0 <= y && y < n then n - y else 0]

(* For each pixel its area, body and watershed, and its classes. *)
let[@def] rec pixel_lines (x : pixels) (years : int) (p : int) (w : rest) : rest =
  match w with
  | None -> None
  | Some _ ->
    if 0 <= p && p < Iarray.length x.body then
      pixel_lines x years (p + 1)
        (classes_of x.classes p years 0 (number (item x.holder p) (number (item x.body p) (number (item x.ground p) w))))
    else w
[@@decreases let p : int = p in let n : int = Iarray.length x.body in if 0 <= p && p < n then n - p else 0]

let[@def] one_line (k : name) (a : int iarray) (n : int) (w : rest) : rest =
  if Iarray.length a = n then items a 0 (name k w) else None

(* The text is that of the input, and nothing follows. *)
let[@def] reads (words : word list) (i : input) =
  let n = Iarray.length i.lists in
  let c = i.cropped in
  let w = named Bodies_ n (named Bare_ i.bare (named Base_ i.base (named Split_ i.split (named Gaps_ i.gaps
    (named Watersheds_ i.watersheds (named Years_ i.years (Some words))))))) in
  let w = list_lines i 1 w in
  let w = whole_table Triple c.triple i.years i.watersheds (whole_table Double c.double i.years i.watersheds
    (whole_table Only_other c.only_other i.years i.watersheds (whole_table Only_kharif c.only_kharif i.years i.watersheds w))) in
  let w = match i.source with
    | Pixels x ->
      let k = Iarray.length x.body in
      if Iarray.length x.ground = k && Iarray.length x.holder = k && Iarray.length x.classes = i.years
      then pixel_lines x i.years 0 (named Pixels_ k w) else None
    | Layer l ->
      whole_table Krz_ l.krz i.years n (whole_table Kr_ l.kr i.years n (whole_table K_ l.k i.years n (whole_table Area_ l.area i.years n
        (one_line Total_ l.whole n (one_line Extent_ l.given n (name Layer_ w)))))) in
  match w with Some [] -> true | _ -> false
