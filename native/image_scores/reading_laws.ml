(* A line says a question exactly when it is written for it: [reading (written n)] is [n], and a line with a question is [written] for that one. *)
open Bigint
open Word_spec
open Asked_spec

(* {1 Lists} *)

let rec (many_more @ total) (k : t) (l : ('a : immutable_data) list) : {u : unit | many_from k l = k + many l && 0Z <= many l} =
  many_from_def k l; many_def l; many_from_def 0Z l; match l with [] -> () | _ :: r -> many_more (k + 1Z) r; many_more 1Z r
let (many_step @ total) (v : ('a : immutable_data)) (l : ('a : immutable_data) list) : {u : unit | many (v :: l) = 1Z + many l && 0Z <= many l} = many_def (v :: l); many_from_def 0Z (v :: l); many_more 1Z l
let (many_none @ total) (l : ('a : immutable_data) list) : {u : unit | (many l = 0Z) === (l === []) && 0Z <= many l} = many_def l; many_from_def 0Z l; match l with [] -> () | v :: r -> many_step v r

(* {1 Words of a choice} *)

let (flag_is @ total) (b : bool) : {u : unit | flag_in (flag_word b) === Some b} = flag_word_def b; flag_in_def (flag_word b)
let (flag_back @ total) (w : word) : {u : unit | match flag_in w with Some b -> w === flag_word b | None -> true} = flag_in_def w; match flag_in w with Some b -> flag_word_def b | None -> ()
let (clouds_are @ total) (c : clouds) : {u : unit | clouds_in (clouds_word c) === Some c} = clouds_word_def c; clouds_in_def (clouds_word c); match c with Last | Never | All -> ()
let (clouds_back @ total) (w : word) : {u : unit | match clouds_in w with Some c -> w === clouds_word c | None -> true} = clouds_in_def w; match clouds_in w with Some c -> clouds_word_def c | None -> ()
let (gone_is @ total) (c : gone) : {u : unit | gone_in (gone_word c) === Some c} = gone_word_def c; gone_in_def (gone_word c); match c with Leave | Zero | Always -> ()
let (gone_back @ total) (w : word) : {u : unit | match gone_in w with Some c -> w === gone_word c | None -> true} = gone_in_def w; match gone_in w with Some c -> gone_word_def c | None -> ()
let (inside_there @ total) (i : inside) (l : word list) : {u : unit | take_inside (put_inside i l) === Some { inside_ = i; behind_inside = l }} = put_inside_def i l; take_inside_def (put_inside i l); match i with Start | Days _ -> ()
let (inside_back @ total) (l : word list) : {u : unit | match take_inside l with Some g -> l === put_inside g.inside_ g.behind_inside | None -> true} =
  take_inside_def l; match take_inside l with Some g -> put_inside_def g.inside_ g.behind_inside | None -> ()

(* {1 Lists of a line}  What is written for a list is read as this list, behind those of the pile. And what is read was written for some list, which is given. *)

let rec (numbers_there @ total) (front : t list) (n : t list) (l : word list) : {u : unit | take_numbers front (many n) (put_numbers n l) === Some { numbers_ = onto front n; behind_numbers = l }} =
  put_numbers_def n l; take_numbers_def front (many n) (put_numbers n l); many_none n; match n with [] -> () | v :: r -> many_step v r; onto_def (v :: front) r; numbers_there (v :: front) r l
let rec (values_there @ total) (front : t option list) (n : t option list) (l : word list) : {u : unit | take_values front (many n) (put_values n l) === Some { values_ = onto front n; behind_values = l }} =
  put_values_def n l; take_values_def front (many n) (put_values n l); many_none n; match n with [] -> () | v :: r -> many_step v r; onto_def (v :: front) r; values_there (v :: front) r l
let rec (windows_there @ total) (front : window list) (n : window list) (l : word list) : {u : unit | take_windows front (many n) (put_windows n l) === Some { windows_ = onto front n; behind_windows = l }} =
  put_windows_def n l; take_windows_def front (many n) (put_windows n l); many_none n; match n with [] -> () | v :: r -> many_step v r; onto_def (v :: front) r; windows_there (v :: front) r l
let rec (shots_there @ total) (front : shot list) (n : shot list) (l : word list) : {u : unit | take_shots front (many n) (put_shots n l) === Some { shots_ = onto front n; behind_shots = l }} =
  put_shots_def n l; take_shots_def front (many n) (put_shots n l); many_none n; match n with [] -> () | v :: r -> many_step v r; onto_def (v :: front) r; shots_there (v :: front) r l
let rec (days_there @ total) (k : t) (front : day_rain list) (n : {n : day_rain list | days_even k n}) (l : word list) : {u : unit | take_days k front (many n) (put_days n l) === Some { days_ = onto front n; behind_days = l }} =
  put_days_def n l; take_days_def k front (many n) (put_days n l); days_even_def k n; many_none n;
  match n with [] -> () | v :: r -> many_step v r; onto_def (v :: front) r; values_there [] v.rain (put_days r l); onto_def [] v.rain; days_there k (v :: front) r l
let rec (pixels_there @ total) (k : t) (front : pixel list) (n : {n : pixel list | pixels_even k n}) (l : word list) : {u : unit | take_pixels k front (many n) (put_pixels n l) === Some { pixels_ = onto front n; behind_pixels = l }} =
  put_pixels_def n l; take_pixels_def k front (many n) (put_pixels n l); pixels_even_def k n; many_none n;
  match n with [] -> () | v :: r -> many_step v r; onto_def (v :: front) r; shots_there [] v.shots (put_pixels r l); onto_def [] v.shots; pixels_there k (v :: front) r l

let rec (numbers_back @ total) (front : t list) (n : t) (l : word list) : {m : t list | match take_numbers front n l with Some g -> g.numbers_ === onto front m && l === put_numbers m g.behind_numbers && n = many m | None -> true} =
  take_numbers_def front n l;
  if n = 0Z then begin put_numbers_def [] l; many_none ([] : t list); [] end
  else match l with
    | Word (Some v) :: r -> let m = numbers_back (v :: front) (n - 1Z) r in onto_def (v :: front) m; many_step v m; (match take_numbers front n l with Some g -> put_numbers_def (v :: m) g.behind_numbers | None -> ()); v :: m
    | _ -> []
let rec (values_back @ total) (front : t option list) (n : t) (l : word list) : {m : t option list | match take_values front n l with Some g -> g.values_ === onto front m && l === put_values m g.behind_values && n = many m | None -> true} =
  take_values_def front n l;
  if n = 0Z then begin put_values_def [] l; many_none ([] : t option list); [] end
  else match l with
    | Word v :: r -> let m = values_back (v :: front) (n - 1Z) r in onto_def (v :: front) m; many_step v m; (match take_values front n l with Some g -> put_values_def (v :: m) g.behind_values | None -> ()); v :: m
    | _ -> []
let rec (windows_back @ total) (front : window list) (n : t) (l : word list) : {m : window list | match take_windows front n l with Some g -> g.windows_ === onto front m && l === put_windows m g.behind_windows && n = many m | None -> true} =
  take_windows_def front n l;
  if n = 0Z then begin put_windows_def [] l; many_none ([] : window list); [] end
  else match l with
    | Word (Some from) :: Word (Some behind) :: r ->
      let v = { from; behind } in let m = windows_back (v :: front) (n - 1Z) r in onto_def (v :: front) m; many_step v m; (match take_windows front n l with Some g -> put_windows_def (v :: m) g.behind_windows | None -> ()); v :: m
    | _ -> []
let rec (shots_back @ total) (front : shot list) (n : t) (l : word list) : {m : shot list | match take_shots front n l with Some g -> g.shots_ === onto front m && l === put_shots m g.behind_shots && n = many m | None -> true} =
  take_shots_def front n l;
  if n = 0Z then begin put_shots_def [] l; many_none ([] : shot list); [] end
  else match l with
    | Word red :: Word near :: Word third :: Word quality :: r ->
      let v = { red; near; third; quality } in let m = shots_back (v :: front) (n - 1Z) r in onto_def (v :: front) m; many_step v m; (match take_shots front n l with Some g -> put_shots_def (v :: m) g.behind_shots | None -> ()); v :: m
    | _ -> []
let rec (days_back @ total) (k : t) (front : day_rain list) (n : t) (l : word list) :
    {m : day_rain list | match take_days k front n l with Some g -> g.days_ === onto front m && l === put_days m g.behind_days && n = many m && days_even k m | None -> true} =
  take_days_def k front n l;
  if n <= 0Z then begin put_days_def [] l; many_none ([] : day_rain list); days_even_def k []; [] end
  else match l with
    | Word (Some day) :: r ->
      let w = values_back [] k r in
      (match take_values [] k r with
        | Some h ->
          onto_def [] w; let v = { day; rain = h.values_ } in let m = days_back k (v :: front) (n - 1Z) h.behind_values in
          onto_def (v :: front) m; many_step v m; days_even_def k (v :: m); (match take_days k front n l with Some g -> put_days_def (v :: m) g.behind_days | None -> ()); v :: m
        | None -> [])
    | _ -> []
[@@decreases if n <= 0Z then 0Z else n]
let rec (pixels_back @ total) (k : t) (front : pixel list) (n : t) (l : word list) :
    {m : pixel list | match take_pixels k front n l with Some g -> g.pixels_ === onto front m && l === put_pixels m g.behind_pixels && n = many m && pixels_even k m | None -> true} =
  take_pixels_def k front n l;
  if n <= 0Z then begin put_pixels_def [] l; many_none ([] : pixel list); pixels_even_def k []; [] end
  else match l with
    | Word (Some weight) :: r ->
      let w = shots_back [] k r in
      (match take_shots [] k r with
        | Some h ->
          onto_def [] w; let v = { weight; shots = h.shots_ } in let m = pixels_back k (v :: front) (n - 1Z) h.behind_shots in
          onto_def (v :: front) m; many_step v m; pixels_even_def k (v :: m); (match take_pixels k front n l with Some g -> put_pixels_def (v :: m) g.behind_pixels | None -> ()); v :: m
        | None -> [])
    | _ -> []
[@@decreases if n <= 0Z then 0Z else n]

(* With its count in front. *)
let (counted_numbers @ total) (n : t list) (l : word list) : {u : unit | take_all_numbers (Word (Some (many n)) :: put_numbers n l) === Some { numbers_ = n; behind_numbers = l }} =
  take_all_numbers_def (Word (Some (many n)) :: put_numbers n l); numbers_there [] n l; onto_def [] n
let (counted_windows @ total) (n : window list) (l : word list) : {u : unit | take_all_windows (Word (Some (many n)) :: put_windows n l) === Some { windows_ = n; behind_windows = l }} =
  take_all_windows_def (Word (Some (many n)) :: put_windows n l); windows_there [] n l; onto_def [] n
let (all_numbers_back @ total) (l : word list) : {u : unit | match take_all_numbers l with Some g -> l === Word (Some (many g.numbers_)) :: put_numbers g.numbers_ g.behind_numbers | None -> true} =
  take_all_numbers_def l; match l with Word (Some n) :: r -> let m = numbers_back [] n r in onto_def [] m | _ -> ()
let (all_windows_back @ total) (l : word list) : {u : unit | match take_all_windows l with Some g -> l === Word (Some (many g.windows_)) :: put_windows g.windows_ g.behind_windows | None -> true} =
  take_all_windows_def l; match l with Word (Some n) :: r -> let m = windows_back [] n r in onto_def [] m | _ -> ()

(* {1 The question of a line} *)

(* The question with the arguments of [r] and the windows and lists of [n]. *)
let[@def] with_fields (r : rain_asked) (n : rain_asked) : rain_asked = { r with season = n.season; past = n.past; cells = n.cells; days = n.days }
let (fields_there @ total) (r : rain_asked) (n : {n : rain_asked | days_even (many n.cells) n.days}) : {u : unit | fields_in r (fields_words n) === Some (with_fields r n)} =
  let days = Word (Some (many n.days)) :: put_days n.days [] in let cells = Word (Some (many n.cells)) :: put_numbers n.cells days in
  with_fields_def r n; fields_words_def n; fields_in_def r (fields_words n); counted_windows n.past cells; counted_numbers n.cells days; days_there (many n.cells) [] n.days []; onto_def [] n.days
let (fields_whole @ total) (n : rain_asked) : {u : unit | with_fields (fieldless n.least_years n.one_less n.level_zero n.rain_scale.a n.rain_scale.b) n === n} =
  let r = fieldless n.least_years n.one_less n.level_zero n.rain_scale.a n.rain_scale.b in fieldless_def n.least_years n.one_less n.level_zero n.rain_scale.a n.rain_scale.b; with_fields_def r n
let (rain_there @ total) (r : {r : rain_asked | days_even (many r.cells) r.days}) : {u : unit | rain_in (rain_words r) === Some r} =
  rain_words_def r; rain_in_def (rain_words r); flag_is r.one_less; flag_is r.level_zero; fields_there (fieldless r.least_years r.one_less r.level_zero r.rain_scale.a r.rain_scale.b) r; fields_whole r
let (cells_there @ total) (q : {q : cells_asked | days_even (many q.each.cells) q.each.days}) : {u : unit | cells_in (cells_words q) === Some q} =
  let r = q.each in cells_words_def q; cells_in_def (cells_words q); flag_is r.one_less; flag_is r.level_zero; flag_is q.all_needed; fields_there (fieldless r.least_years r.one_less r.level_zero r.rain_scale.a r.rain_scale.b) r; fields_whole r
let (lists_there @ total) (g : green_asked) (h : {h : green_asked | pixels_even (many h.starts) h.pixels}) : {u : unit | lists_in g (lists_words h) === Some { g with windows = h.windows; starts = h.starts; pixels = h.pixels }} =
  let pixels = Word (Some (many h.pixels)) :: put_pixels h.pixels [] in let starts = Word (Some (many h.starts)) :: put_numbers h.starts pixels in
  lists_words_def h; lists_in_def g (lists_words h); counted_windows h.windows starts; counted_numbers h.starts pixels; pixels_there (many h.starts) [] h.pixels []; onto_def [] h.pixels
(* The arguments of [g] without its lists. *)
let[@def] bare (g : green_asked) : green_asked = { g with windows = []; starts = []; pixels = [] }
let (green_there @ total) (g : {g : green_asked | pixels_even (many g.starts) g.pixels}) : {u : unit | green_in (green_words g) === Some g} =
  green_words_def g; green_in_def (green_words g);
  inside_there g.inside
    (flag_word g.green :: Word (Some g.lo) :: Word (Some g.hi) :: flag_word g.zeroed :: clouds_word g.clouds :: flag_word g.mean :: flag_word g.leaves :: Word (Some g.least_values) :: flag_word g.flat_zero
     :: flag_word g.both_needed :: gone_word g.gone :: flag_word g.half_up :: Word (Some g.green_scale.a) :: Word (Some g.green_scale.b) :: lists_words g);
  flag_is g.green; flag_is g.zeroed; clouds_are g.clouds; flag_is g.mean; flag_is g.leaves; flag_is g.flat_zero; flag_is g.both_needed; gone_is g.gone; flag_is g.half_up; bare_def g; lists_there (bare g) g
let (written_is_read @ total) (n : {n : question | is_even n}) : {u : unit | reading (written n) === Some n} =
  is_even_def n; written_def n; reading_def (written n); match n with Rain r -> rain_there r | Green g -> green_there g | Cells q -> cells_there q

let (fields_back @ total) (r : rain_asked) (l : word list) : {u : unit | match fields_in r l with Some n -> l === fields_words n && days_even (many n.cells) n.days && n === with_fields r n | None -> true} =
  fields_in_def r l;
  match fields_in r l with
  | Some n ->
    fields_words_def n; with_fields_def r n;
    (match l with
      | Word (Some _) :: Word (Some _) :: l ->
        all_windows_back l;
        (match take_all_windows l with
          | Some p ->
            all_numbers_back p.behind_windows;
            (match take_all_numbers p.behind_windows with
              | Some c -> (match c.behind_numbers with Word (Some k) :: l -> let m = days_back (many c.numbers_) [] k l in onto_def [] m | _ -> ())
              | None -> ())
          | None -> ())
      | _ -> ())
  | None -> ()
(* The arguments in front come back too. *)
let (arguments_back @ total) (least_years : t) (one_less : bool) (level_zero : bool) (a : t) (b : t) (n : {n : rain_asked | n === with_fields (fieldless least_years one_less level_zero a b) n}) :
    {u : unit | n.least_years = least_years && n.one_less === one_less && n.level_zero === level_zero && n.rain_scale === { a; b }} =
  let r = fieldless least_years one_less level_zero a b in fieldless_def least_years one_less level_zero a b; with_fields_def r n
let (rain_back @ total) (l : word list) : {u : unit | match rain_in l with Some r -> l === rain_words r && days_even (many r.cells) r.days | None -> true} =
  rain_in_def l;
  match l with
  | Word (Some least_years) :: s :: f :: Word (Some a) :: Word (Some b) :: r ->
    flag_back s; flag_back f;
    (match flag_in s, flag_in f with
      | Some one_less, Some level_zero -> let k = fieldless least_years one_less level_zero a b in fields_back k r; (match fields_in k r with Some n -> arguments_back least_years one_less level_zero a b n; rain_words_def n | None -> ())
      | _ -> ())
  | _ -> ()
let (cells_back @ total) (l : word list) : {u : unit | match cells_in l with Some q -> l === cells_words q && days_even (many q.each.cells) q.each.days | None -> true} =
  cells_in_def l;
  match l with
  | Word (Some least_years) :: s :: f :: h :: Word (Some fine) :: Word (Some a) :: Word (Some b) :: r ->
    flag_back s; flag_back f; flag_back h;
    (match flag_in s, flag_in f, flag_in h with
      | Some one_less, Some level_zero, Some all_needed ->
        let k = fieldless least_years one_less level_zero a b in fields_back k r; (match fields_in k r with Some n -> arguments_back least_years one_less level_zero a b n; cells_words_def { each = n; all_needed; fine } | None -> ())
      | _ -> ())
  | _ -> ()
let (lists_back @ total) (g : green_asked) (l : word list) :
    {u : unit | match lists_in g l with Some h -> l === lists_words h && pixels_even (many h.starts) h.pixels && h === { g with windows = h.windows; starts = h.starts; pixels = h.pixels } | None -> true} =
  lists_in_def g l;
  match lists_in g l with
  | Some h ->
    lists_words_def h; all_windows_back l;
    (match take_all_windows l with
      | Some w ->
        all_numbers_back w.behind_windows;
        (match take_all_numbers w.behind_windows with
          | Some s -> (match s.behind_numbers with Word (Some k) :: r -> let m = pixels_back (many s.numbers_) [] k r in onto_def [] m | _ -> ())
          | None -> ())
      | None -> ())
  | None -> ()
let (green_back @ total) (l : word list) : {u : unit | match green_in l with Some g -> l === green_words g && pixels_even (many g.starts) g.pixels | None -> true} =
  green_in_def l;
  match green_in l with
  | Some n ->
    green_words_def n; inside_back l;
    (match take_inside l with
      | Some i ->
        (match i.behind_inside with
          | u :: Word (Some lo) :: Word (Some hi) :: z :: c :: m :: p :: Word (Some least_values) :: f :: o :: x :: h :: Word (Some a) :: Word (Some b) :: r ->
            flag_back u; flag_back z; clouds_back c; flag_back m; flag_back p; flag_back f; flag_back o; gone_back x; flag_back h;
            (match flag_in u, flag_in z, clouds_in c, flag_in m, flag_in p with
              | Some green, Some zeroed, Some clouds, Some mean, Some leaves ->
                (match flag_in f, flag_in o, gone_in x, flag_in h with
                  | Some flat_zero, Some both_needed, Some gone, Some half_up ->
                    lists_back { inside = i.inside_; green; lo; hi; zeroed; clouds; mean; leaves; least_values; flat_zero; both_needed; gone; half_up; green_scale = { a; b }; windows = []; starts = []; pixels = [] } r
                  | _ -> ())
              | _ -> ())
          | _ -> ())
      | None -> ())
  | None -> ()
let (read_is_written @ total) (l : word list) : {u : unit | match reading l with Some n -> l === written n && is_even n | None -> true} =
  reading_def l;
  match reading l with
  | Some n -> written_def n; is_even_def n; (match l with Word (Some k) :: r -> if k = 1Z then rain_back r else if k = 2Z then green_back r else cells_back r | _ -> ())
  | None -> ()
