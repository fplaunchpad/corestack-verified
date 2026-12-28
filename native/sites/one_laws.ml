(* The second statement allows one list of fields for a file: the one of the definition. *)
open Number_spec
open Pixel_spec
open Question_spec
open Question_code
open Plain
open Layout_laws
open Sum_laws
open Rank_laws
open Winner_laws
open Pixel_laws

(* {1 Fields} *)

let (one_rounded @ total) (a : Bigint.t) (d : {d : Bigint.t | Bigint.( < ) 0Z d}) (f : {f : field | rounded f a d}) (g : {g : field | rounded g a d}) : {u : unit | f === g} =
  rounded_def f a d; rounded_def g a d; match f with Number m -> (match g with Number n -> nearest_one a d m n | _ -> ()) | _ -> ()
let (one_nothing @ total) (f : {f : field | is_nothing f}) (g : {g : field | is_nothing g}) : {u : unit | f === g} = is_nothing_def f; is_nothing_def g
let (one_number @ total) (v : Bigint.t) (f : {f : field | is_number f v}) (g : {g : field | is_number g v}) : {u : unit | f === g} = is_number_def f v; is_number_def g v
let rec (one_text @ total) (x : int list) (v : {v : int list | Names_plain.same_text v x}) (w : {w : int list | Names_plain.same_text w x}) : {u : unit | v === w} =
  Names_plain.same_text_def v x; Names_plain.same_text_def w x; match x with [] -> () | _ :: x -> (match v with [] -> () | _ :: v -> (match w with [] -> () | _ :: w -> one_text x v w))

let (one_share @ total) (b : bytes) (q : {q : question | accepted b q}) (k : {k : int | 0 <= k && k < maps q}) (f : {f : field | share_says b k f}) : {u : unit | f === share b (map_of b q k)} =
  tally_told b q k; share_told b q k; let g = share b (map_of b q k) in share_says_def b k f; share_says_def b k g; if pixels b k = 0 then one_nothing f g else one_rounded (Bigint.mul (of_map b k Counted) 1_000_000Z) (of_map b k Everything) f g
let (one_mean @ total) (b : bytes) (q : {q : question | accepted b q}) (k : {k : int | 0 <= k && k < maps q}) (f : {f : field | mean_says b k f}) : {u : unit | f === mean b (map_of b q k)} =
  tally_told b q k; mean_told b q k; let g = mean b (map_of b q k) in mean_says_def b k f; mean_says_def b k g;
  if Bigint.equal (of_map b k Tally) 0Z then one_nothing f g else one_rounded (of_map b k Product) (Bigint.mul (of_map b k Counted) 100Z) f g
let (one_smallest @ total) (b : bytes) (q : {q : question | accepted b q}) (k : {k : int | 0 <= k && k < maps q}) (unit_ : {d : Bigint.t | Bigint.( < ) 0Z d}) (f : {f : field | smallest_says b k unit_ f}) :
    {u : unit | f === smallest b (map_of b q k) unit_} =
  smallest_told b q k unit_; let g = smallest b (map_of b q k) unit_ in smallest_says_def b k unit_ f; smallest_says_def b k unit_ g; match ranked b k 0Z (pixels b k) with None -> one_nothing f g | Some v -> one_rounded v unit_ f g
let (one_percent @ total) (b : bytes) (q : {q : question | accepted b q}) (k : {k : int | 0 <= k && k < maps q}) (p : {p : Bigint.t | Bigint.( <= ) 0Z p && Bigint.( <= ) p 100Z}) (f : {f : field | percent_says b k p f}) :
    {u : unit | f === percentile b (map_of b q k) p} =
  percent_told b q k p; let g = percentile b (map_of b q k) p in percent_says_def b k p f; percent_says_def b k p g; let m = of_map b k Tally in
  if Bigint.equal m 0Z then one_nothing f g else begin
    let place = Bigint.mul p (Bigint.sub m 1Z) in let q = Bigint.div place 100Z in let r = Bigint.sub place (Bigint.mul 100Z q) in
    match ranked b k q (pixels b k), ranked b k (if Bigint.equal r 0Z then q else Bigint.add q 1Z) (pixels b k) with
    | Some v, Some w -> one_rounded (Bigint.add (Bigint.mul (Bigint.sub 100Z r) v) (Bigint.mul r w)) 10_000Z f g
    | _ -> () end
let (one_class @ total) (b : bytes) (k : int) (how : spoken) (f : {f : field | class_says b k how f}) (g : {g : field | class_says b k how g}) : {u : unit | f === g} =
  class_says_def b k how f; class_says_def b k how g;
  match leading b k (pixels b k) with
  | None -> one_nothing f g
  | Some c ->
    let t = table_at b k in if not (Names_plain.has_code t c) then one_nothing f g else match how with
      | As_code -> one_number c f g | As_water -> one_number (Names_plain.water_of c) f g
      | As_name -> (match f with Word v -> (match g with Word w -> one_text (Names_plain.code_name t c) v w | _ -> ()) | _ -> ())
let (one_way @ total) (b : bytes) (k : int) (f : {f : field | way_says b k f}) (g : {g : field | way_says b k g}) : {u : unit | f === g} =
  way_says_def b k f; way_says_def b k g;
  match leading b k (pixels b k) with
  | Some c -> one_number c f g
  | None -> if some_flat b k (pixels b k) then (match f with Word v -> (match g with Word w -> one_text (Names_plain.flat_word ()) v w | _ -> ()) | _ -> ()) else one_nothing f g

(* {1 One map}  The fields of [a] are those of the definition, and then the rest. *)

let rec (one_percents @ total) (b : bytes) (q : {q : question | accepted b q}) (k : {k : int | 0 <= k && k < maps q}) (l : {l : Bigint.t list | percents_fit l}) (a : field list) :
    {u : unit | match percents_say b k l a with None -> true | Some rest -> a === percentiles b (map_of b q k) l rest} =
  percents_fit_def l; percents_say_def b k l a;
  match l with
  | [] -> percentiles_def b (map_of b q k) l a
  | p :: later -> (match a with [] -> () | f :: a -> if percent_says b k p f then begin one_percent b q k p f; one_percents b q k later a; (match percents_say b k later a with None -> () | Some rest -> percentiles_def b (map_of b q k) l rest) end else ())
let (one_five @ total) (b : bytes) (q : {q : question | accepted b q}) (k : {k : int | 0 <= k && k < maps q}) (p : {p : int | (column q k).figure === Five p && match q with Figures (_, r) -> r = p | _ -> false}) (a : field list) :
    {u : unit | match map_says b k a with None -> true | Some rest -> a === figures b (Five p) (map_of b q k) rest} =
  let m = map_of b q k in map_says_def b k a; accepted_headed b q; shape_told b q; tally_told b q k; whole_percent b q p; percent_of_def p;
  match a with
  | n :: s :: e :: v :: c :: rest ->
    figures_def b (Five p) m rest; is_number_def n (of_map b k Tally);
    if share_says b k s then one_share b q k s else (); if mean_says b k e then one_mean b q k e else (); if smallest_says b k 1Z v then one_smallest b q k 1Z v else (); if percent_says b k (percent_of p) c then one_percent b q k (percent_of p) c else ()
  | _ -> ()
let (one_fourteen @ total) (b : bytes) (q : {q : question | accepted b q}) (k : {k : int | 0 <= k && k < maps q && (column q k).figure === Fourteen}) (a : field list) :
    {u : unit | match map_says b k a with None -> true | Some rest -> a === figures b Fourteen (map_of b q k) rest} =
  let m = map_of b q k in map_says_def b k a; accepted_headed b q; shape_told b q; limits_told b q k; limits_agree_def b q k; tally_told b q k; eleven_fit ();
  match a with
  | n :: s :: e :: later ->
    is_number_def n (of_map b k Tally); if share_says b k s then one_share b q k s else (); if mean_says b k e then one_mean b q k e else ();
    one_percents b q k (eleven ()) later; (match percents_say b k (eleven ()) later with None -> () | Some rest -> figures_def b Fourteen m rest)
  | _ -> ()
let (one_map @ total) (b : bytes) (q : {q : question | accepted b q}) (k : {k : int | 0 <= k && k < maps q}) (a : field list) :
    {u : unit | match map_says b k a with None -> true | Some rest -> a === figures b (column q k).figure (map_of b q k) rest} =
  let m = map_of b q k in let f = (column q k).figure in accepted_headed b q; shape_told b q; limits_told b q k; limits_agree_def b q k;
  match f with
  | Five p -> column_def q k; (match q with Figures (z, r) -> any_value_def (Five r) z; one_five b q k p a | _ -> ())
  | Fourteen -> one_fourteen b q k a
  | _ ->
    map_says_def b k a; coded_figure_def f;
    (match a with
     | [] -> ()
     | x :: rest ->
       figures_def b f m rest;
       (match f with
        | Mean -> if mean_says b k x then one_mean b q k x else ()
        | Mean_and_share -> (match rest with [] -> () | y :: more -> figures_def b f m more; if mean_says b k x then one_mean b q k x else (); if share_says b k y then one_share b q k y else ())
        | Distance -> if smallest_says b k 1_000Z x then one_smallest b q k 1_000Z x else ()
        | Way -> codes_here b q k; way_told b q k; if way_says b k x then one_way b k x (way b m) else ()
        | _ ->
          codes_here b q k; class_told b q k f; let how = match f with Code _ -> As_code | Water -> As_water | _ -> As_name in
          if class_says b k how x then one_class b k how x (class_field f (winner b m)) else ()))
let rec (one_maps @ total) (b : bytes) (q : {q : question | accepted b q}) (k : {k : int | 0 <= k && k <= maps q}) (a : {a : field list | maps_say b k a}) : {u : unit | a === all_figures b q k} =
  maps_say_def b k a; all_figures_def b q k; accepted_headed b q; shape_told b q; if k < maps q then begin one_map b q k a; (match map_says b k a with Some rest -> one_maps b q (k + 1) rest | None -> ()) end else ()
[@@decreases let k : int = k in let n : int = maps q in if 0 <= k && k < n then n - k else 0]
let (one_pixels @ total) (b : bytes) (a : {a : field list | pixels_say b a}) : {u : unit | a === Answer_spec.pixel_fields b} =
  Answer_spec.pixel_fields_def b; pixels_say_def b a; Refusal_laws.reason_told b;
  match a with [] -> () | f :: rest -> is_number_def f (reason b); (match read b with None -> () | Some q -> if refusal b q = 0 then begin accepted_def b q; maps_def q; one_maps b q 0 rest end else ())

(* {1 Codes} *)

let rec (one_flags @ total) (b : bytes) (t : int) (c : int) (a : {a : field list | Codes_plain.flags_say b t c a}) (z : {z : field list | Codes_plain.flags_say b t c z}) : {u : unit | a === z} =
  Codes_plain.flags_say_def b t c a; Codes_plain.flags_say_def b t c z;
  if 0 <= c && c <= 13 then begin
    if Names_plain.has_code t (Bigint.of_int c) then (match a with [] -> () | _ :: a -> (match z with [] -> () | _ :: z -> one_flags b t (c + 1) a z)) else one_flags b t (c + 1) a z end
  else ()
[@@decreases let a : int = c in if 0 <= a && a <= 13 then 14 - a else 0]
let (one_codes @ total) (b : bytes) (a : {a : field list | Codes_plain.codes_say b a}) (z : {z : field list | Codes_plain.codes_say b z}) : {u : unit | a === z} =
  Codes_plain.codes_say_def b a; Codes_plain.codes_say_def b z; let al = Codes_plain.alone_def in al a 1Z; al a 30Z; al a 2Z; al a 31Z; al a 32Z; al z 1Z; al z 30Z; al z 2Z; al z 31Z; al z 32Z;
  let t = Codes_plain.its_table b in
  match a with Number _ :: x -> (match z with Number _ :: y -> if Codes_plain.flags_say b t 0 x && Codes_plain.flags_say b t 0 y then one_flags b t 0 x y else () | _ -> ()) | _ -> ()
