(* What the program writes, from the characters of the input, in the words of the plain files. *)
open Spec
open Small_spec
open Questions
open Areas_spec
open Text_spec
open Plain
open Plain_years
open Agree_z
open Agree_years
open Agree_scores
open Told_small
open Told_pixel
open Told_numbers
open Told_text
open Plain_areas
open Told_areas
module View = Vox_string_view

let rec (join @ total) (a : Digits.text) (b : Digits.text) : {t : Digits.text | t === append a b} =
  ghost_ (append_def a b); match a with [] -> b | c :: later -> c :: join later b

(* {1 The program ends, and its pieces are the output} *)

let rec (pieces @ total) (s : string) (p : {p : Program.place | Program.is_work (View.contents s) p.Program.work} @ unique) :
    {t : Digits.text | t === Program.to_come (View.contents s) p.Program.work} =
  match Program.next s p with
  | Program.Done -> []
  | Program.Piece (t, later) -> let more = pieces s later in join t more
[@@decreases Program.left (View.length s) p.Program.work]

(* All that run.ml gets when it asks for every piece. *)
let (all_pieces @ total) (c : command) (s : string) : {t : Digits.text | t === output c (View.contents s)} = pieces s (Program.first c s)

(* {1 A line of questions} *)

let[@def] refused_text (l : int list) : Digits.text = append [114; 101; 102; 117; 115; 101; 100; 32] (joined l)   (* "refused " *)

(* The reason holds for the question, and none with a smaller number. [t] is any year, [other] any reason, and [at] the year that the proof names. *)
let[@def] reason_holds (q : question) (why : int) (at : int) (other : int) (t : int) =
  match q with
  | Pixel p -> pixel_wrong p why at && (why <= other || not (pixel_wrong p other t))
  | Water w -> water_wrong w why at && (why <= other || not (water_wrong w other t))
  | Fires f -> fires_wrong f why at && (why <= other || not (fires_wrong f other t))

let[@def] no_reason (q : question) (other : int) (t : int) =
  match q with Pixel p -> not (pixel_wrong p other t) | Water w -> not (water_wrong w other t) | Fires f -> not (fires_wrong f other t)

(* The numbers [l] of the answer: for a pixel year [t], number [m] of it, and every fraction [u] / [v]; for the water month [t]; for the fires year [t]. *)
let[@def] numbers_say (q : question) (w : int list) (l : int list) (t : int) (m : int) (u : Bigint.t) (v : Bigint.t) =
  match q, w with
  | Pixel p, format :: words -> let a = answer p in format = 1 && stands words p t && pixel_says p a t u v && answer_stands l a p.years p.last t m
  | Water w, format :: years :: r -> format = 2 && years = w.n_years && two_stand r w.n_rain w.rain w.n_pet w.pet t && has_length l (12 * w.n_years + 6) && (t < 1 || 12 * w.n_years + 6 < t || month_says (value w.rain t) (value w.pet t) (value l t))
  | Fires f, format :: blank :: r -> format = 3 && blank = f.blank && two_stand r f.n_power f.power f.n_days f.days t && has_length l 3 && mean_says f.blank f.n_power 100Z f.power (value l 1) && largest_says f.power f.n_power (value l 2) t && mean_says f.blank f.n_power 1000Z f.days (value l 3)
  | _ -> false

(* [text] is a line without its line feed, and [out] what is written for it. [other_q] is any question. *)
let[@def] line_says (text : Digits.text) (out : Digits.text) (at : int) (t : int) (m : int) (u : Bigint.t) (v : Bigint.t) (other : int) (other_q : question) : bool @ ghost = ghost_ (
  let cut = Characters.cut text in
  if Characters.some_bad cut then out === refused_text [1]
  else
    let w = Characters.values cut in
    match read w with
    | None -> out === refused_text [2] && (not (sizes_right other_q) || not (words_of other_q === w))
    | Some q ->
      words_of q === w && sizes_right q
      && (match reply q with
          | Refused why -> out === refused_text [why] && reason_holds q why at other t
          | Numbers l -> no_reason q other t && numbers_say q w l t m u v && neat 0 out && all_numbers (Digits.numbers Digits.Between out) === Some l))

let (refusal_is @ total) (l : int list) : {u : unit | refusal l === refused_text l} =
  refusal_def l; refused_text_def l; let r = joined l in
  append_def [114; 101; 102; 117; 115; 101; 100; 32] r; append_def [101; 102; 117; 115; 101; 100; 32] r; append_def [102; 117; 115; 101; 100; 32] r; append_def [117; 115; 101; 100; 32] r;
  append_def [115; 101; 100; 32] r; append_def [101; 100; 32] r; append_def [100; 32] r; append_def [32] r; append_def [] r

let (reason_at @ total) (q : question) (other : int) (t : int) : {at : int | not (sizes_right q) || (match reply q with Refused why -> reason_holds q why at other t | Numbers _ -> no_reason q other t)} =
  ghost_ (reply_def q; sizes_right_def q; no_reason_def q other t);
  if not (sizes_right q) then 1
  else match q with
  | Pixel p -> if fault p = 0 then begin ghost_ (pixel_first p other t); 1 end
    else begin let at = pixel_reason p in ghost_ (reason_holds_def q (fault p) at other t; if other < fault p then pixel_first p other t else ()); at end
  | Water w -> if water_fault w = 0 then begin ghost_ (water_first w other t); 1 end
    else begin let at = water_reason w in ghost_ (reason_holds_def q (water_fault w) at other t; if other < water_fault w then water_first w other t else ()); at end
  | Fires f -> if fires_fault f = 0 then begin ghost_ (fires_first f other t); 1 end
    else begin let at = fires_reason f in ghost_ (reason_holds_def q (fires_fault f) at other t; if other < fires_fault f then fires_first f other t else ()); at end

let (numbers_hold @ total) (q : {q : question | sizes_right q}) (l : {l : int list | reply q === Numbers l}) (t : int) (m : int) (u : Bigint.t) (v : Bigint.t) :
    {x : unit | numbers_say q (words_of q) l t m u v && (match l with [] -> false | _ -> true)} = ghost_ (
  reply_def q; sizes_right_def q; numbers_say_def q (words_of q) l t m u v; words_of_def q;
  match q with
  | Pixel p -> pixel_sizes_def p; pixel_stands p t; pixel_answer p t m u v; ranges p; answer_stands_def l (answer p) p.years p.last t m; has_length_def l (p.years + 6 * p.last + 7)
  | Water w ->
    water_sizes_def w; water_fault_def w; two_places w.n_rain w.rain w.n_pet w.pet t; let n = 12 * w.n_years + 6 in balance_is w.rain w.pet n (if 1 <= t && t <= n then t else 1); has_length_def l n
  | Fires f ->
    fires_sizes_def f; fires_fault_def f; two_places f.n_power f.power f.n_days f.days t; flag_def f.blank; fire_figures_def f; wider 0 366 10_000_000 f.days;
    mean_is f.blank f.n_power 100 f.power; mean_is f.blank f.n_power 1000 f.days; largest_is f.power f.n_power t;
    let a = mean f.blank f.n_power 100 f.power in let b = largest f.power in let c = mean f.blank f.n_power 1000 f.days in
    value_def [a; b; c] 1; value_def [a; b; c] 2; value_def [a; b; c] 3; value_def [b; c] 1; value_def [b; c] 2; value_def [c] 1;
    has_length_def [a; b; c] 3; has_length_def [b; c] 2; has_length_def [c] 1; has_length_def [] 0)

(* The answer to every line. The year of a value that is wrong comes with it. *)
let (line_told @ total) (text : Digits.text) (t : int) (m : int) (u : Bigint.t) (v : Bigint.t) (other : int) (other_q : question) :
    {at : int | line_says text (line text) at t m u v other other_q} =
  let w = Program.numbers_in text in
  let q = (match w with None -> None | Some w -> read w) in
  let at = (match q with None -> 1 | Some q -> reason_at q other t) in
  ghost_ (
    numbers_told text; line_def text; said_def w; as_text_def (said w); refusal_is [1]; refusal_is [2]; line_says_def text (line text) at t m u v other other_q;
    match w with
    | None -> ()
    | Some w ->
      read_was w; (if sizes_right other_q then read_back other_q else ());
      match read w with
      | None -> ()
      | Some q -> (match reply q with Refused why -> refusal_is [why] | Numbers l -> numbers_hold q l t m u v; joined_told l));
  at

(* {1 A whole input of questions}  The output is made of pieces, one for each line of the input and in the order of the lines, and
   nothing stands before, between or behind them. *)

let[@def] rec nth_text (l : Digits.text list) (i : int) : Digits.text option = match l with [] -> None | w :: later -> if i <= 0 then Some w else nth_text later (i - 1)

let[@def] rec end_to_end (l : Digits.text list) : Digits.text = match l with [] -> [] | w :: later -> append w (end_to_end later)

(* [b] is the input and [out] all that is written for it, in the pieces [pieces]. *)
let[@def] answers_say (b : characters) (l : Digits.text list) (pieces : Digits.text list) (out : Digits.text) (i : int) (at : int) (t : int) (m : int) (u : Bigint.t) (v : Bigint.t) (other : int) (other_q : question) : bool @ ghost = ghost_ (
  cut_into b l && out === end_to_end pieces
  && (match nth_text l i, nth_text pieces i with Some w, Some piece -> line_says w piece at t m u v other other_q | None, None -> true | _ -> false))

let[@def] rec pieces_of (l : Digits.text list) : Digits.text list = match l with [] -> [] | w :: later -> line w :: pieces_of later

let rec (pieces_are @ total) (l : Digits.text list) (i : amount) : {x : unit | answers l === end_to_end (pieces_of l) && nth_text (pieces_of l) i === (match nth_text l i with Some w -> Some (line w) | None -> None)} =
  answers_def l; pieces_of_def l; end_to_end_def (pieces_of l); nth_text_def l i; nth_text_def (pieces_of l) i;
  match l with [] -> () | _ :: later -> pieces_are later (if i = 0 then 0 else i - 1)

(* For every input, line [i] of it, and all that [line_told] takes. *)
let (answers_told @ total) (b : characters) (i : amount) (t : int) (m : int) (u : Bigint.t) (v : Bigint.t) (other : int) (other_q : question) :
    {at : int | answers_say b (lines_from b 0) (pieces_of (lines_from b 0)) (output Answers b) i at t m u v other other_q} =
  let l = lines_from b 0 in
  let at = (match nth_text l i with Some w -> line_told w t m u v other other_q | None -> 1) in
  ghost_ (output_def Answers b; cut_told b; pieces_are l i; answers_say_def b l (pieces_of l) (output Answers b) i at t m u v other other_q); at

(* {1 A whole map} *)

(* The numbers of a line, from its pieces. *)
let[@def] numbers_of (text : Digits.text) : int list option = let cut = Characters.cut text in if Characters.some_bad cut then None else Some (Characters.values cut)

let rec (nth_numbers @ total) (l : Digits.text list) (i : amount) : {x : unit | nth_line (numbers l) i === (match nth_text l i with None -> None | Some w -> Some (numbers_of w))} =
  numbers_def l; nth_text_def l i; nth_line_def (numbers l) i;
  match l with [] -> () | w :: later -> if i = 0 then begin numbers_told w; numbers_of_def w end else nth_numbers later (i - 1)

let rec (many_texts @ total) (b : characters) (i : {i : int | 0 <= i && i <= Iarray.length b}) : {n : int | 0 <= n && n <= Iarray.length b - i && many (numbers (lines_from b i)) n} =
  let l = ghost_ (lines_from b i) in
  ghost_ (lines_from_def b i; numbers_def l; end_is b i; many_def (numbers l) 0; numbers_def []; many_def [] 0);
  if i < Iarray.length b then begin
    let e = line_end b i in
    let n = if e < Iarray.length b then 1 + many_texts b (e + 1) else 1 in
    ghost_ (many_def (numbers l) n); n
  end else 0
[@@decreases let i : int = i in Iarray.length b - i]

(* The first line is two numbers in their ranges. *)
let[@def] header_right (w : int list option) (sheds : int) (last : int) =
  match w with Some l -> value l 1 = sheds && value l 2 = last && has_length l 2 && 1 <= sheds && sheds <= 1_000_000 && 1 <= last && last <= 60 | None -> false

(* [out] is what is written for the input [b], a map [m] with the lines [l]. Pixel [i] is line [i] + 1, both counted from 0. [k], [t] and [j] are a watershed, a year and a column.
   [n] is how many pixels there are, [at] is the year of a wrong value, and [p] any pixel. A number of a line is that of the user, counted from 1.
   For a refused line, [i] is any line above it. [other] is any reason: none holds for a pixel that is accepted, and for the refused line none whose turn comes before. *)
let[@def] map_says (b : characters) (l : Digits.text list) (m : map) (out : Digits.text) (n : int) (i : int) (k : int) (t : int) (j : int) (at : int) (other : int) (p : pixel) : bool @ ghost = ghost_ (
  let head = (match l with [] -> None | w :: _ -> numbers_of w) in
  cut_into b l &&
  match m with
  | Map (sheds, last, c) ->
    header_right head sheds last && out === sheds_of c sheds last 1
    && (match nth_text l (i + 1), nth_cell c i with Some w, Some c -> accepted sheds last (numbers_of w) c t && not (line_wrong sheds last (numbers_of w) other t p) | None, None -> true | _ -> false)
    && (match l with [] -> false | _ :: later -> many (numbers later) n && Bigint.( <= ) (land_above (numbers later) n 0Z) 1_000_000_000_000_000_000Z)
    && (last < t || (row_says c k t j (row c k t) && neat 0 (joined (row c k t)) && all_numbers (Digits.numbers Digits.Between (joined (row c k t))) === Some (row c k t) && Parts.add_to_whole c k t))
  | No_map (line, why) ->
    out === refused_text [line; why]
    && (if line = 1 then (match l with [] -> why = 20 | w :: _ -> if Characters.some_bad (Characters.cut w) then why = 1 else why = 20 && not (header_right head (value (Characters.values (Characters.cut w)) 1) (value (Characters.values (Characters.cut w)) 2)))
        else
          (match head with
           | Some [sheds; last] ->
             header_right head sheds last && 2 <= line
             && (match l with
                 | [] -> false
                 | _ :: later ->
                   let above = land_above (numbers later) (line - 2) 0Z in let with_it = land_above (numbers later) (line - 1) 0Z in
                   Bigint.( <= ) above 1_000_000_000_000_000_000Z
                   && (match nth_text later (line - 2) with
                       | Some w -> if why = 24 then Bigint.( < ) 1_000_000_000_000_000_000Z with_it && not (line_wrong sheds last (numbers_of w) other t p) else line_wrong sheds last (numbers_of w) why at p && (turn why <= turn other || not (line_wrong sheds last (numbers_of w) other t p))
                       | None -> false)
                   && (line - 2 <= i || (match nth_text later i with Some w -> not (line_wrong sheds last (numbers_of w) other t p) | None -> false)))
           | _ -> false)))

let (two_is @ total) (w : int list) : {x : unit | has_length w 2 = (match w with [_; _] -> true | _ -> false) && (match w with [a; b] -> value w 1 = a && value w 2 = b | _ -> true)} =
  value_def w 1; value_def w 2; has_length_def w 2;
  match w with [] -> () | _ :: a -> has_length_def a 1; value_def a 1; (match a with [] -> () | _ :: b -> has_length_def b 0)

(* The year of a wrong value, and how many pixels the map has. *)
type found_at = { year : int; pixels : int }

let (map_told @ total) (b : {b : characters | Iarray.length b <= 1_000_000_000_000_000}) (i : {i : amount | i < 1_000_000_000_000_000}) (k : int) (t : year) (j : column) (other : int) (p : pixel) :
    {r : found_at | map_says b (lines_from b 0) (map_of (numbers (lines_from b 0))) (output Areas b) r.pixels i k t j r.year other p} =
  let l = lines_from b 0 in let m = map_of (numbers l) in
  ghost_ (output_def Areas b; map_text_def m; map_of_def (numbers l); numbers_def l);
  let at = (match l, m with
    | head :: later, No_map (line, why) ->
      if line <= 1 then 1
      else (match numbers_of head with
        | Some [sheds; last] ->
          (match nth_text later (line - 2) with
           | Some w -> let w = numbers_of w in (match cell_of sheds last w with Wrong _ -> if 1 <= last && last <= 60 then refused_is sheds last w p else 1 | Cell _ -> 1)
           | None -> 1)
        | _ -> 1)
    | _ -> 1) in
  let n = many_texts b 0 in
  let pixels = if n = 0 then 0 else n - 1 in
  ghost_ (
    let out = output Areas b in map_says_def b l m out pixels i k t j at other p; cut_told b;
    match l with
    | [] -> refusal_is [1; 20]
    | head :: later ->
      numbers_told head; numbers_of_def head; nth_text_def l (i + 1);
      many_def (numbers l) n; let w = numbers_of head in let rest = numbers later in
      (match w with Some w -> two_is w; header_right_def (Some w) (value w 1) (value w 2) | None -> ());
      match m with
      | Map (sheds, last, c) ->
        header_right_def w sheds last; cells_told sheds last rest pixels 2 0Z i t; nth_numbers later i; rows_told c sheds last 1 1; sheds_of_def c sheds last 1;
        above_all rest pixels; land_above_is sheds last rest pixels 2 0Z pixels;
        (match nth_text later i with Some w -> accepted_is sheds last (numbers_of w) t; nothing_wrong sheds last (numbers_of w) other t p | None -> ());
        (if t <= last then begin row_told c k t j; joined_told (row c k t); row_def c k t; Sums.parts_told t c k end else ())
      | No_map (line, why) ->
        refusal_is [line; why];
        (match w with
         | Some [sheds; last] ->
           header_right_def w sheds last;
           if 1 <= sheds && sheds <= 1_000_000 && 1 <= last && last <= 60 then begin
             bad_told sheds last rest pixels 2 0Z;
             let q = line - 2 in let some = above rest q in
             nth_numbers later q; above_many rest pixels q; land_above_is sheds last rest pixels 2 0Z q; land_next rest q 0Z;
             (match nth_text later q with
              | Some v -> let v = numbers_of v in (match cell_of sheds last v with
                  | Wrong y -> why_range sheds last v; first_wrong sheds last v other t p
                  | Cell d -> nothing_wrong sheds last v other t p; accepted_is sheds last v 1; accepted_def sheds last v d 1; (match v with Some (a :: r) -> value_def (a :: r) 2; value_def r 1 | _ -> ()))
              | None -> ());
             cells_told sheds last some q 2 0Z i 1;
             if i < q then begin
               above_nth rest q i; is_there some q i; nth_numbers later i;
               match nth_text later i with Some v -> nothing_wrong sheds last (numbers_of v) other t p | None -> ()
             end else ()
           end else ()
         | _ -> ()));
  { year = at; pixels }
