(* A cleaned text has the words of the text with one space between each two. So two statements about names are the same. *)
open Name_spec
open Names_plain

(* The words of a text with spaces alone between them. *)
let[@def] rec parted (l : int list) : int list list =
  match l with
  | [] -> []
  | c :: later ->
    if c = 32 then parted later
    else match later with
      | [] -> [ [ c ] ]
      | d :: _ -> if d = 32 then [ c ] :: parted later else (match parted later with [] -> [ [ c ] ] | w :: more -> (c :: w) :: more)
let[@def] changed (l : int list) : int list = gaps_to_spaces (small_letters l)
let[@def] sign (c : int) : int = if is_gap (small c) then 32 else small c
let (sign_told @ total) (c : int) : {u : unit | in_word c = (sign c <> 32) && (not (in_word c) || sign c = low c)} = sign_def c; small_def c; is_gap_def (small c); in_word_def c; low_def c
let (changed_told @ total) (c : int) (later : int list) : {u : unit | changed (c :: later) === sign c :: changed later} =
  let l = c :: later in changed_def l; changed_def later; small_letters_def l; gaps_to_spaces_def (small_letters l); sign_def c
let rec (words_told @ total) (l : int list) : {u : unit | words l === parted (changed l)} =
  words_def l; parted_def (changed l);
  match l with
  | [] -> changed_def l; small_letters_def l; gaps_to_spaces_def (small_letters l)
  | c :: later ->
    words_told later; changed_told c later; sign_told c; begins_word_def later;
    (match later with [] -> changed_def later; small_letters_def later; gaps_to_spaces_def (small_letters later); words_def later | d :: more -> changed_told d more; sign_told d)

let[@def] rec put (w : int list) (rest : int list) : int list = match w with [] -> rest | c :: later -> c :: put later rest
let[@def] rec with_spaces (l : int list list) : int list = match l with [] -> [] | w :: later -> put w (match later with [] -> [] | _ :: _ -> 32 :: with_spaces later)
let[@def] starts_blank (l : int list) : bool = match l with [] -> false | c :: _ -> c = 32
let rec (parted_none @ total) (l : int list) : {u : unit | only_spaces l = (match parted l with [] -> true | _ -> false)} =
  only_spaces_def l; parted_def l; match l with [] -> () | c :: later -> parted_none later
(* What the last two steps of cleaning make of a text. *)
let rec (ends_told @ total) (l : int list) : {u : unit | one_space (no_end l) === (if starts_blank l && not (only_spaces l) then 32 :: with_spaces (parted l) else with_spaces (parted l))
    && (match no_end l with [] -> only_spaces l | c :: _ -> not (only_spaces l) && (match l with [] -> false | d :: _ -> c = d))} =
  no_end_def l; only_spaces_def l; starts_blank_def l; parted_def l; one_space_def []; with_spaces_def []; with_spaces_def (parted l); parted_none l;
  match l with
  | [] -> ()
  | c :: later ->
    ends_told later; starts_blank_def later; parted_none later; one_space_def (no_end l); with_spaces_def (parted later); parted_def later; only_spaces_def later;
    put_def [ c ] []; put_def [] []; put_def [ c ] (32 :: with_spaces (parted later)); put_def [] (32 :: with_spaces (parted later));
    (match parted later with [] -> () | w :: more -> let rest = (match more with [] -> [] | _ :: _ -> 32 :: with_spaces more) in put_def (c :: w) rest)
let rec (front_told @ total) (l : int list) : {u : unit | not (starts_blank (no_front l)) && parted (no_front l) === parted l} =
  no_front_def l; starts_blank_def (no_front l); parted_def l; match l with [] -> () | c :: later -> if c = 32 then front_told later else ()
let (clean_told @ total) (l : int list) : {u : unit | clean l === with_spaces (words l)} = clean_def l; words_told l; changed_def l; front_told (changed l); ends_told (no_front (changed l))

(* {1 The words can be read from the cleaned text} *)

let[@def] rec solid (w : int list) : bool = match w with [] -> true | c :: later -> c <> 32 && solid later
let[@def] rec all_solid (l : int list list) : bool = match l with [] -> true | w :: later -> solid w && (match w with [] -> false | _ -> true) && all_solid later
let rec (words_solid @ total) (l : int list) : {u : unit | all_solid (words l)} =
  words_def l; all_solid_def (words l); all_solid_def [];
  match l with [] -> () | c :: later -> words_solid later; all_solid_def (words later); in_word_def c; low_def c; solid_def [ low c ]; solid_def []; (match words later with [] -> () | w :: _ -> solid_def (low c :: w))
let rec (one_put @ total) (v : {v : int list | solid v}) (a : {a : int list | match a with [] -> true | c :: _ -> c = 32}) (w : {w : int list | solid w}) (b : {b : int list | match b with [] -> true | c :: _ -> c = 32}) :
    {u : unit | same_letters (put v a) (put w b) = (same_word v w && same_letters a b)} =
  put_def v a; put_def w b; solid_def v; solid_def w; same_word_def v w; same_letters_def (put v a) (put w b); same_letters_def a b; is_empty_def (put w b); is_empty_def b;
  match v with
  | c :: v -> (match w with d :: w -> one_put v a w b | [] -> ())
  | [] -> ()
let rec (one_reading @ total) (v : {v : int list list | all_solid v}) (w : {w : int list list | all_solid w}) : {u : unit | same_letters (with_spaces v) (with_spaces w) = same_words v w} =
  all_solid_def v; all_solid_def w; with_spaces_def v; with_spaces_def w; same_words_def v w; same_letters_def [] (with_spaces w); is_empty_def (with_spaces w);
  match v with
  | [] -> (match w with [] -> () | y :: rest -> put_def y (match rest with [] -> [] | _ :: _ -> 32 :: with_spaces rest))
  | x :: more ->
    let a = (match more with [] -> [] | _ :: _ -> 32 :: with_spaces more) in
    (match w with
     | [] -> put_def x a; same_letters_def (put x a) []; is_empty_def []
     | y :: rest ->
       let b = (match rest with [] -> [] | _ :: _ -> 32 :: with_spaces rest) in one_put x a y b; one_reading more rest; same_letters_def a b; is_empty_def b; is_empty_def [];
       same_words_def more rest)
let (blank_told @ total) (r : int list option) : {u : unit | blank r = is_blank r} =
  blank_def r; is_blank_def r; match r with None -> () | Some l -> clean_told l; words_solid l; with_spaces_def (words l); is_empty_def (clean l);
    (match words l with [] -> () | w :: later -> all_solid_def (words l); put_def w (match later with [] -> [] | _ :: _ -> 32 :: with_spaces later))
let (same_told @ total) (r : int list option) (s : int list option) : {u : unit | same_name r s = is_same r s} =
  same_name_def r s; is_same_def r s; match r with None -> () | Some a -> (match s with None -> () | Some b -> clean_told a; clean_told b; words_solid a; words_solid b; one_reading (words a) (words b))
(* Two rows of words are found the same when they are. *)
let rec (word_equal @ total) (v : int list) (w : int list) : {u : unit | same_word v w = (v === w)} = same_word_def v w; match v with [] -> () | _ :: v -> (match w with [] -> () | _ :: w -> word_equal v w)
let rec (words_equal @ total) (v : int list list) (w : int list list) : {u : unit | same_words v w = (v === w)} =
  same_words_def v w; match v with [] -> () | c :: v -> (match w with [] -> () | d :: w -> word_equal c d; words_equal v w)
