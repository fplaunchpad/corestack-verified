(* The words of the members of a question, whatever their order: each says its number at its place, and each cell of the raster stands at its own. *)
open Bigint
open Word_spec
open Token_spec
open Json_spec
open Plain
open Place_laws
open Json_plain

(* {1 Lengths} *)

let rec (row_many @ total) (k : t) (w : t option list) : {u : unit | length_from k w = k + row_length w && 0Z <= row_length w} = length_from_def k w; row_length_def w; match w with [] -> () | _ :: r -> row_many (k + 1Z) r
let (row_is @ total) (w : t option list) : {u : unit | length w = row_length w && 0Z <= row_length w} = length_def w; row_many 0Z w
let rec (rows_many @ total) (k : t) (l : t option list list) : {u : unit | length_from k l = k + number_of_rows l && 0Z <= number_of_rows l} = length_from_def k l; number_of_rows_def l; match l with [] -> () | _ :: r -> rows_many (k + 1Z) r
let rec (members_many @ total) (k : t) (l : member list) :
    {u : unit | length_from k l = k + (times 0Z l + times 1Z l + times 2Z l + times 3Z l + times 4Z l + times 5Z l + times 6Z l) && 0Z <= times 0Z l && 0Z <= times 1Z l && 0Z <= times 2Z l && 0Z <= times 3Z l && 0Z <= times 4Z l && 0Z <= times 5Z l && 0Z <= times 6Z l} =
  length_from_def k l; times_def 0Z l; times_def 1Z l; times_def 2Z l; times_def 3Z l; times_def 4Z l; times_def 5Z l; times_def 6Z l; match l with [] -> () | m :: r -> kind_of_def m; members_many (k + 1Z) r
let rec (long_is @ total) (n : t) (rows : t option list list) : {u : unit | all_long n rows === rows_have n rows} = all_long_def n rows; rows_have_def n rows; match rows with [] -> () | w :: r -> row_is w; long_is n r
let (width_is @ total) (rows : t option list list) : {u : unit | width_of rows = first_length rows && 0Z <= first_length rows && length rows = number_of_rows rows && 0Z <= number_of_rows rows} =
  width_of_def rows; first_length_def rows; length_def rows; rows_many 0Z rows; match rows with [] -> () | w :: _ -> row_is w

(* {1 What is sorted out} *)

let rec (sorted_is @ total) (l : member list) :
    {u : unit | let s = sorted_out l in s.kind === (1Z <= times 0Z l) && (s.raster === None) === (times 1Z l = 0Z) && (s.lowest === None) === (times 2Z l = 0Z) && (s.how_far === None) === (times 3Z l = 0Z) && (s.ties === None) === (times 4Z l = 0Z)
      && (s.up === None) === (times 5Z l = 0Z) && (s.down === None) === (times 6Z l = 0Z)} =
  sorted_out_def l; members_many 0Z l; times_def 0Z l; times_def 1Z l; times_def 2Z l; times_def 3Z l; times_def 4Z l; times_def 5Z l; times_def 6Z l; match l with [] -> () | m :: r -> kind_of_def m; sorted_is r; members_many 0Z r
let[@def] rec stands_in (m : member) (l : member list) : bool @ ghost = ghost_ (match l with [] -> false | x :: r -> x === m || stands_in m r)
let rec (counted @ total) (m : member) (l : member list) : {u : unit | not (stands_in m l) || 1Z <= times (kind_of m) l} = ghost_ (
  stands_in_def m l; let k = kind_of m in times_def k l; kind_of_def m; match l with [] -> () | _ :: r -> members_many 0Z r; counted m r)
let[@def] says (s : sorted) (m : member) : bool @ ghost = ghost_ (
  match m with Kind -> s.kind | Raster v -> s.raster === Some v | Lowest v -> s.lowest === Some v | Reaches v -> s.how_far === Some v | Ties v -> s.ties === Some v | Up v -> s.up === Some v | Down v -> s.down === Some v)
let rec (member_says @ total) (m : member) (l : {l : member list | stands_in m l && times (kind_of m) l = 1Z}) : {u : unit | says (sorted_out l) m} = ghost_ (
  stands_in_def m l; times_def (kind_of m) l; sorted_out_def l; says_def (sorted_out l) m; kind_of_def m;
  match l with [] -> () | x :: r -> kind_of_def x; counted m r; members_many 0Z r; says_def (sorted_out r) m; if x === m then () else member_says m r)
let rec (even_is @ total) (l : {l : member list | times 1Z l <= 1Z}) : {u : unit | all_even l === (match (sorted_out l).raster with None -> true | Some rows -> rows_have (first_length rows) rows)} =
  all_even_def l; times_def 1Z l; sorted_out_def l; match l with [] -> () | m :: r -> kind_of_def m; sorted_is r; members_many 0Z r; even_is r
(* The seven words in front and the raster behind them, when the question is whole, and no word else. *)
let (gathered_is @ total) (l : member list) :
    {u : unit | let s = sorted_out l in if is_whole l then
        (match s.raster, s.lowest, s.how_far, s.ties with
          | Some rows, Some low, Some reach, Some tie ->
            (match s.up, s.down with
              | Some a, Some b -> rows_have (first_length rows) rows && gathered l === Word (Some low) :: Word reach :: Word (Some tie) :: Word (Some a) :: Word (Some b) :: Word (Some (first_length rows)) :: Word (Some (number_of_rows rows)) :: cell_words rows
              | _ -> false)
          | _ -> false)
      else gathered l === []} =
  is_whole_def l; once_each_def l; gathered_def l; length_def l; members_many 0Z l; sorted_is l; (if times 1Z l <= 1Z then even_is l else ()); match (sorted_out l).raster with Some rows -> width_is rows; long_is (first_length rows) rows | None -> ()

(* {1 The cells by their places} *)

let rec (row_stands @ total) (w : t option list) (l : word list) (i : {i : t | 0Z <= i}) :
    {u : unit | word_at (row_words w l) i === (if i < row_length w then in_row w i else word_at l (i - row_length w)) && amount (row_words w l) = row_length w + amount l && 0Z <= row_length w} =
  row_words_def w l; row_length_def w; in_row_def w i; let r = row_words w l in word_at_def r i; amount_def r; word_at_def l i;
  match w with [] -> () | _ :: s -> row_is s; if i = 0Z then begin row_stands s l 0Z end else row_stands s l (i - 1Z)
let rec (cells_stand @ total) (n : {n : t | 0Z <= n}) (rows : {r : t option list list | rows_have n r}) (x : {x : t | 0Z <= x && x < n}) (y : {y : t | 0Z <= y && y < number_of_rows rows}) : {u : unit | word_at (cell_words rows) (y * n + x) === in_rows rows x y} =
  cell_words_def rows; rows_have_def n rows; number_of_rows_def rows; in_rows_def rows x y; let _ : {u : unit | 0Z <= y * n} = () in
  match rows with [] -> () | w :: r -> row_stands w (cell_words r) (y * n + x); if y = 0Z then () else begin let _ : {u : unit | n <= y * n && y * n + x - n = (y - 1Z) * n + x} = () in cells_stand n r x (y - 1Z) end
let rec (cells_amount @ total) (n : {n : t | 0Z <= n}) (rows : {r : t option list list | rows_have n r}) : {u : unit | amount (cell_words rows) = n * number_of_rows rows} =
  cell_words_def rows; rows_have_def n rows; number_of_rows_def rows; amount_def []; match rows with [] -> () | w :: r -> row_stands w (cell_words r) 0Z; cells_amount n r
let (seventh @ total) (l : word list) (r : {r : word list | match l with _ :: _ :: _ :: _ :: _ :: _ :: _ :: q -> q === r | _ -> false}) (i : {i : t | 0Z <= i}) : {u : unit | word_at l (7Z + i) === word_at r i} =
  word_at_def l (7Z + i); word_at_def r i; match l with [] -> () | _ :: l -> word_at_def l (6Z + i); (match l with [] -> () | _ :: l -> word_at_def l (5Z + i); (match l with [] -> () | _ :: l -> word_at_def l (4Z + i); (match l with [] -> () | _ :: l -> word_at_def l (3Z + i);
    (match l with [] -> () | _ :: l -> word_at_def l (2Z + i); (match l with [] -> () | _ :: l -> word_at_def l (1Z + i); (match l with [] -> () | _ :: l -> word_at_def l i))))))
(* What a member of a whole question says of the words. *)
let[@def] says_words (m : member) (l : word list) : bool @ ghost = ghost_ (
  match m with
  | Kind -> true | Lowest v -> word_at l 0Z === Word (Some v) | Reaches v -> word_at l 1Z === Word v | Ties v -> word_at l 2Z === Word (Some v) | Up v -> word_at l 3Z === Word (Some v) | Down v -> word_at l 4Z === Word (Some v)
  | Raster rows -> word_at l 5Z === Word (Some (first_length rows)) && word_at l 6Z === Word (Some (number_of_rows rows)) && amount l = 7Z + first_length rows * number_of_rows rows)
let (places_told @ total) (l : {l : member list | is_whole l}) (m : {m : member | stands_in m l}) : {u : unit | says_words m (gathered l)} = ghost_ (
  is_whole_def l; once_each_def l; gathered_is l; kind_of_def m; member_says m l; let w = gathered l in says_words_def m w; says_def (sorted_out l) m; Rule_laws.front_is w;
  match (sorted_out l).raster with Some rows -> width_is rows; cells_amount (first_length rows) rows | None -> ())
let (cell_told @ total) (l : {l : member list | is_whole l}) (rows : {r : t option list list | stands_in (Raster r) l}) (x : {x : t | 0Z <= x && x < first_length rows}) (y : {y : t | 0Z <= y && y < number_of_rows rows}) :
    {u : unit | word_at (gathered l) (7Z + (y * first_length rows + x)) === in_rows rows x y} = ghost_ (
  is_whole_def l; once_each_def l; gathered_is l; let m = Raster rows in kind_of_def m; member_says m l; says_def (sorted_out l) m; let n = first_length rows in cells_stand n rows x y; let _ : {u : unit | 0Z <= y * n} = () in seventh (gathered l) (cell_words rows) (y * n + x))
(* The words of a whole question are a question by rule_plain.ml, and there are no words when it is not whole. *)
let rec (row_even @ total) (w : t option list) (l : word list) : {u : unit | Rule_plain.odd_words (row_words w l) = Rule_plain.odd_words l} = row_words_def w l; Rule_plain.odd_words_def (row_words w l); match w with [] -> () | _ :: r -> row_even r l
let rec (cells_even @ total) (rows : t option list list) : {u : unit | Rule_plain.odd_words (cell_words rows) = 0Z} = cell_words_def rows; Rule_plain.odd_words_def []; match rows with [] -> () | w :: r -> row_even w (cell_words r); cells_even r
let rec (ties_within @ total) (l : {l : member list | Json_laws.are_members l}) : {u : unit | match (sorted_out l).ties with Some v -> 0Z <= v && v <= 2Z | None -> true} =
  Json_laws.are_members_def l; sorted_out_def l; match l with [] -> () | m :: r -> Json_laws.is_member_def m; ties_within r
let (whole_is_question @ total) (l : {l : member list | Json_laws.are_members l}) : {u : unit | Rule_plain.is_question (gathered l) === is_whole l} =
  let w = gathered l in gathered_is l; Rule_plain.is_question_def w;
  if is_whole l then begin
    let s = sorted_out l in ties_within l; Rule_laws.front_is w; Rule_plain.wide_def w; Rule_plain.high_def w; is_number_def w 0Z; is_number_def w 2Z; is_number_def w 3Z; is_number_def w 4Z; is_number_def w 5Z; is_number_def w 6Z;
    number_at_def w 2Z; number_at_def w 5Z; number_at_def w 6Z; outside_def 0Z (number_at w 2Z) 2Z;
    match s.raster with
    | None -> ()
    | Some rows ->
      width_is rows; let n = first_length rows in cells_amount n rows; cells_even rows
  end else begin is_number_def [] 0Z; word_at_def [] 0Z end
