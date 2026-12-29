(* Section 5: the answer of side_spec.ml is right by side_plain.ml, and no other is. *)
open Bigint
open Word_spec
open Cell_spec
open Side_spec
open Plain
open Side_plain
open Place_laws

let (side_told @ total) (l : word list) : {u : unit | let a = side_reply l in settled (side_question l) (side_argument l) false (side_range l) (side_says l a) a} =
  let a = side_reply l in settled_def (side_question l) (side_argument l) false (side_range l) (side_says l a) a;
  side_reply_def l; side_question_def l; side_argument_def l; side_range_def l; side_says_def l a; answer_is a; size_def [];
  amount_up l; rest_at_def l 0Z; step l 0Z; step l 1Z; step l 2Z; step l 3Z; step l 4Z; step l 5Z; step l 6Z; step l 7Z; step l 8Z; step l 9Z; step l 10Z; amount_rest l (if 10Z <= amount l then 10Z else 0Z); amount_def [];
  match l with
  | [ _; _; x; x'; y; y'; px; px'; py; py' ] ->
    argument_is l 1Z 0Z 1Z; cell_is l 2Z (-180_000_000_000Z) 180_000_000_000Z; cell_is l 6Z (-180_000_000_000Z) 180_000_000_000Z; cell_is l 4Z (-90_000_000_000Z) 90_000_000_000Z; cell_is l 8Z (-90_000_000_000Z) 90_000_000_000Z;
    let x = cell_of x x' in let y = cell_of y y' in let px = cell_of px px' in let py = cell_of py py' in
    is_longitude_def x; is_longitude_def px; is_latitude_def y; is_latitude_def py;
    if side_argument l || side_range l then () else begin
      num_is l 2Z x; num_is l 4Z y; num_is l 6Z px; num_is l 8Z py;
      let c = [ x; y; px; py ] in let v = side_with (number_at l 1Z) (num x) (num y) (num px) (num py) in let why_ = first_missing c in
      figure_def c true v; first_missing_def c; first_missing_def [ y; px; py ]; first_missing_def [ px; py ]; first_missing_def [ py ]; first_missing_def [];
      first_why_def l 2Z 10Z; first_why_def l 4Z 10Z; first_why_def l 6Z 10Z; first_why_def l 8Z 10Z; first_why_def l 10Z 10Z;
      put_told a 1Z (figure c true v) []; tail_size a 1Z; put_def (figure c true v) []; size_def (tail a 1Z); size_def [ Some (figure c true v).why ];
      over_def why_ v; missing_def why_; known_def v; is_none_def a 1Z; gives_def a 2Z why_; value_def a 1Z; let w = value a 1Z in
      is_figure_that_def a 1Z why_ (if number_at l 1Z = 0Z && (number_at l 2Z = number_at l 6Z || number_at l 4Z = number_at l 8Z) then w = 0Z else is_side l w);
      side_with_def (number_at l 1Z) (num x) (num y) (num px) (num py); side_def (num x) (num y) (num px) (num py); is_side_def l w;
      among_def w 8Z 1Z 2Z; among_def w 4Z 5Z 6Z; among_def w 2Z 3Z 4Z; among_def w 6Z 7Z 8Z;
      alike_def (among w 8Z 1Z 2Z) (number_at l 4Z < number_at l 8Z); alike_def (among w 4Z 5Z 6Z) (number_at l 8Z < number_at l 4Z);
      alike_def (among w 2Z 3Z 4Z) (number_at l 2Z < number_at l 6Z); alike_def (among w 6Z 7Z 8Z) (number_at l 6Z < number_at l 2Z)
    end
  | _ -> ()

let (sides_one @ total) (l : word list) (v : {v : t | is_side l v}) (w : {w : t | is_side l w}) : {u : unit | v = w} =
  is_side_def l v; is_side_def l w; among_def v 8Z 1Z 2Z; among_def v 4Z 5Z 6Z; among_def v 2Z 3Z 4Z; among_def v 6Z 7Z 8Z; among_def w 8Z 1Z 2Z; among_def w 4Z 5Z 6Z; among_def w 2Z 3Z 4Z; among_def w 6Z 7Z 8Z;
  alike_def (among w 8Z 1Z 2Z) (number_at l 4Z < number_at l 8Z); alike_def (among w 4Z 5Z 6Z) (number_at l 8Z < number_at l 4Z);
  alike_def (among w 2Z 3Z 4Z) (number_at l 2Z < number_at l 6Z); alike_def (among w 6Z 7Z 8Z) (number_at l 6Z < number_at l 2Z);
  alike_def (among v 8Z 1Z 2Z) (number_at l 4Z < number_at l 8Z); alike_def (among v 4Z 5Z 6Z) (number_at l 8Z < number_at l 4Z);
  alike_def (among v 2Z 3Z 4Z) (number_at l 2Z < number_at l 6Z); alike_def (among v 6Z 7Z 8Z) (number_at l 6Z < number_at l 2Z)
let (side_one @ total) (l : word list) (a : {a : t option list | gives a 0Z 0Z && side_says l a}) (b : {b : t option list | gives b 0Z 0Z && side_says l b}) : {u : unit | a === b} =
  let r = first_why l 2Z 10Z in let v = value a 1Z in let w = value b 1Z in let near = number_at l 1Z = 0Z && (number_at l 2Z = number_at l 6Z || number_at l 4Z = number_at l 8Z) in
  side_says_def l a; side_says_def l b; same_before_def a b 0Z; one_more a b 0Z 0Z; is_figure_that_def a 1Z r (if near then v = 0Z else is_side l v); is_figure_that_def b 1Z r (if near then w = 0Z else is_side l w);
  (if r = 0Z && not near then sides_one l v w else ()); that_more a b 1Z r; same_list a b
