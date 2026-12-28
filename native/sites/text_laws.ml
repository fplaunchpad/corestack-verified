(* The text of the definition is read as its fields, and it is the one text that is. *)
open Pixel_spec
open Answer_spec
open Text_plain

let (digit_told @ total) (v : {v : Bigint.t | Bigint.( <= ) 0Z v}) : {u : unit | is_digit (last_digit v) && Bigint.of_int (last_digit v - 48) = Bigint.modulo v 10Z} = last_digit_def v; is_digit_def (last_digit v)
let[@def] stops (rest : int list) : bool = match rest with [] -> true | c :: _ -> not (is_digit c)
let rec (eaten @ total) (t : Bigint.t) (v : {v : Bigint.t | Bigint.( <= ) 0Z v}) (rest : int list) : {u : unit | eats t 0Z (digits v rest) === eats t v rest} =
  digits_def v rest; let d = last_digit v in digit_told v; let l = d :: rest in
  if Bigint.( < ) v 10Z then eats_def t 0Z l else begin let h = Bigint.div v 10Z in eaten t h l; eats_def t h l; let _ : {u : unit | v = Bigint.add (Bigint.mul 10Z h) (Bigint.modulo v 10Z)} = () in () end
[@@decreases if Bigint.( < ) v 0Z then 0Z else v]
let rec (first_digit @ total) (v : {v : Bigint.t | Bigint.( <= ) 0Z v}) (rest : int list) : {u : unit | match digits v rest with [] -> false | c :: later -> is_digit c && (if v = 0Z then c = 48 && later === rest else c <> 48)} =
  digits_def v rest; digit_told v; if Bigint.( < ) v 10Z then () else first_digit (Bigint.div v 10Z) (last_digit v :: rest)
[@@decreases if Bigint.( < ) v 0Z then 0Z else v]
let (unsigned_told @ total) (v : {v : Bigint.t | Bigint.( <= ) 0Z v}) (rest : {r : int list | stops r}) : {u : unit | unsigned v (digits v rest) === Some rest} =
  let o = digits v rest in unsigned_def v o; first_digit v rest; eaten v v rest; eats_def v 0Z o; eats_def v v rest; stops_def rest
let (signed_told @ total) (v : Bigint.t) (rest : {r : int list | stops r}) : {u : unit | signed v (written v rest) === Some rest} =
  let o = written v rest in written_def v rest; signed_def v o; if Bigint.( < ) v 0Z then unsigned_told (Bigint.neg v) rest else begin unsigned_told v rest; first_digit v rest; (match digits v rest with [] -> () | c :: _ -> is_digit_def c) end
let rec (spelled_told @ total) (w : int list) (rest : int list) : {u : unit | spelled w (append w rest) === Some rest} = append_def w rest; spelled_def w (append w rest); match w with [] -> () | _ :: w -> spelled_told w rest
let (line_told @ total) (f : field) (rest : int list) : {u : unit | line_of f (field_text f rest) === Some rest} =
  let o = field_text f rest in let l = 10 :: rest in field_text_def f rest; line_of_def f o; behind_def 10 (Some l); stops_def l; is_digit_def 10;
  match f with
  | Nothing -> behind_def 45 (Some o)
  | Number v -> signed_told v l
  | Word w -> spelled_told w l
  | Pair (v, w) -> let m = written w l in stops_def (32 :: m); is_digit_def 32; signed_told v (32 :: m); behind_def 32 (Some (32 :: m)); signed_told w l
let rec (lines_told @ total) (a : field list) : {u : unit | shows a (lines a)} =
  let o = lines a in lines_def a; shows_def a o; match a with [] -> () | f :: a -> line_told f (lines a); lines_told a

(* {1 One text} *)

let rec (one_eaten @ total) (t : Bigint.t) (sofar : {v : Bigint.t | Bigint.( < ) 0Z v}) (o : int list) : {u : unit | match eats t sofar o with None -> true | Some rest -> digits sofar o === digits t rest} =
  eats_def t sofar o;
  match o with
  | [] -> ()
  | c :: later ->
    is_digit_def c;
    if is_digit c then begin let n = Bigint.add (Bigint.mul 10Z sofar) (Bigint.of_int (c - 48)) in one_eaten t n later; digits_def n later; last_digit_def n;
      let _ : {u : unit | Bigint.div n 10Z = sofar && Bigint.modulo n 10Z = Bigint.of_int (c - 48)} = () in () end else ()
let (one_unsigned @ total) (v : {v : Bigint.t | Bigint.( <= ) 0Z v}) (o : int list) : {u : unit | match unsigned v o with None -> true | Some rest -> o === digits v rest} =
  unsigned_def v o; match o with [] -> () | c :: later -> is_digit_def c; if is_digit c then begin let d = Bigint.of_int (c - 48) in digits_def d later; last_digit_def d; if c = 48 then () else one_eaten v d later end else ()
let (one_signed @ total) (v : Bigint.t) (o : int list) : {u : unit | match signed v o with None -> true | Some rest -> o === written v rest} =
  signed_def v o; (match signed v o with None -> () | Some rest -> written_def v rest); match o with [] -> () | _ :: later -> if Bigint.( < ) v 0Z then one_unsigned (Bigint.neg v) later else one_unsigned v o
let rec (one_spelled @ total) (w : int list) (o : int list) : {u : unit | match spelled w o with None -> true | Some rest -> o === append w rest} =
  spelled_def w o; (match spelled w o with None -> () | Some rest -> append_def w rest); match w with [] -> () | _ :: w -> (match o with [] -> () | _ :: o -> one_spelled w o)
let (one_line @ total) (f : field) (o : int list) : {u : unit | match line_of f o with None -> true | Some rest -> o === field_text f rest} =
  line_of_def f o; (match line_of f o with None -> () | Some rest -> field_text_def f rest);
  match f with
  | Nothing -> behind_def 45 (Some o); behind_def 10 (behind 45 (Some o))
  | Number v -> one_signed v o; behind_def 10 (signed v o)
  | Word w -> one_spelled w o; behind_def 10 (spelled w o)
  | Pair (v, w) -> one_signed v o; behind_def 32 (signed v o); (match behind 32 (signed v o) with None -> behind_def 10 None | Some o -> one_signed w o; behind_def 10 (signed w o))
let rec (one_lines @ total) (a : field list) (o : {o : int list | shows a o}) : {u : unit | o === lines a} =
  shows_def a o; lines_def a; match a with [] -> () | f :: a -> one_line f o; (match line_of f o with None -> () | Some rest -> one_lines a rest)
