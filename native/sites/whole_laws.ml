(* All bytes of OUT for all bytes of IN: what the runner writes is right by the second statement, and nothing else is. *)
open Number_spec
open Plain
open Pixel_code
module View = Vox_string_view

(* [o] is right for the file [b]. [a] are the fields that [o] shows, and says nothing when the question is that of the directions. *)
let[@def] right (b : bytes) (a : Pixel_spec.field list) (o : int list) : bool =
  if asks b 7Z then Aspect_plain.aspect_says b o
  else Text_plain.shows a o && (if asks b 6Z then Codes_plain.codes_say b a else pixels_say b a)
let[@def] fields_for (b : bytes) : Pixel_spec.field list = Answer_spec.fields b
let (asks_number @ total) (b : bytes) (n : {n : int | n = 6 || n = 7}) : {u : unit | asks b (Bigint.of_int n) = (number b 0 = n)} =
  if 1 <= count b then Layout_laws.asks_told b n else begin asks_def b (Bigint.of_int n); number_def b 0; count_def b end

(* A text that the program gives, and the pixels of a map behind the first line. *)
let (text_told @ total) (b : bytes) (o : {o : int list | Program.text_right b o}) : {u : unit | right b (fields_for b) o} =
  asks_number b 6; asks_number b 7; fields_for_def b; Answer_spec.fields_def b; Aspect_laws.reason_told b; Program.text_right_def b o; right_def b (fields_for b) o;
  if number b 0 = 7 then begin Aspect_plain.aspect_says_def b o; Text_laws.lines_told [ Pixel_spec.Number (Bigint.of_int (Aspect_spec.refusal b)) ] end
  else begin Text_laws.lines_told (Answer_spec.fields b); if number b 0 = 6 then Codes_laws.codes_told b else Refusal_laws.pixels_told b end
let (map_told @ total) (b : bytes) (j : {j : Aspect_code.job | Aspect_code.is_job b j && number b 0 = 7}) (rest : {o : int list | Aspect_plain.rows_say b 0 0 o})
    (o : {o : int list | o === Answer_spec.append [ 48; 10 ] rest}) : {u : unit | right b (fields_for b) o} =
  asks_number b 7; Aspect_laws.reason_told b;
  Answer_spec.append_def [ 48; 10 ] rest; Answer_spec.append_def [ 10 ] rest; Answer_spec.append_def [] rest; Aspect_code.is_job_def b j; right_def b (fields_for b) o; Aspect_plain.aspect_says_def b o
(* {1 One answer} *)

(* The theorem [aspect_one] of lean/Bounds.lean. The proof below takes it as an argument. *)
type aspect_one = (x : Bigint.t) -> (y : Bigint.t) -> (a : {a : Bigint.t | Bounds_spec.aspect_is a x y}) -> (c : {c : Bigint.t | Bounds_spec.aspect_is c x y}) -> {u : unit | a = c}
let (same_four @ total) (a0 : {v : int | Aspect_plain.is_byte v}) (a1 : {v : int | Aspect_plain.is_byte v}) (a2 : {v : int | Aspect_plain.is_byte v}) (a3 : {v : int | Aspect_plain.is_byte v})
    (c0 : {v : int | Aspect_plain.is_byte v}) (c1 : {v : int | Aspect_plain.is_byte v}) (c2 : {v : int | Aspect_plain.is_byte v}) (c3 : {v : int | Aspect_plain.is_byte v && Aspect_plain.four_bytes a0 a1 a2 a3 = Aspect_plain.four_bytes c0 c1 c2 v}) :
    {u : unit | a0 = c0 && a1 = c1 && a2 = c2 && a3 = c3} =
  let is = Aspect_plain.is_byte_def in is a0; is a1; is a2; is a3; is c0; is c1; is c2; is c3; Aspect_plain.four_bytes_def a0 a1 a2 a3; Aspect_plain.four_bytes_def c0 c1 c2 c3
let (same_pixel @ total) (one : aspect_one @ total) (b : Aspect_code.accepted) (r : int) (c : {c : int | Aspect_laws.on_it b r c}) (k : int) (e : int) (a0 : int) (a1 : int) (a2 : int) (a3 : {v : int | Aspect_plain.pixel_says b r c k e a0 a1 a2 v})
    (l : int) (f : int) (c0 : int) (c1 : int) (c2 : int) (c3 : {v : int | Aspect_plain.pixel_says b r c l f c0 c1 c2 v}) : {u : unit | k = l && e = f && a0 = c0 && a1 = c1 && a2 = c2 && a3 = c3} =
  let module P = Aspect_plain in P.pixel_says_def b r c k e a0 a1 a2 a3; P.pixel_says_def b r c l f c0 c1 c2 c3; Aspect_laws.kind_told b r c;
  if P.no_way b r c || P.level_ground b r c then () else begin
    let x = P.to_east b r c in let y = P.to_north b r c in Aspect_laws.sector_told k x y; Aspect_laws.sector_told l x y; one x y (P.four_bytes a0 a1 a2 a3) (P.four_bytes c0 c1 c2 c3); same_four a0 a1 a2 a3 c0 c1 c2 c3 end
let rec (same_rows @ total) (one : aspect_one @ total) (b : Aspect_code.accepted) (r : int) (c : {c : int | 0 <= c && c < Aspect_spec.cols b}) (o : {o : int list | Aspect_plain.rows_say b r c o}) (z : {z : int list | Aspect_plain.rows_say b r c z}) : {u : unit | o === z} =
  Aspect_plain.rows_say_def b r c o; Aspect_plain.rows_say_def b r c z; Aspect_laws.sides_told b; Aspect_code.accepted b; Aspect_laws.on_it_def b r c;
  match o with
  | k :: e :: a0 :: a1 :: a2 :: a3 :: later -> (match z with
    | l :: f :: c0 :: c1 :: c2 :: c3 :: rest ->
      same_pixel one b r c k e a0 a1 a2 a3 l f c0 c1 c2 c3; if c + 1 = Aspect_spec.cols b then same_rows one b (r + 1) 0 later rest else same_rows one b r (c + 1) later rest
    | _ -> ())
  | _ -> ()
(* Two outputs that are right for a file are the same, byte for byte, refusals included. *)
let (only_one @ total) (one : aspect_one @ total) (b : bytes) (a : Pixel_spec.field list) (o : {o : int list | right b a o}) (c : Pixel_spec.field list) (z : {z : int list | right b c z}) : {u : unit | o === z} =
  right_def b a o; right_def b c z; asks_number b 6; asks_number b 7;
  if asks b 7Z then begin
    Aspect_plain.aspect_says_def b o; Aspect_plain.aspect_says_def b z; Aspect_laws.reason_told b; let why = Aspect_plain.map_reason b in
    if Bigint.equal why 0Z then begin Aspect_code.accepted b; (match o with _ :: _ :: l -> (match z with _ :: _ :: m -> same_rows one b 0 0 l m | _ -> ()) | _ -> ()) end
    else begin Text_laws.one_lines [ Pixel_spec.Number why ] o; Text_laws.one_lines [ Pixel_spec.Number why ] z end end
  else begin Text_laws.one_lines a o; Text_laws.one_lines c z; if asks b 6Z then One_laws.one_codes b a c else begin One_laws.one_pixels b a; One_laws.one_pixels b c end end
