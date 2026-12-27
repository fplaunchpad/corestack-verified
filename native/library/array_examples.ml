(* Small examples of [fill], [spelled] and [by_key], proved in numbers. *)
open Values

let[@def] square (i : int) (v : int) = match i with 0 -> v = 0 | 1 -> v = 1 | 2 -> v = 4 | _ -> false

(* {1 Fill}  A place after the last value is not right, and a place before the first neither. *)

let squares : int iarray = [: 0; 1; 4 :]
let wrong : int iarray = [: 0; 2; 4 :]

let (every @ total) () : {u : unit | Fill.every square squares 0 3 && Fill.every square squares 0 2 && Fill.every square squares 3 3
    && not (Fill.every square squares 0 4) && not (Fill.every square squares (-1) 3) && not (Fill.every square wrong 0 3)
    && Fill.every square wrong 2 3} =
  Vox_iarray.at_get squares 0; Vox_iarray.at_get squares 1; Vox_iarray.at_get squares 2; Vox_iarray.at_outside squares 3;
  Vox_iarray.at_get wrong 0; Vox_iarray.at_get wrong 1; Vox_iarray.at_get wrong 2;
  square_def 0 0; square_def 1 1; square_def 2 4; square_def 1 2;
  Fill.every_def square squares 0 3; Fill.every_def square squares 1 3; Fill.every_def square squares 2 3; Fill.every_def square squares 3 3;
  Fill.every_def square squares 0 2; Fill.every_def square squares 1 2; Fill.every_def square squares 2 2;
  Fill.every_def square squares 0 4; Fill.every_def square squares 1 4; Fill.every_def square squares 2 4; Fill.every_def square squares 3 4;
  Fill.every_def square squares (-1) 3;
  Fill.every_def square wrong 0 3; Fill.every_def square wrong 1 3; Fill.every_def square wrong 2 3; Fill.every_def square wrong 3 3

(* {1 Spelled}  The words 2, 1, 7, 0 are the rows [7] and none, and end at 4. Without the last word
   there is no second row, and with a length below 0 no list. With a limit of 1 there is none. *)

let file : int iarray = [: 2; 1; 7; 0 :]
let short : int iarray = [: 2; 1; 7 :]
let below : int iarray = [: -1; 5 :]

let (ends @ total) () : {u : unit | Spelled.row_end file 1 = 3 && Spelled.row_end file 0 = 3 && Spelled.row_end file 3 = 4 && Spelled.row_end file 4 = -1
    && Spelled.list_end 2 (Spelled.row_end file) file 0 = 4 && Spelled.list_end 1 (Spelled.row_end file) file 0 = -1 && Spelled.list_end 2 (Spelled.row_end short) short 0 = -1
    && Spelled.row_end below 0 = -1 && Spelled.list_end 2 (Spelled.row_end below) below 0 = -1} =
  item_def file 0; item_def file 1; item_def file 3; item_def short 0; item_def short 1; item_def short 3; item_def below 0;
  Spelled.row_end_def file 0; Spelled.row_end_def file 1; Spelled.row_end_def file 3; Spelled.row_end_def file 4;
  Spelled.next_def file 1 2; Spelled.next_def file 2 1; Spelled.next_def file 4 0;
  Spelled.list_end_def 2 (Spelled.row_end file) file 0; Spelled.list_end_def 1 (Spelled.row_end file) file 0; Spelled.things_end_def (Spelled.row_end file) 2 1;
  Spelled.things_end_def (Spelled.row_end file) 1 3; Spelled.things_end_def (Spelled.row_end file) 0 4;
  Spelled.row_end_def short 1; Spelled.row_end_def short 3; Spelled.next_def short 2 1;
  Spelled.list_end_def 2 (Spelled.row_end short) short 0; Spelled.things_end_def (Spelled.row_end short) 2 1;
  Spelled.things_end_def (Spelled.row_end short) 1 3; Spelled.things_end_def (Spelled.row_end short) 0 (-1);
  Spelled.row_end_def below 0; Spelled.next_def below 1 (-1); Spelled.list_end_def 2 (Spelled.row_end below) below 0

let (spells @ total) (g : {g : int iarray iarray | Spelled.list_is (Spelled.row_is file) (Spelled.row_end file) file 0 g}) :
    {u : unit | Iarray.length g = 2
      && (match Vox_iarray.at g 0 with Some r -> Iarray.length r = 1 && item r 0 = 7 | None -> false)
      && (match Vox_iarray.at g 1 with Some r -> Iarray.length r = 0 | None -> false)
      && Spelled.list_size 2 Spelled.row_size g = 4 && Spelled.list_size 1 Spelled.row_size g = -1} =
  ends (); item_def file 0; item_def file 1; item_def file 2; item_def file 3;
  let is = Spelled.row_is file in let one = Spelled.row_end file in
  Spelled.list_is_def is one file 0 g; Spelled.list_at 2 is one file 0 g 0; Spelled.list_at 2 is one file 0 g 1;
  Spelled.things_end_def one 0 1; Spelled.things_end_def one 1 1; Spelled.things_end_def one 0 3;
  let a = Iarray.Refined.get g 0 in let b = Iarray.Refined.get g 1 in
  Vox_iarray.at_get g 0; Vox_iarray.at_get g 1;
  Spelled.row_is_def file 1 a; Spelled.row_is_def file 3 b; Spelled.row_at file 1 a 0;
  Spelled.list_size_def 2 Spelled.row_size g; Spelled.list_size_def 1 Spelled.row_size g; Spelled.things_size_def Spelled.row_size g 0; Spelled.things_size_def Spelled.row_size g 1;
  Spelled.things_size_def Spelled.row_size g 2; Spelled.row_size_def a; Spelled.row_size_def b;
  Spelled.plus_def 1 1; Spelled.plus_def 1 0; Spelled.plus_def 2 1; Spelled.plus_def 1 3

(* [word_is] of a file and a place is one function, also in another file. *)
let (number_at @ total) (w : Spelled.words) (k : int) (r : {r : int iarray | Fill.every ((Spelled.word_is w) k) r 0 (Iarray.length r)})
    (j : {j : int | 0 <= j && j < Iarray.length r}) : {u : unit | item w (k + j) = item r j} =
  Fill.every_at ((Spelled.word_is w) k) r j 0 (Iarray.length r); Spelled.word_is_def w k j (Iarray.Refined.get r j); item_def r j

(* An empty file has room for no words at 0, and not for one. *)
let (nothing_read @ total) (w : {w : int iarray | Iarray.length w = 0}) : {u : unit | Spelled.next w 0 0 = 0 && Spelled.next w 0 1 = -1} =
  Spelled.next_def w 0 0; Spelled.next_def w 0 1

(* A size is a sum up to 10^15, and -1 above that or when a part has none. *)
let (sizes @ total) (most : Spelled.limit) (a : {a : int | 0 <= a && a <= 1_000_000_000_000_000}) (g : int iarray iarray) :
    {u : unit | Spelled.plus a (1_000_000_000_000_000 - a) = 1_000_000_000_000_000 && Spelled.plus a (1_000_000_000_000_001 - a) = -1
      && Spelled.plus a 0 = a && Spelled.plus 0 a = a && Spelled.plus (-1) a = -1 && Spelled.plus a (-1) = -1
      && Spelled.plus 1_000_000_000_000_001 0 = -1
      && Spelled.list_size most Spelled.row_size g = (if most < Iarray.length g then -1 else Spelled.plus 1 (Spelled.things_size Spelled.row_size g 0))} =
  Spelled.plus_def a (1_000_000_000_000_000 - a); Spelled.plus_def a (1_000_000_000_000_001 - a); Spelled.plus_def a 0; Spelled.plus_def 0 a;
  Spelled.plus_def (-1) a; Spelled.plus_def a (-1); Spelled.plus_def 1_000_000_000_000_001 0; Spelled.list_size_def most Spelled.row_size g

(* {1 Callers} *)

let[@def] twice (a : int iarray) (i : int) (v : int) = v = 2 * item a i

(* The doubles of [a]. The array starts as a copy of [t]. *)
let (doubles @ total) (a : int iarray) (t : {t : int iarray | Iarray.length t = Iarray.length a}) :
    {r : int iarray | Iarray.length r = Iarray.length a && Fill.every (twice a) r 0 (Iarray.length a)} =
  Fill.tabulate (twice a) (Iarray.length a) (fun i -> let v = 2 * get a i in ghost_ (twice_def a i v); v) t

(* The double as a sum. *)
let (is_twice @ total) (a : int iarray) (i : int) (v : int) : {u : unit | ((twice a) i v) = (v = item a i + item a i)} = twice_def a i v

(* The first number of [b] that is not the double, or -1. *)
let (not_double @ total) (a : int iarray) (b : int iarray) :
    {i : int | if i = -1 then Fill.every (twice a) b 0 (Iarray.length b) else 0 <= i && i < Iarray.length b && Fill.every (twice a) b 0 i && item b i <> 2 * item a i} =
  if Fill.every (twice a) b 0 (Iarray.length b) then -1
  else begin
    let i = Fill.place (twice a) b 0 in
    ghost_ (Vox_iarray.at_get b i; item_def b i; twice_def a i (Iarray.Refined.get b i)); i
  end

(* A table of at most [most] rows from the words of a file, or nothing when they are no such table. *)
let (table @ total) (most : Spelled.limit) (w : Spelled.words) (pool : {p : int iarray iarray | Iarray.length w <= Iarray.length p || most <= Iarray.length p}) :
    {t : int iarray iarray option | match t with
      | None -> Spelled.list_end most (Spelled.row_end w) w 0 < 0
      | Some t -> Spelled.list_is (Spelled.row_is w) (Spelled.row_end w) w 0 t} =
  if Spelled.list_end most (Spelled.row_end w) w 0 < 0 then None
  else Some (Spelled.read_list most (Spelled.row_is w) (Spelled.row_end w) (fun k -> Spelled.read_row w k) w pool 0)

(* {1 Sums by key}  The keys 1, 2, 1, 5, -1 with 10, 20, 30, 40, 50: the keys 0 to 3 have the sums
   0, 40, 20 and 0, together 60, from 0, 2, 1 and 0 lines. *)

let years : int iarray = [: 1; 2; 1; 5; -1 :]
let rains : int iarray = [: 10; 20; 30; 40; 50 :]

let (by_year @ total) () : {u : unit | By_key.sum (item years) (item rains) 0 5 = 0 && By_key.sum (item years) (item rains) 1 5 = 40
    && By_key.sum (item years) (item rains) 2 5 = 20 && By_key.sum (item years) (item rains) 3 5 = 0 && By_key.sum (item years) (item rains) 1 2 = 10
    && By_key.sum (item years) (item rains) (-1) 5 = 50 && By_key.with_key (item years) (item rains) 4 5 = 60
    && By_key.all_keys (item years) (item rains) 4 5 = 60 && By_key.count (item years) 1 5 = 2 && By_key.count (item years) 4 5 = 0} =
  let key = item years in let value = item rains in
  item_def years 0; item_def years 1; item_def years 2; item_def years 3; item_def years 4;
  item_def rains 0; item_def rains 1; item_def rains 2; item_def rains 3; item_def rains 4;
  let (five @ total) (k : int) : {u : unit | By_key.sum (item years) (item rains) k 5 = (if k = 1 then 40 else if k = 2 then 20 else if k = 5 then 40 else if k = -1 then 50 else 0)
      && By_key.sum (item years) (item rains) k 2 = (if k = 1 then 10 else if k = 2 then 20 else 0)} =
    By_key.sum_def (item years) (item rains) k 5; By_key.sum_def (item years) (item rains) k 4; By_key.sum_def (item years) (item rains) k 3;
    By_key.sum_def (item years) (item rains) k 2; By_key.sum_def (item years) (item rains) k 1; By_key.sum_def (item years) (item rains) k 0 in
  let (lines @ total) (k : {k : int | k = 1 || k = 4}) : {u : unit | By_key.count (item years) k 5 = (if k = 1 then 2 else 0)} =
    By_key.count_def (item years) k 5; By_key.one_def 0; By_key.one_def 1; By_key.one_def 2; By_key.one_def 3; By_key.one_def 4;
    By_key.sum_def (item years) By_key.one k 5; By_key.sum_def (item years) By_key.one k 4; By_key.sum_def (item years) By_key.one k 3;
    By_key.sum_def (item years) By_key.one k 2; By_key.sum_def (item years) By_key.one k 1; By_key.sum_def (item years) By_key.one k 0 in
  five 0; five 1; five 2; five 3; five (-1); lines 1; lines 4;
  By_key.with_key_def key value 4 5; By_key.with_key_def key value 4 4; By_key.with_key_def key value 4 3; By_key.with_key_def key value 4 2;
  By_key.with_key_def key value 4 1; By_key.with_key_def key value 4 0; By_key.kept key value 4 5

(* A caller: the rain of each year from 0 on, one line for each day. *)
let (rain_of_years @ total) (year : int iarray) (rain : int iarray) (t : int iarray) :
    {r : int iarray | Iarray.length r = Iarray.length t && Fill.every (((By_key.is_sum year) rain) (Iarray.length year)) r 0 (Iarray.length t)} =
  By_key.sums year rain t
