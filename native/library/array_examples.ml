(* Small examples of [lists], [fill], [groups] and [spelled], proved in numbers. *)
open Values

let[@def] square (i : int) (v : int) = match i with 0 -> v = 0 | 1 -> v = 1 | 2 -> v = 4 | _ -> false

(* {1 Lists}  One value for each place, no more and no fewer. *)

let (lists @ total) () : {u : unit | Lists.listed square [0; 1; 4] 0 3 && Lists.listed square [1; 4] 1 3 && Lists.listed square [] 3 3
    && not (Lists.listed square [0; 1; 4] 0 2) && not (Lists.listed square [0; 1] 0 3) && not (Lists.listed square [0; 2; 4] 0 3)
    && Lists.nth [5; 7] 1 === Some 7 && Lists.nth [5; 7] 2 === (None : int option) && Lists.nth [5; 7] (-1) === (None : int option)} =
  Lists.listed_def square [0; 1; 4] 0 3; Lists.listed_def square [1; 4] 1 3; Lists.listed_def square [4] 2 3; Lists.listed_def square [] 3 3;
  Lists.listed_def square [0; 1; 4] 0 2; Lists.listed_def square [1; 4] 1 2; Lists.listed_def square [4] 2 2;
  Lists.listed_def square [0; 1] 0 3; Lists.listed_def square [1] 1 3; Lists.listed_def square [] 2 3; Lists.listed_def square [0; 2; 4] 0 3;
  Lists.listed_def square [2; 4] 1 3; square_def 0 0; square_def 1 1; square_def 2 4; square_def 1 2;
  Lists.nth_def [5; 7] 1; Lists.nth_def [7] 0; Lists.nth_def [5; 7] 2; Lists.nth_def [7] 1; Lists.nth_def ([] : int list) 0;
  Lists.nth_def [5; 7] (-1); Lists.nth_def [7] (-2); Lists.nth_def ([] : int list) (-3)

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

(* {1 Groups}  Keys 2, 1, 2, 5: a key without a thing has an empty group, and 5 is outside 1 to 3. *)

let keys : int iarray = [: 2; 1; 2; 5 :]

let (groups @ total) () : {u : unit | Groups.groups keys 1 4 (Groups.down 4) [] === [[1]; [2; 0]; []]} =
  let k = keys in
  item_def k 0; item_def k 1; item_def k 2; item_def k 3;
  Groups.down_def 4; Groups.down_def 3; Groups.down_def 2; Groups.down_def 1; Groups.down_def 0;
  let l = [3; 2; 1; 0] in
  Groups.groups_def k 1 4 l []; Groups.groups_def k 2 4 l []; Groups.groups_def k 3 4 l []; Groups.groups_def k 4 4 l [];
  let (one @ total) (b : int) : {u : unit | Groups.group k b l === (match b with 1 -> [1] | 2 -> [2; 0] | 3 -> [] | _ -> Groups.group k b l)} =
    Groups.group_def k b [3; 2; 1; 0]; Groups.group_def k b [2; 1; 0]; Groups.group_def k b [1; 0]; Groups.group_def k b [0];
    Groups.group_def k b [] in
  one 1; one 2; one 3

let (falling @ total) () : {u : unit | Groups.falling [2; 0] 3 && not (Groups.falling [1; 1] 2) && not (Groups.falling [2] 2)} =
  Groups.falling_def [2; 0] 3; Groups.falling_def [0] 2; Groups.falling_def [] 0;
  Groups.falling_def [1; 1] 2; Groups.falling_def [1] 1; Groups.falling_def [2] 2

(* {1 Spelled}  The words 2, 1, 7, 0 are the rows [7] and none, and end at 4. Without the last word
   there is no second row, and with a length below 0 no list. *)

let file : int iarray = [: 2; 1; 7; 0 :]
let short : int iarray = [: 2; 1; 7 :]
let below : int iarray = [: -1; 5 :]

let (ends @ total) () : {u : unit | Spelled.row_end file 1 = 3 && Spelled.row_end file 0 = 3 && Spelled.row_end file 3 = 4 && Spelled.row_end file 4 = -1
    && Spelled.list_end (Spelled.row_end file) file 0 = 4 && Spelled.list_end (Spelled.row_end short) short 0 = -1
    && Spelled.row_end below 0 = -1 && Spelled.list_end (Spelled.row_end below) below 0 = -1} =
  item_def file 0; item_def file 1; item_def file 3; item_def short 0; item_def short 1; item_def short 3; item_def below 0;
  Spelled.row_end_def file 0; Spelled.row_end_def file 1; Spelled.row_end_def file 3; Spelled.row_end_def file 4;
  Spelled.next_def file 1 2; Spelled.next_def file 2 1; Spelled.next_def file 4 0;
  Spelled.list_end_def (Spelled.row_end file) file 0; Spelled.things_end_def (Spelled.row_end file) 2 1;
  Spelled.things_end_def (Spelled.row_end file) 1 3; Spelled.things_end_def (Spelled.row_end file) 0 4;
  Spelled.row_end_def short 1; Spelled.row_end_def short 3; Spelled.next_def short 2 1;
  Spelled.list_end_def (Spelled.row_end short) short 0; Spelled.things_end_def (Spelled.row_end short) 2 1;
  Spelled.things_end_def (Spelled.row_end short) 1 3; Spelled.things_end_def (Spelled.row_end short) 0 (-1);
  Spelled.row_end_def below 0; Spelled.next_def below 1 (-1); Spelled.list_end_def (Spelled.row_end below) below 0

let (spells @ total) (g : {g : int iarray iarray | Spelled.list_is (Spelled.row_is file) (Spelled.row_end file) file 0 g}) :
    {u : unit | Iarray.length g = 2
      && (match Vox_iarray.at g 0 with Some r -> Iarray.length r = 1 && item r 0 = 7 | None -> false)
      && (match Vox_iarray.at g 1 with Some r -> Iarray.length r = 0 | None -> false)
      && Spelled.list_size Spelled.row_size g = 4} =
  ends (); item_def file 0; item_def file 1; item_def file 2; item_def file 3;
  let is = Spelled.row_is file in let one = Spelled.row_end file in
  Spelled.list_is_def is one file 0 g; Spelled.list_at is one file 0 g 0; Spelled.list_at is one file 0 g 1;
  Spelled.things_end_def one 0 1; Spelled.things_end_def one 1 1; Spelled.things_end_def one 0 3;
  let a = Iarray.Refined.get g 0 in let b = Iarray.Refined.get g 1 in
  Vox_iarray.at_get g 0; Vox_iarray.at_get g 1;
  Spelled.row_is_def file 1 a; Spelled.row_is_def file 3 b; Spelled.row_at file 1 a 0;
  Spelled.list_size_def Spelled.row_size g; Spelled.things_size_def Spelled.row_size g 0; Spelled.things_size_def Spelled.row_size g 1;
  Spelled.things_size_def Spelled.row_size g 2; Spelled.row_size_def a; Spelled.row_size_def b;
  Spelled.plus_def 1 1; Spelled.plus_def 1 0; Spelled.plus_def 2 1; Spelled.plus_def 1 3

(* An empty file has room for no words at 0, and not for one. *)
let (nothing_read @ total) (w : {w : int iarray | Iarray.length w = 0}) : {u : unit | Spelled.next w 0 0 = 0 && Spelled.next w 0 1 = -1} =
  Spelled.next_def w 0 0; Spelled.next_def w 0 1

(* A size is a sum up to 10^15, and -1 above that or when a part has none. *)
let (sizes @ total) (a : {a : int | 0 <= a && a <= 1_000_000_000_000_000}) (g : int iarray iarray) :
    {u : unit | Spelled.plus a (1_000_000_000_000_000 - a) = 1_000_000_000_000_000 && Spelled.plus a (1_000_000_000_000_001 - a) = -1
      && Spelled.plus a 0 = a && Spelled.plus 0 a = a && Spelled.plus (-1) a = -1 && Spelled.plus a (-1) = -1
      && Spelled.plus 1_000_000_000_000_001 0 = -1
      && Spelled.list_size Spelled.row_size g = (if 1_000_000 < Iarray.length g then -1 else Spelled.plus 1 (Spelled.things_size Spelled.row_size g 0))} =
  Spelled.plus_def a (1_000_000_000_000_000 - a); Spelled.plus_def a (1_000_000_000_000_001 - a); Spelled.plus_def a 0; Spelled.plus_def 0 a;
  Spelled.plus_def (-1) a; Spelled.plus_def a (-1); Spelled.plus_def 1_000_000_000_000_001 0; Spelled.list_size_def Spelled.row_size g

(* {1 Callers} *)

let[@def] twice (a : int iarray) (i : int) (v : int) = v = 2 * item a i

(* The doubles of [a]. The array starts as a copy of [t]. *)
let (doubles @ total) (a : int iarray) (t : {t : int iarray | Iarray.length t = Iarray.length a}) :
    {r : int iarray | Iarray.length r = Iarray.length a && Fill.every (twice a) r 0 (Iarray.length a)} =
  Fill.tabulate (twice a) (Iarray.length a) (fun i -> let v = 2 * get a i in ghost_ (twice_def a i v); v) t

let (list_of_doubles @ total) (a : int iarray) : {l : int list | Lists.listed (twice a) l 0 (Iarray.length a)} =
  Lists.list_of (twice a) (Iarray.length a) (fun i -> let v = 2 * get a i in ghost_ (twice_def a i v); v) 0

(* The first number of [b] that is not the double, or -1. *)
let (not_double @ total) (a : int iarray) (b : int iarray) :
    {i : int | if i = -1 then Fill.every (twice a) b 0 (Iarray.length b) else 0 <= i && i < Iarray.length b && item b i <> 2 * item a i} =
  if Fill.every (twice a) b 0 (Iarray.length b) then -1
  else begin
    let i = Fill.place (twice a) b 0 in
    ghost_ (Vox_iarray.at_get b i; item_def b i; twice_def a i (Iarray.Refined.get b i)); i
  end

(* A table from the words of a file, or nothing when they are no table. *)
let (table @ total) (w : Spelled.words) (pool : {p : int iarray iarray | Iarray.length w <= Iarray.length p}) :
    {t : int iarray iarray option | match t with
      | None -> Spelled.list_end (Spelled.row_end w) w 0 < 0
      | Some t -> Spelled.list_is (Spelled.row_is w) (Spelled.row_end w) w 0 t} =
  if Spelled.list_end (Spelled.row_end w) w 0 < 0 then None
  else Some (Spelled.read_list (Spelled.row_is w) (Spelled.row_end w) (fun k -> Spelled.read_row w k) w pool 0)
