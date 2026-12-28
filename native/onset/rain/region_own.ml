(* The areas of each row of cells. The pixels of an outline come from native/outline as spans of columns for each row. For a row of the part the
   spans of all areas are put in a list, the last area first, and the first of them that has a column is the last area with the cell. *)
open Common_spec
open Outline_spec
open Outline_answer
open Region_spec

(* An area with its spans, or with none when native/outline refuses it. Then each cell is looked at on its own. *)
type shape = Window of window | Slow
type ready = { kind : int; place : region; shape : shape }
let[@def] is_ready (g : grid) (a : area) (e : ready) : bool @ ghost = ghost_ (
  e.kind = a.code && e.place === a.outline && (match e.shape with Slow -> true | Window w -> window_right g a.outline w))
let[@def] rec all_ready (g : grid) (l : area list) (e : ready list) : bool @ ghost = ghost_ (
  match l, e with [], [] -> true | a :: l, r :: e -> is_ready g a r && all_ready g l e | _ -> false)

let rec (prepare @ total) (g : grid) (l : area list) : {e : ready list | all_ready g l e} =
  match l with
  | [] -> let e : ready list = [] in ghost_ (all_ready_def g l e); e
  | a :: later ->
    let w = Outline_kernel.outline g a.outline in
    ghost_ (right_def g a.outline w);
    let r = { kind = a.code; place = a.outline; shape = (match w with Outline w -> Window w | _ -> Slow) } in
    let e = r :: prepare g later in
    ghost_ (is_ready_def g a r; all_ready_def g l e); e

(* What an area has in one row: columns of the whole grid. *)
type stretch = { of_code : int; from : int; upto : int; spans : spans }
type hit = Spans of stretch | Look of int * region
let[@def] is_hit (g : grid) (r : int) (h : hit) (c : int) = match h with Spans h -> h.from <= c && c < h.upto && member h.spans c | Look (_, o) -> belongs g o r c
let[@def] hit_code (h : hit) = match h with Spans h -> h.of_code | Look (code, _) -> code

(* The code of the first of them with the column, and [none]. *)
let[@def] rec first_hit (g : grid) (r : int) (l : hit list) (c : int) (none : int) =
  match l with [] -> none | h :: later -> if is_hit g r h c then hit_code h else first_hit g r later c none

(* The areas with a code that have cells in row [r], put in front of [before] one after the other. *)
let[@def] rec hits (r : int) (e : ready list) (before : hit list) : hit list =
  match e with
  | [] -> before
  | a :: later ->
    if a.kind = 0 then hits r later before
    else match a.shape with
      | Slow -> hits r later (Look (a.kind, a.place) :: before)
      | Window w ->
        if w.row <= r && r < w.row + w.height then
          (match row_at w.rows (r - w.row) with [] -> hits r later before | spans -> hits r later (Spans { of_code = a.kind; from = w.col; upto = w.col + w.width; spans } :: before))
        else hits r later before

let rec (hits_are @ total) (g : grid) (r : int) (l : area list) (e : {e : ready list | all_ready g l e}) (before : hit list) (c : int) :
    {u : unit | first_hit g r (hits r e before) c 0 = last_code g l r c (first_hit g r before c 0)} =
  all_ready_def g l e; hits_def r e before; last_code_def g l r c (first_hit g r before c 0);
  match l, e with
  | a :: l, q :: e ->
    is_ready_def g a q;
    if q.kind = 0 then hits_are g r l e before c
    else (match q.shape with
      | Slow -> let h = Look (q.kind, q.place) in first_hit_def g r (h :: before) c 0; is_hit_def g r h c; hit_code_def h; hits_are g r l e (h :: before) c
      | Window w ->
        Outline_window.exact g a.outline w r c; has_def w r c;
        if w.row <= r && r < w.row + w.height then
          (match row_at w.rows (r - w.row) with
           | [] -> member_def [] c; hits_are g r l e before c
           | spans -> let h = Spans { of_code = q.kind; from = w.col; upto = w.col + w.width; spans } in first_hit_def g r (h :: before) c 0; is_hit_def g r h c; hit_code_def h; hits_are g r l e (h :: before) c)
        else hits_are g r l e before c)
  | _ -> ()

(* {1 The codes of a row}  [f] is the first column of the part, and the lists go from the west. *)

let[@def] rec codes_are (g : grid) (l : area list) (r : int) (f : int) (c : int) (n : int) (o : int list) =
  match o with [] -> n <= c | v :: later -> c < n && v = last_code g l r (f + c) 0 && codes_are g l r f (c + 1) n later

let rec (codes_of @ total) (g : grid) (l : area list) (e : {e : ready list | all_ready g l e} @ ghost) (r : int) (h : {h : hit list | h === hits r e []}) (f : int) (n : int) (c : {c : int | 0 <= c && c <= n})
    (o : {o : int list | codes_are g l r f c n o}) : {o : int list | codes_are g l r f 0 n o} =
  if c = 0 then o
  else begin
    let i = c - 1 in
    let v = first_hit g r h (f + i) 0 in
    ghost_ (hits_are g r l e [] (f + i); first_hit_def g r [] (f + i) 0; codes_are_def g l r f i n (v :: o));
    codes_of g l e r h f n i (v :: o)
  end
[@@decreases let c : int = c in c]

let (row_codes @ total) (g : grid) (l : area list) (e : {e : ready list | all_ready g l e}) (r : int) (f : int) (n : {n : int | 0 <= n}) : {o : int list | codes_are g l r f 0 n o} =
  let nothing : int list = [] in
  ghost_ (codes_are_def g l r f n n nothing); codes_of g l e r (hits r e []) f n n nothing
