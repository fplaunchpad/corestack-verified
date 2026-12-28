(* The whole program: from the characters of the input to those of the output, one number after the other. *)
open Question_spec
open Text_spec
module View = Vox_string_view

(* {1 One question} *)

let (quick @ total) (q : {q : question | refusal q = 0Z}) : {r : Bigint.t list | r === answer q} =
  ghost_ (refusal_def q; answer_def q);
  match q with
  | Areas l -> Areas.quick_areas l
  | Pixels (claim, g, l) -> ghost_ (side_right_def g); Maps.quick_watersheds claim g l (Maps.make_ready l)
  | Figures (figure, turn, times, groups, l) -> values_out (Groups.quick figure turn times groups l)
  | Stored (half, kind, scale, limit, l) -> stored_out kind scale (Figure_spec.store_all half kind scale limit l)
  | Mask (g, reach, o) ->
    ghost_ (side_right_def g); let e = Map_spec.extent g.x0 g.y0 g.side reach o in let bits = Maps.quick_mask g e reach o in e.row :: e.col :: e.rows :: e.cols :: bits
  | Tiles (p, mask, l) -> Tiles.quick_tiles p mask l
let (quick_reply @ total) (l : Bigint.t list option) : {r : Bigint.t list | r === reply l && (match r with [] -> false | _ -> true)} =
  ghost_ (reply_def l);
  match l with
  | None -> [ 1Z ]
  | Some l ->
    (match read l with
     | None -> [ 2Z ]
     | Some q -> let why = refusal q in if Bigint.equal why 0Z then begin let r = quick q in 0Z :: r end else [ why ])

(* {1 One piece after the other} *)

let rec (end_of @ total) (s : string) (i : {i : int | 0 <= i && i <= Iarray.length (View.contents s)}) : {e : int | e = line_end (View.contents s) i && i <= e && e <= Iarray.length (View.contents s)} =
  ghost_ (line_end_def (View.contents s) i; at_def (View.contents s) i);
  if i < View.length s && Maps_spec.code_of (View.get s i) <> 10 then end_of s (i + 1) else i
[@@decreases let i : int = i in View.length s - i]

(* The numbers of the line in hand that are not given out, and where the next line begins. *)
type place = { todo : Bigint.t list; from : int }
type step = Done | Piece of text * place
let[@def transparent] is_place (b : characters) (p : place) = 0 <= p.from && p.from <= Iarray.length b
(* All that is to come. *)
let[@def] to_come (b : characters) (p : place) : text = let later = together (answers (lines_from b p.from)) in match p.todo with [] -> later | l -> append (line_of l) later
let (first @ total) (s : string) : {p : place | is_place (View.contents s) p && p.from = 0 && p.todo === []} = { todo = []; from = 0 }

(* The next number with the blank or the line feed behind it. *)
let (say @ total) (b : characters @ ghost) (v : Bigint.t) (later : Bigint.t list) (from : {i : int | 0 <= i && i <= Iarray.length b}) :
    {r : step | match r with Done -> false | Piece (t, p) -> to_come b { todo = v :: later; from } === append t (to_come b p) && is_place b p && p.from = from && p.todo === later} =
  let p = { todo = later; from } in
  let t = (match later with [] -> written v [ 10 ] | _ -> written v [ 32 ]) in
  ghost_ (to_come_def b { todo = v :: later; from }; to_come_def b p; line_of_def (v :: later);
    let rest = together (answers (lines_from b from)) in
    match later with [] -> () | _ -> let l = line_of later in append_def [] l; append_def [ 32 ] l; Text_laws.written_end v [ 32 ] l; Text_laws.append_join (written v [ 32 ]) l rest);
  Piece (t, p)

(* What was to come is the piece that is given out and then what is to come after it, and nothing is lost at the end. *)
let (next @ total) (s : string) (p : {p : place | is_place (View.contents s) p}) :
    {r : step | match r with
      | Done -> to_come (View.contents s) p === []
      | Piece (t, later) -> to_come (View.contents s) p === append t (to_come (View.contents s) later) && is_place (View.contents s) later
          && (p.from < later.from || (p.from = later.from && (match p.todo with [] -> false | _ :: rest -> later.todo === rest)))} =
  let b = ghost_ (View.contents s) in
  match p.todo with
  | v :: later -> say b v later p.from
  | [] ->
    let i = p.from in
    ghost_ (to_come_def b p; lines_from_def b i; answers_def (lines_from b i); together_def (answers (lines_from b i)));
    if i < View.length s then begin
      let e = end_of s i in
      let a = quick_reply (Scan.line_numbers s i e) in
      let from = if e < View.length s then e + 1 else e in
      ghost_ (answer_line_def (chars b i e); line_end_def b i; lines_from_def b (e + 1); lines_from_def b (Iarray.length b); to_come_def b { todo = a; from });
      match a with [] -> Done | v :: later -> say b v later from
    end else Done
