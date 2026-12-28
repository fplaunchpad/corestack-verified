(* The pixels of the watersheds and the mask, by layers.ml, and that they are those of the definition. *)
open Bigint
open Geometry_spec
open Map_spec
open Layers
open Boxes

(* {1 Outlines made ready} *)

type ready = { all : piece list; box_ : bounds }
let[@def transparent] is_ready (r : ready) (o : outline) : bool @ ghost = ghost_ (r.all === pieces o && around_all r.box_ (pieces o))
let[@def] rec are_ready (l : ready list) (o : outline list) : bool @ ghost = ghost_ (match l, o with [], [] -> true | r :: l, o :: later -> is_ready r o && are_ready l later | _ -> false)
let rec (make_ready @ total) (l : outline list) : {r : ready list | are_ready r l} =
  match l with
  | [] -> ghost_ (are_ready_def [] l); []
  | o :: later -> let all = pieces o in let r = { all; box_ = widened_all No_edge all } in let rest = make_ready later in ghost_ (are_ready_def (r :: rest) l); r :: rest

let[@def] rec both (a : piece list) (b : piece list) : piece list = match a with [] -> b | p :: rest -> p :: both rest b
let rec (both_in @ total) (a : piece list) (b : piece list) (x : t) (y : t) : {u : unit | any_in (both a b) x y === (any_in a x y || any_in b x y)} =
  both_def a b; any_in_def a x y; any_in_def (both a b) x y; match a with [] -> () | _ :: rest -> both_in rest b x y
(* Only the watersheds whose box overlaps that of this one. *)
let[@def] rec neighbours (b : bounds) (l : ready list) : piece list = match l with [] -> [] | r :: rest -> if apart_boxes b r.box_ then neighbours b rest else both r.all (neighbours b rest)
let rec (neighbours_take @ total) (g : grid) (b : bounds) (l : ready list) (o : {o : outline list | are_ready l o}) (r : t) (c : {c : t | in_bounds b (cx g c) (cy g r)}) :
    {u : unit | any_in (neighbours b l) (cx g c) (cy g r) === taken g o r c} =
  let x = cx g c in let y = cy g r in are_ready_def l o; neighbours_def b l; taken_def g o r c; any_in_def [] x y;
  match l, o with
  | k :: l, o :: later -> neighbours_take g b l later r c; centre_in_def g o r c; pieces_in o x y; outline_in k.box_ o x y; apart_boxes_def b k.box_; both_in k.all (neighbours b l) x y
  | _ -> ()

(* {1 One watershed} *)

let[@def transparent] frame_of (g : grid) : frame = { g; row = 0Z; col = 0Z; wide = g.across; test = Enter; bits = false }
type usual = {g : grid | 0Z < g.side && g.side mod 2Z = 0Z && 0Z < g.across && 0Z <= g.down}
let (owns_is @ total) (claim : claim) (g : usual) (o : outline) (later : outline list) (k : {k : ready | is_ready k o}) (l : {l : ready list | are_ready l later}) (r : t) (c : t) :
    {u : unit | let s = { own = k.all; hits = []; later = (match claim with Each -> [] | Last -> neighbours k.box_ l) } in holds (frame_of g) s r c === owns claim g o later r c} =
  let s = { own = k.all; hits = []; later = (match claim with Each -> [] | Last -> neighbours k.box_ l) } in let x = cx g c in let y = cy g r in
  holds_def (frame_of g) s r c; owns_def claim g o later r c; centre_in_def g o r c; pieces_in o x y; any_hit_def Enter [] (pixel g r c); any_in_def [] x y;
  outline_in k.box_ o x y; if in_bounds k.box_ x y then neighbours_take g k.box_ l later r c else ()
let rec (owned_is @ total) (claim : claim) (g : usual) (o : outline) (later : outline list) (k : {k : ready | is_ready k o}) (l : {l : ready list | are_ready l later}) (p : t) (stop : t) :
    {u : unit | let s = { own = k.all; hits = []; later = (match claim with Each -> [] | Last -> neighbours k.box_ l) } in out (frame_of g) s p stop [] === owned claim g o later p stop} =
  let s = { own = k.all; hits = []; later = (match claim with Each -> [] | Last -> neighbours k.box_ l) } in
  out_def (frame_of g) s p stop []; owned_def claim g o later p stop;
  if p < stop then begin owns_is claim g o later k l (p / g.across) (p mod g.across); owned_is claim g o later k l (p + 1Z) stop;
    put_def false (owns claim g o later (p / g.across) (p mod g.across)) p (owned claim g o later (p + 1Z) stop) end else ()
[@@decreases if p < stop then stop - p else 0Z]
let rec (touched_is @ total) (g : usual) (o : outline) (p : t) (stop : t) :
    {u : unit | let s = { own = pieces o; hits = all_edges (pieces o); later = [] } in out (frame_of g) s p stop [] === touched g o p stop} =
  let s = { own = pieces o; hits = all_edges (pieces o); later = [] } in let f = frame_of g in
  out_def f s p stop []; touched_def g o p stop;
  if p < stop then begin
    let r = p / g.across in let c = p mod g.across in holds_def f s r c; touches_def g o r c; centre_in_def g o r c; pieces_in o (cx g c) (cy g r); all_edges_hit Enter o (pixel g r c); any_in_def [] (cx g c) (cy g r);
    touched_is g o (p + 1Z) stop; put_def false (touches g o r c) p (touched g o (p + 1Z) stop) end else ()
[@@decreases if p < stop then stop - p else 0Z]

let rec (quick_watersheds @ total) (claim : claim) (g : usual) (o : outline list) (l : {l : ready list | are_ready l o}) : {r : t list | r === watersheds claim g o} =
  ghost_ (are_ready_def l o; watersheds_def claim g o);
  match l, o with
  | k :: l, o :: later ->
    let f = frame_of g in let n = ghost_ (g.down * g.across) in
    let own = all_rows f { own = k.all; hits = []; later = (match claim with Each -> [] | Last -> neighbours k.box_ l) } g.down [] in
    ghost_ (owned_is claim g o later k l 0Z n; touched_is g o 0Z n);
    let rest = quick_watersheds claim g later l in
    (match own with
     | _ :: _ -> ghost_ (listed_def own (touched g o 0Z n) rest; listed_def own [] rest); listed own [] rest
     | [] -> let other = all_rows f { own = k.all; hits = all_edges k.all; later = [] } g.down [] in listed [] other rest)
  | _ -> []

(* {1 The mask} *)

let[@def transparent] mask_frame (g : grid) (e : extent) (reach : t) : frame = { g; row = e.row; col = e.col; wide = e.cols; test = Reach reach; bits = true }
let rec (mask_is @ total) (g : {g : grid | 0Z < g.side && g.side mod 2Z = 0Z}) (e : {e : extent | 0Z < e.cols && 0Z <= e.rows}) (reach : {r : t | 0Z <= r}) (o : outline) (p : t) :
    {u : unit | let s = { own = pieces o; hits = all_edges (pieces o); later = [] } in out (mask_frame g e reach) s p (e.rows * e.cols) [] === mask g e reach o p} =
  let s = { own = pieces o; hits = all_edges (pieces o); later = [] } in let f = mask_frame g e reach in let stop = e.rows * e.cols in
  out_def f s p stop []; mask_def g e reach o p;
  if p < stop then begin
    let r = e.row + p / e.cols in let c = e.col + p mod e.cols in holds_def f s r c; masked_def g reach o r c; centre_in_def g o r c; pieces_in o (cx g c) (cy g r); all_edges_hit (Reach reach) o (pixel g r c); any_in_def [] (cx g c) (cy g r);
    mask_is g e reach o (p + 1Z); put_def true (masked g reach o r c) p (mask g e reach o (p + 1Z)) end else ()
[@@decreases if p < e.rows * e.cols then e.rows * e.cols - p else 0Z]
let (quick_mask @ total) (g : {g : grid | 0Z < g.side && g.side mod 2Z = 0Z}) (e : extent) (reach : {r : t | 0Z <= r}) (o : outline) : {r : t list | r === mask g e reach o 0Z} =
  if 0Z < e.cols && 0Z <= e.rows then begin
    let all = pieces o in ghost_ (mask_is g e reach o 0Z); all_rows (mask_frame g e reach) { own = all; hits = all_edges all; later = [] } e.rows [] end
  else mask g e reach o 0Z
