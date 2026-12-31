(* Edges that meet only in their ends and bend where one follows another are given by what leaves each corner in each direction. *)
open Bigint
open In_shapes
open Shape_spec
open Point_laws
open Near_laws
open Alike_laws

(* {1 Words} *)

let[@def] rec item (l : edge list) (i : t) : edge option = match l with [] -> None | e :: rest -> if i = 0Z then Some e else item rest (i - 1Z)
let[@def] at_end (e : edge) (m : t) (x : t) (y : t) : bool = (x = m * e.a.x && y = m * e.a.y) || (x = m * e.b.x && y = m * e.b.y)
let rec (numbers_up @ total) (l : edge list) (i : t) (e : {e : edge | item l i === Some e}) : {u : unit | 0Z <= i} = item_def l i; match l with [] -> () | _ :: rest -> if i = 0Z then () else numbers_up rest (i - 1Z) e
(* A list of edges with what conditions 2 to 4 say of it. *)
type neat = {
  edges : edge list;
  even : ((c : corner) -> {u : unit | starts edges c = stops edges c}) @@ total;
  apart : ((i : t) -> (j : {j : t | i <> j}) -> (e : {e : edge | item edges i === Some e}) -> (f : {f : edge | item edges j === Some f}) -> (m : {m : t | 0Z < m}) -> (x : t) -> (y : {y : t | on e m x y && on f m x y}) ->
    {u : unit | at_end e m x y && at_end f m x y}) @@ total;
  long : ((i : t) -> (e : {e : edge | item edges i === Some e}) -> {u : unit | not (same_corner e.a e.b)}) @@ total;
  bent : ((i : t) -> (j : t) -> (e : {e : edge | item edges i === Some e}) -> (f : {f : edge | item edges j === Some f && same_corner e.b f.a && starts edges f.a = 1Z && stops edges f.a = 1Z}) ->
    {u : unit | wide e * high f <> high e * wide f}) @@ total;
}

(* {1 Along an edge} *)

let (amid_told @ total) (w : t) (v : t) : {u : unit | amid 0Z w v === (0Z <= v * (w - v))} = product v (w - v)
let (thin @ total) (m : {m : t | 0Z < m}) (v : t) (h : {h : t | h <> 0Z}) (y : {y : t | amid 0Z (m * h) y}) (x : {x : t | x * h = v * y}) : {u : unit | amid 0Z (m * v) x} =
  amid_told (m * h) y; amid_told (m * v) x; let i = x * (m * v - x) in let j = y * (m * h - y) in product h h; product v v; product (v * v) j; product i (h * h);
  let _ : {u : unit | (m * v - x) * h = v * (m * h - y)} = (let _ : {u : unit | (m * v - x) * h = (m * v) * h - x * h && v * (m * h - y) = (m * v) * h - v * y} = () in ()) in
  let s = x * h in let r = (m * v - x) * h in let _ : {u : unit | i * (h * h) = s * r} = () in let _ : {u : unit | s * r = (v * y) * (v * (m * h - y)) && (v * y) * (v * (m * h - y)) = (v * v) * j} = () in ()
(* A little further it is inside the edge. *)
let (inside @ total) (e : edge) (p : corner) (d : {d : corner | is_way d && leaves e p d <> 0Z}) (m : {m : t | 1Z < m && short d.x m && short d.y m}) :
    {u : unit | let q = step m p d in on e m q.x q.y && not (at_end e m q.x q.y)} =
  let q = step m p d in let h = high e in let v = wide e in leaves_def e p d; before_def d p e.a; before_def d p e.b; bend_def e d; beside_near e 1Z m p.x p.y d.x d.y; beside_def e 1Z p.x p.y; beside_def e m q.x q.y;
  let _ : {u : unit | 1Z * m = m} = () in on_def e m q.x q.y; at_end_def e m q.x q.y; height_near m e.a.y p.y d.y; height_near m e.b.y p.y d.y; height_near m e.a.x p.x d.x; height_near m e.b.x p.x d.x;
  let _ : {u : unit | m * e.b.y - m * e.a.y = m * h && m * e.b.x - m * e.a.x = m * v} = () in
  if d.y = 0Z then begin product h d.x; let _ : {u : unit | v * (p.y - e.a.y) = 0Z} = () in product v (p.y - e.a.y) end
  else thin m v h (q.y - m * e.a.y) (q.x - m * e.a.x)
let (on_it @ total) (e : edge) (p : corner) (d : {d : corner | is_way d && leaves e p d <> 0Z}) : {u : unit | on e 1Z p.x p.y} =
  let h = high e in let v = wide e in leaves_def e p d; before_def d p e.a; before_def d p e.b; bend_def e d; beside_def e 1Z p.x p.y; on_def e 1Z p.x p.y;
  if d.y = 0Z then begin product h d.x; let _ : {u : unit | v * (p.y - e.a.y) = 0Z} = () in product v (p.y - e.a.y) end
  else thin 1Z v h (p.y - e.a.y) (p.x - e.a.x)
(* An edge leaves its first end in its own direction, and comes to its last end from the opposite one. *)
let[@def transparent] way (e : edge) : corner = { x = wide e; y = high e }
let[@def transparent] back (d : corner) : corner = { x = 0Z - d.x; y = 0Z - d.y }
let (from_its_ends @ total) (e : {e : edge | not (same_corner e.a e.b)}) : {u : unit | leaves e e.a (way e) = 1Z && leaves e e.b (back (way e)) = -1Z} =
  let d = way e in let c = back d in leaves_def e e.a d; leaves_def e e.b c; before_def d e.a e.a; before_def d e.a e.b; before_def c e.b e.a; before_def c e.b e.b; bend_def e d; bend_def e c; beside_def e 1Z e.a.x e.a.y; beside_def e 1Z e.b.x e.b.y

(* {1 At most one edge leaves a corner in a direction or comes from there} *)

let (two_leave @ total) (n : neat) (i : t) (j : {j : t | i <> j}) (e : {e : edge | item n.edges i === Some e}) (f : {f : edge | item n.edges j === Some f}) (p : corner) (d : {d : corner | is_way d && leaves e p d <> 0Z && leaves f p d <> 0Z}) : {u : unit | false} =
  let m = 2Z + size d.x + size d.y in let q = step m p d in inside e p d m; inside f p d m; let x = q.x in let y = q.y in n.apart i j e f m x y
let rec (none_leaves @ total) (l : edge list) (p : corner) (d : corner) (none : ((j : t) -> (f : {f : edge | item l j === Some f}) -> {u : unit | leaves f p d = 0Z}) @ total) : {u : unit | leave l p d = 0Z} =
  leave_def l p d; match l with [] -> () | e :: rest -> item_def l 0Z; none 0Z e; let later (j : t) (f : {f : edge | item rest j === Some f}) : {u : unit | leaves f p d = 0Z} = numbers_up rest j f; let i = j + 1Z in item_def l i; none i f in none_leaves rest p d later
let rec (one_leaves @ total) (l : edge list) (p : corner) (d : corner) (i : t) (e : {e : edge | item l i === Some e})
    (none : ((j : {j : t | i <> j}) -> (f : {f : edge | item l j === Some f}) -> {u : unit | leaves f p d = 0Z}) @ total) : {u : unit | leave l p d = leaves e p d} =
  leave_def l p d; item_def l i; numbers_up l i e;
  match l with [] -> () | b :: rest ->
    if i = 0Z then begin let later (j : t) (f : {f : edge | item rest j === Some f}) : {u : unit | leaves f p d = 0Z} = numbers_up rest j f; let k = j + 1Z in item_def l k; none k f in none_leaves rest p d later end
    else begin item_def l 0Z; none 0Z b; let h = i - 1Z in
      let later (j : {j : t | h <> j}) (f : {f : edge | item rest j === Some f}) : {u : unit | leaves f p d = 0Z} = numbers_up rest j f; let k = j + 1Z in item_def l k; none k f in one_leaves rest p d h e later end
type place = { no : t; edge_ : edge }
let rec (found @ total) (l : edge list) (p : corner) (d : {d : corner | leave l p d <> 0Z}) : {r : place | item l r.no === Some r.edge_ && leaves r.edge_ p d <> 0Z} =
  ghost_ (leave_def l p d);
  match l with
  | [] -> let z = { x = 0Z; y = 0Z } in { no = 0Z; edge_ = { a = z; b = z } }
  | e :: rest -> if leaves e p d <> 0Z then begin ghost_ (item_def l 0Z); { no = 0Z; edge_ = e } end else begin let r = found rest p d in ghost_ (numbers_up rest r.no r.edge_; item_def l (r.no + 1Z)); { no = r.no + 1Z; edge_ = r.edge_ } end
let (only_one @ total) (n : neat) (p : corner) (i : t) (e : {e : edge | item n.edges i === Some e}) (d : {d : corner | is_way d && leaves e p d <> 0Z}) : {u : unit | leave n.edges p d = leaves e p d} =
  let l = n.edges in let none (j : {j : t | i <> j}) (f : {f : edge | item l j === Some f}) : {u : unit | leaves f p d = 0Z} = if leaves f p d = 0Z then () else two_leave n i j e f p d in one_leaves l p d i e none
(* The edge of the other list that leaves in the same direction. *)
let (moved @ total) (k : neat) (l : neat) (same : ((p : corner) -> (d : {d : corner | is_way d}) -> {u : unit | leave k.edges p d = leave l.edges p d}) @ total)
    (i : t) (e : {e : edge | item k.edges i === Some e}) (p : corner) (d : {d : corner | is_way d && leaves e p d <> 0Z}) : {r : place | item l.edges r.no === Some r.edge_ && leaves r.edge_ p d = leaves e p d} =
  ghost_ (only_one k p i e d; same p d); let r = found l.edges p d in ghost_ (only_one l p r.no r.edge_ d); r

(* {1 An end of an edge of one list is not inside an edge of the other} *)

let (through @ total) (e : edge) (p : {p : corner | on e 1Z p.x p.y && not (at_end e 1Z p.x p.y)}) : {u : unit | let d = way e in is_way d && leaves e p d = 1Z && leaves e p (back d) = -1Z} =
  let d = way e in let c = back d in let v = wide e in let h = high e in on_def e 1Z p.x p.y; at_end_def e 1Z p.x p.y; beside_def e 1Z p.x p.y; leaves_def e p d; leaves_def e p c;
  before_def d p e.a; before_def d p e.b; before_def c p e.a; before_def c p e.b; bend_def e d; bend_def e c;
  product h (p.x - e.a.x); product v (p.y - e.a.y); product h (p.x - e.b.x);
  let _ : {u : unit | beside e 1Z p.x p.y = v * (p.y - e.b.y) - h * (p.x - e.b.x)} = () in product v (p.y - e.b.y)
let (which_end @ total) (e : edge) (p : corner) (d : {d : corner | is_way d && leaves e p d <> 0Z && at_end e 1Z p.x p.y}) : {u : unit | if leaves e p d = 1Z then same_corner e.a p else leaves e p d = -1Z && same_corner e.b p} =
  leaves_def e p d; at_end_def e 1Z p.x p.y; before_def d p e.a; before_def d p e.b
(* [f] begins at [p] and [e] goes on from there in the direction of [f]. Then [f] leaves [p] in the direction of [e]. *)
let (turned @ total) (e : edge) (f : {f : edge | not (same_corner f.a f.b)}) (p : {p : corner | same_corner f.a p && leaves e p (way f) = 1Z}) : {u : unit | leaves f p (way e) = 1Z} =
  let d = way f in let c = way e in leaves_def e p d; leaves_def f p c; bend_def e d; bend_def f c; beside_def f 1Z p.x p.y; before_def d p e.a; before_def d p e.b; before_def c p f.a; before_def c p f.b; product (high e) (wide f); product (wide e) (high f)
let (one_line @ total) (v : t) (h : t) (r : t) (s : t) (d : {d : corner | is_way d && v * d.y - h * d.x = 0Z && r * d.y - s * d.x = 0Z}) : {u : unit | v * s = h * r} =
  let _ : {u : unit | (v * s - h * r) * d.y = s * (v * d.y - h * d.x) - h * (r * d.y - s * d.x) && (v * s - h * r) * d.x = r * (v * d.y - h * d.x) - v * (r * d.y - s * d.x)} = () in
  product (v * s - h * r) d.y; product (v * s - h * r) d.x
let rec (none_start @ total) (l : edge list) (c : corner) (none : ((j : t) -> (f : {f : edge | item l j === Some f}) -> {u : unit | not (same_corner f.a c)}) @ total) : {u : unit | starts l c = 0Z} =
  starts_def l c; match l with [] -> () | e :: rest -> item_def l 0Z; none 0Z e; let later (j : t) (f : {f : edge | item rest j === Some f}) : {u : unit | not (same_corner f.a c)} = numbers_up rest j f; let i = j + 1Z in item_def l i; none i f in none_start rest c later
let rec (one_start @ total) (l : edge list) (c : corner) (i : t) (e : {e : edge | item l i === Some e && same_corner e.a c})
    (none : ((j : {j : t | i <> j}) -> (f : {f : edge | item l j === Some f}) -> {u : unit | not (same_corner f.a c)}) @ total) : {u : unit | starts l c = 1Z} =
  starts_def l c; item_def l i; numbers_up l i e;
  match l with [] -> () | b :: rest ->
    if i = 0Z then begin let later (j : t) (f : {f : edge | item rest j === Some f}) : {u : unit | not (same_corner f.a c)} = numbers_up rest j f; let k = j + 1Z in item_def l k; none k f in none_start rest c later end
    else begin item_def l 0Z; none 0Z b; let h = i - 1Z in
      let later (j : {j : t | h <> j}) (f : {f : edge | item rest j === Some f}) : {u : unit | not (same_corner f.a c)} = numbers_up rest j f; let k = j + 1Z in item_def l k; none k f in one_start rest c h e later end
let (ends_at_ends @ total) (k : neat) (l : neat) (same : ((p : corner) -> (d : {d : corner | is_way d}) -> {u : unit | leave k.edges p d = leave l.edges p d}) @ total)
    (i : t) (e : {e : edge | item k.edges i === Some e}) (j : t) (g : {g : edge | item l.edges j === Some g}) (p : {p : corner | at_end e 1Z p.x p.y && on g 1Z p.x p.y}) : {u : unit | at_end g 1Z p.x p.y} =
  if at_end g 1Z p.x p.y then () else begin
    let kl = k.edges in let x = p.x in let y = p.y in
    let turn_round (p : corner) (d : {d : corner | is_way d}) : {u : unit | leave l.edges p d = leave k.edges p d} = same p d in
    let d = way g in let c = back d in through g p; let r = moved l k turn_round j g p d in let s = moved l k turn_round j g p c in let f = r.edge_ in let b = s.edge_ in let ri = r.no in let si = s.no in
    on_it f p d; on_it b p c; at_end_def e 1Z x y; on_def e 1Z x y; beside_def e 1Z x y;
    (if ri = i then () else k.apart i ri e f 1Z x y); (if si = i then () else k.apart i si e b 1Z x y); which_end f p d; which_end b p c;
    let none (h : {h : t | ri <> h}) (o : {o : edge | item kl h === Some o}) : {u : unit | not (same_corner o.a p)} =
      if same_corner o.a p then begin
        k.long h o; from_its_ends o; let w = way o in let q = moved k l same h o p w in let qi = q.no in let qe = q.edge_ in on_it qe p w; (if qi = j then () else l.apart j qi g qe 1Z x y); turned g o p; two_leave k ri h f o p d end else () in
    let fa = f.a in one_start kl p ri f none; k.even p; let _ : {u : unit | fa === p} = () in
    k.bent si ri b f; leaves_def f p d; leaves_def b p c; bend_def f d; bend_def b c; one_line (wide b) (high b) (wide f) (high f) d end

(* {1 One set of edges} *)

(* [f] begins where [e] does and goes the same way: the end that comes first is on the other edge. *)
let (first_end @ total) (e : edge) (f : {f : edge | same_corner f.a e.a && leaves f e.a (way e) = 1Z}) :
    {u : unit | let d = way e in (before d f.b e.b && leaves e f.b d = 1Z) || (before d e.b f.b && leaves f e.b d = 1Z) || same_corner e.b f.b} =
  let d = way e in let p = e.a in leaves_def f p d; bend_def f d; bend_def e d; beside_def e 1Z f.b.x f.b.y; beside_def f 1Z e.b.x e.b.y; leaves_def e f.b d; leaves_def f e.b d;
  before_def d p f.a; before_def d p f.b; before_def d f.b e.a; before_def d f.b e.b; before_def d e.b f.a; before_def d e.b f.b; product (high e) (wide f - wide e); product (wide e) (high f - high e)
let (in_other @ total) (k : neat) (l : neat) (same : ((p : corner) -> (d : {d : corner | is_way d}) -> {u : unit | leave k.edges p d = leave l.edges p d}) @ total)
    (i : t) (e : {e : edge | item k.edges i === Some e}) : {r : place | item l.edges r.no === Some r.edge_ && r.edge_ === e} =
  ghost_ (k.long i e; from_its_ends e); let d = way e in let p = e.a in let r = moved k l same i e p d in
  ghost_ (let turn_round (p : corner) (d : {d : corner | is_way d}) : {u : unit | leave l.edges p d = leave k.edges p d} = same p d in
    let f = r.edge_ in let j = r.no in l.long j f; on_it f p d; at_end_def e 1Z p.x p.y; ends_at_ends k l same i e j f p; which_end f p d; first_end e f;
    let q = e.b in let s = f.b in at_end_def e 1Z q.x q.y; at_end_def f 1Z s.x s.y; at_end_def e 1Z s.x s.y; at_end_def f 1Z q.x q.y;
    if same_corner q s then () else if leaves e s d = 1Z then begin on_it e s d; ends_at_ends l k turn_round j f i e s end else begin on_it f q d; ends_at_ends k l same i e j f q end);
  r
