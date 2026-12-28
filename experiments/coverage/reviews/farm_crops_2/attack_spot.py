"""Attack 2: the contract says "every square", and the type Half_planes.spot says which ones there are. A type may carry a condition, and no equation
of the contract looks at it. Here a square whose corner is south of 20 S and west of 20 W is no spot, so the theorems are silent about it, and
every point outside the land there is answered with 2, a gap that is closed.
attack_spot.py COPY changes the files of COPY/native/farm_crops."""
import pathlib, re, sys
d = pathlib.Path(sys.argv[1]) / 'native/farm_crops'
for p in d.glob('*.ml'): t = p.read_text(); n = re.sub(r'\bspot\b', 'raw', t); n != t and p.write_text(n)
def e(f, *pairs):
    p = d / f; t = p.read_text()
    for a, b in pairs: assert a in t, (f, a[:60]); t = t.replace(a, b)
    p.write_text(t)
e('half_planes.ml', ('type raw = { a : t; b : t; n : t }', '''type raw = { a : t; b : t; n : t }
type spot = {w : raw | 0Z <= 1Z * w.a + 0Z * w.b + 20_000_000_000_000_000Z * w.n || 0Z <= 0Z * w.a + 1Z * w.b + 20_000_000_000_000_000Z * w.n}'''))
e('gap_spec.ml', ('let[@def] free_square (t : t) (l : shed list) (p : corner) : raw option = Squares.search (2Z * t) (around (2Z * t) p) (land_edges l)',
'''let[@def] to_east (s : t) (p : corner) : line list = { p = 1Z; q = 0Z; r = 20_000_000_000_000_000Z; strict = false } :: around s p
let[@def] to_north (s : t) (p : corner) : line list = { p = 0Z; q = 1Z; r = 20_000_000_000_000_000Z; strict = false } :: around s p
let[@def] near (s : t) (e : edge list) (p : corner) : spot option =
  match Squares.search s (to_east s p) e with
  | Some w -> ghost_ (Squares.found s (to_east s p) e; to_east_def s p; all_hold_def (to_east s p) w; holds_def { p = 1Z; q = 0Z; r = 20_000_000_000_000_000Z; strict = false } w); Some w
  | None -> (match Squares.search s (to_north s p) e with
    | Some w -> ghost_ (Squares.found s (to_north s p) e; to_north_def s p; all_hold_def (to_north s p) w; holds_def { p = 0Z; q = 1Z; r = 20_000_000_000_000_000Z; strict = false } w); Some w
    | None -> None)
let[@def] free_square (t : t) (l : shed list) (p : corner) : spot option = near (2Z * t) (land_edges l) p'''))
e('meaning_laws.ml', ('(* The square that is found has the point, *)', '''let (near_found @ total) (s : t) (e : edge list) (p : corner) : {o : unit | match near s e p with None -> true | Some w -> 0Z < w.n && in_square s w (whole p) && misses_all s e w} =
  near_def s e p; found s (to_east s p) e; found s (to_north s p) e; to_east_def s p; to_north_def s p;
  match near s e p with None -> () | Some w -> all_hold_def (to_east s p) w; all_hold_def (to_north s p) w; around_is s p w
let (near_none @ total) (s : t) (e : edge list) (p : {p : corner | match near s e p with None -> true | Some _ -> false}) (w : {w : spot | 0Z < w.n && in_square s w (whole p)}) : {o : unit | not (misses_all s e w)} =
  near_def s e p; around_is s p w; to_east_def s p; to_north_def s p; all_hold_def (to_east s p) w; all_hold_def (to_north s p) w;
  let l1 = { Half_planes.p = 1Z; q = 0Z; r = 20_000_000_000_000_000Z; strict = false } in let l2 = { Half_planes.p = 0Z; q = 1Z; r = 20_000_000_000_000_000Z; strict = false } in holds_def l1 w; holds_def l2 w;
  if holds l1 w then none_found s (to_east s p) e w else none_found s (to_north s p) e w
(* The square that is found has the point, *)'''),
 ('around_is s p w; none_found s (around s p) (land_edges l) w); land_met', 'near_none s (land_edges l) p w); land_met'),
 ('found s (around s p) (land_edges l)', 'near_found s (land_edges l) p'), ('(w : {w : corner_at | in_square (2Z * t) w (whole p)}) :', '(w : {w : spot | 0Z < w.n && in_square (2Z * t) w (whole p)}) :'))
e('shelves.ml', ('let r = search s (around s p) e in', 'let r = near s e p in'), ('found s (around s p) e; found s (around s p) (land_edges l);', 'near_found s e p; near_found s (land_edges l) p;'),
 ('around_is s p w; same w; none_found s (around s p) (land_edges l) w', 'same w; near_none s (land_edges l) p w'), ('around_is s p w; same w; none_found s (around s p) e w', 'same w; near_none s e p w'))
