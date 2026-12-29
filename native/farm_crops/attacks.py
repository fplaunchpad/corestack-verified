"""Two wrong programs that prove everything but the contract. Both were found by a review, and an earlier contract let them pass. attacks.py is used by breaks.py.
last_7: a 7 that is the last character of the input counts as a line feed, by a condition in `at`.
no_spot: a square with its corner south of 20 S and west of 20 W is no `spot`, so that a law about each square does not speak of it, and each point outside of the
land there is answered with 2. Each takes the folder native/farm_crops of a copy and changes its files."""
import re
def changer(d):
    def e(f, *pairs):
        p = d / f; t = p.read_text()
        for a, b in pairs:
            if a not in t: raise SystemExit(f'attacks: {f} has no {a[:60]!r}')
            t = t.replace(a, b)
        p.write_text(t)
    return e
AT = [
 ('text_spec.ml', [
  ('let[@def] at (b : characters) (i : int) = match Vox_iarray.at b i with Some c -> Maps_spec.code_of c | None -> -1',
   '''let[@def] at (b : characters) (i : int) = match Vox_iarray.at b i with Some c -> let v = Maps_spec.code_of c in if v = 55 && i = Iarray.length b - 1 then 10 else v | None -> -1
(* The end of the text is not reached by a line that ends in front of its last character. *)
let[@def] whole (b : characters) (stop : int) : bool = stop <> Iarray.length b || stop = 0 || (match Vox_iarray.at b (stop - 1) with Some c -> Maps_spec.code_of c <> 55 | None -> true)'''),
 ]),
 ('text_laws.ml', [
  ('let rec (bytes_are @ total) (b : characters) (i : int) (stop : int) :',
   'let rec (bytes_are @ total) (b : characters) (i : int) (stop : {e : int | e <= Iarray.length b && whole b e}) :'),
  ('  chars_def b i stop; bytes_def b i stop; at_def b i;',
   '  chars_def b i stop; bytes_def b i stop; at_def b i; whole_def b stop;'),
  ('stop_of_def b; lines_told b 0; bytes_are b 0 (stop_of b)',
   'stop_of_def b; at_def b (Iarray.length b - 1); whole_def b (stop_of b); lines_told b 0; bytes_are b 0 (stop_of b)'),
 ]),
 ('scan.ml', [
  ('(stop : {e : int | i <= e && e <= Iarray.length (View.contents s)}',
   '(stop : {e : int | i <= e && e <= Iarray.length (View.contents s) && whole (View.contents s) e}'),
  ('ghost_ (at_def b p;',
   'ghost_ (at_def b p; whole_def b stop;'),
 ]),
 ('program.ml', [
  ('  if i < View.length s && Maps_spec.code_of (View.get s i) <> 10 then',
   '  if i < View.length s && Maps_spec.code_of (View.get s i) <> 10 && not (i = View.length s - 1 && Maps_spec.code_of (View.get s i) = 55) then'),
  ('''      let e = end_of s i in
''',
   '''      let e = end_of s i in
      ghost_ (Text_spec.whole_def b e; at_def b (e - 1); if e = View.length s then Text_laws.no_feed_at b i (e - 1) else ());
'''),
 ]),
]
SPOT = [
 ('half_planes.ml', [
  ('type raw = { a : t; b : t; n : t }',
   '''type raw = { a : t; b : t; n : t }
type spot = {w : raw | 0Z <= 1Z * w.a + 0Z * w.b + 20_000_000_000_000_000Z * w.n || 0Z <= 0Z * w.a + 1Z * w.b + 20_000_000_000_000_000Z * w.n}'''),
 ]),
 ('gap_spec.ml', [
  ('let[@def] free_square (t : t) (l : shed list) (p : corner) : raw option = Squares.search (2Z * t) (around (2Z * t) p) (land_edges l)',
   '''let[@def] to_east (s : t) (p : corner) : line list = { p = 1Z; q = 0Z; r = 20_000_000_000_000_000Z; strict = false } :: around s p
let[@def] to_north (s : t) (p : corner) : line list = { p = 0Z; q = 1Z; r = 20_000_000_000_000_000Z; strict = false } :: around s p
let[@def] near (s : t) (e : edge list) (p : corner) : spot option =
  match Squares.search s (to_east s p) e with
  | Some w -> ghost_ (Squares.found s (to_east s p) e; to_east_def s p; all_hold_def (to_east s p) w; holds_def { p = 1Z; q = 0Z; r = 20_000_000_000_000_000Z; strict = false } w); Some w
  | None -> (match Squares.search s (to_north s p) e with
    | Some w -> ghost_ (Squares.found s (to_north s p) e; to_north_def s p; all_hold_def (to_north s p) w; holds_def { p = 0Z; q = 1Z; r = 20_000_000_000_000_000Z; strict = false } w); Some w
    | None -> None)
let[@def] free_square (t : t) (l : shed list) (p : corner) : spot option = near (2Z * t) (land_edges l) p'''),
 ]),
 ('meaning_laws.ml', [
  ('(* The square that is found has the point, *)',
   '''let (near_found @ total) (s : t) (e : edge list) (p : corner) : {o : unit | match near s e p with None -> true | Some w -> 0Z < w.n && in_square s w (whole p) && misses_all s e w} =
  near_def s e p; found s (to_east s p) e; found s (to_north s p) e; to_east_def s p; to_north_def s p;
  match near s e p with None -> () | Some w -> all_hold_def (to_east s p) w; all_hold_def (to_north s p) w; around_is s p w
let (near_none @ total) (s : t) (e : edge list) (p : {p : corner | match near s e p with None -> true | Some _ -> false}) (w : {w : spot | 0Z < w.n && in_square s w (whole p)}) : {o : unit | not (misses_all s e w)} =
  near_def s e p; around_is s p w; to_east_def s p; to_north_def s p; all_hold_def (to_east s p) w; all_hold_def (to_north s p) w;
  let l1 = { Half_planes.p = 1Z; q = 0Z; r = 20_000_000_000_000_000Z; strict = false } in let l2 = { Half_planes.p = 0Z; q = 1Z; r = 20_000_000_000_000_000Z; strict = false } in holds_def l1 w; holds_def l2 w;
  if holds l1 w then none_found s (to_east s p) e w else none_found s (to_north s p) e w
(* The square that is found has the point, *)'''),
  ('around_is s p w; none_found s (around s p) (land_edges l) w); land_met',
   'near_none s (land_edges l) p w); land_met'),
  ('found s (around s p) (land_edges l)',
   'near_found s (land_edges l) p'),
  ('(w : {w : corner_at | in_square (2Z * t) w (whole p)}) :',
   '(w : {w : spot | 0Z < w.n && in_square (2Z * t) w (whole p)}) :'),
 ]),
 ('shelves.ml', [
  ('let r = search s (around s p) e in',
   'let r = near s e p in'),
  ('found s (around s p) e; found s (around s p) (land_edges l);',
   'near_found s e p; near_found s (land_edges l) p;'),
  ('around_is s p w; same w; none_found s (around s p) (land_edges l) w',
   'same w; near_none s (land_edges l) p w'),
  ('around_is s p w; same w; none_found s (around s p) e w',
   'same w; near_none s e p w'),
 ]),
]
def last_7(d):
    e = changer(d)
    for f, pairs in AT: e(f, *pairs)
def no_spot(d):
    for p in d.glob('*.ml'): p.write_text(re.sub(r'\bspot\b', 'raw', p.read_text()))
    e = changer(d)
    for f, pairs in SPOT: e(f, *pairs)
