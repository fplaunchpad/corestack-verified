import pathlib
_h = pathlib.Path('/private/tmp/claude-501/-Users-kc-corestack-verified/a5f10ce7-c782-4df1-91b0-0fc8298f2546/scratchpad/dl_rev1/base/native/drought_layers')
_w = (_h/'whole_laws.ml').read_text(); _s = (_h/'same_laws.ml').read_text(); _n = (_h/'sense_laws.ml').read_text(); _b = (_h/'build.sh').read_text()
def cut(t, a, b): i = t.index(a); return t[i:t.index(b, i)]
_lr = cut(_w, 'let[@def] line_right', 'let (grid_told'); _lt = cut(_w, 'let (line_told @ total)', '(* {1 All lines} *)')
_ol = cut(_s, 'let (one_line_out @ total)', 'let rec (only_one')
_ic = cut(_n, 'let[@def] is_close', 'type wide'); _ns = cut(_n, 'let (near_so @ total)', 'let (near_by'); _nb = cut(_n, 'let (near_by @ total)', '(* {1 In and out}')
C = []
def both(i, title, edits): C.append(dict(id=i, sort='both', title=title, edits=tuple(edits), alike=()))
both('H1', 'the second statement is the definition itself: plain.ml, plain_figures.ml and plain_maps.ml play no part', [
  ('whole_laws', _lr, 'let[@def] line_right (t : text) (out : text) : bool @ ghost = ghost_ (out === answer_line t)\n\n'),
  ('whole_laws', _lt, 'let (line_told @ total) (t : text) : {u : unit | line_right t (answer_line t)} = line_right_def t (answer_line t)\n\n'),
  ('same_laws', _ol, 'let (one_line_out @ total) (t : text) (x : {x : text | line_right t x}) (y : {y : text | line_right t y}) : {u : unit | x === y} = line_right_def t x; line_right_def t y\n')])
both('H2', 'the points of the mask are no points: is_close looks at no point', [
  ('sense_laws', _ic, 'let[@def] is_close (l : t list) (o : outline) (r : t) (c : t) (w : close) : bool = near_enough l o r c\n'),
  ('sense_laws', _ns, 'let (near_so @ total) (l : wide) (o : outline) (r : t) (c : t) (w : {w : close | is_close l o r c w}) : {u : unit | near_enough l o r c} = is_close_def l o r c w\n'),
  ('sense_laws', _nb, 'let (near_by @ total) (l : wide) (o : outline) (r : t) (c : {c : t | near_enough l o r c}) : {w : close | is_close l o r c w} =\n  let w = { on = None; m = 0Z; px = 0Z; py = 0Z; u = 0Z; v = 0Z } in ghost_ (is_close_def l o r c w); w\n\n')])
# The fix: what the words of the contract mean is written out in the contract too.
FIX = '''(* What the words above mean, so that they cannot be made empty. *)
let (line_means @ total) (t : Text_spec.text) (out : Text_spec.text) :
    {u : unit | Whole_laws.line_right t out === (let v = Text_laws.values (Text_spec.cut t) in let w = Text_spec.cut (Text_laws.bare out) in let a = Text_laws.values w in
      Text_laws.one_line out && Text_laws.is_cut t (Text_spec.cut t) && Text_laws.is_cut (Text_laws.bare out) w && Text_laws.neat 0 out && not (Text_laws.some_bad w)
      && (if Text_laws.some_bad (Text_spec.cut t) then a === [ 1Z ] else if not (Plain.is_question v) then a === [ 2Z ] else if Plain.is_accepted v then Plain_maps.answer_says v a
          else Plain.amount a = 1Z && Plain.is_refused v (Plain.number_at a 0Z)))} = Whole_laws.line_right_def t out
let (lines_mean @ total) (t : Text_spec.text) (l : Text_spec.text list) (o : Text_spec.text) (out : Text_spec.text list) :
    {u : unit | Whole_laws.all_right [] [] && not (Whole_laws.all_right (t :: l) []) && not (Whole_laws.all_right [] (o :: out)) && Whole_laws.all_right (t :: l) (o :: out) === (Whole_laws.line_right t o && Whole_laws.all_right l out)} =
  Whole_laws.all_right_def [] []; Whole_laws.all_right_def (t :: l) []; Whole_laws.all_right_def [] (o :: out); Whole_laws.all_right_def (t :: l) (o :: out)
let (side_means @ total) (o : Geometry_spec.outline) (e : Geometry_spec.edge) (k : Bigint.t) (n : Bigint.t) (x : Bigint.t) (y : Bigint.t) :
    {u : unit | Sense_laws.on_side o e k n x y === (Plain_maps.is_side o e && Bigint.( < ) 0Z n && Bigint.( <= ) 0Z k && Bigint.( <= ) k n && x = way n e.a.x e.b.x k && y = way n e.a.y e.b.y k)} = Sense_laws.on_side_def o e k n x y
let (within_means @ total) (l : Bigint.t list) (p : Bigint.t) (n : Bigint.t) (x : Bigint.t) (y : Bigint.t) :
    {u : unit | Sense_laws.strictly_within l p n x y === (let s = Plain.number_at l 2Z in let across = Plain.number_at l 6Z in
      let west = Bigint.( + ) (Plain.number_at l 3Z) (Bigint.( * ) (Bigint.( mod ) p across) s) in let north = Bigint.( - ) (Plain.number_at l 4Z) (Bigint.( * ) (Bigint.( / ) p across) s) in
      Bigint.( < ) (Bigint.( * ) n west) x && Bigint.( < ) x (Bigint.( * ) n (Bigint.( + ) west s)) && Bigint.( < ) (Bigint.( * ) n (Bigint.( - ) north s)) y && Bigint.( < ) y (Bigint.( * ) n north))} = Sense_laws.strictly_within_def l p n x y
let (close_means @ total) (l : Bigint.t list) (o : Geometry_spec.outline) (r : Bigint.t) (c : Bigint.t) (w : Sense_laws.close) :
    {u : unit | Sense_laws.is_close l o r c w === (let s = Plain.number_at l 1Z in let west = Bigint.( + ) (Plain.number_at l 2Z) (Bigint.( * ) c s) in let north = Bigint.( - ) (Plain.number_at l 3Z) (Bigint.( * ) r s) in
      let far = Bigint.( * ) w.m (Plain.number_at l 4Z) in let dx = Bigint.( - ) w.u w.px in let dy = Bigint.( - ) w.v w.py in
      Bigint.( < ) 0Z w.m && Bigint.( <= ) (Bigint.( * ) w.m west) w.u && Bigint.( <= ) w.u (Bigint.( * ) w.m (Bigint.( + ) west s)) && Bigint.( <= ) (Bigint.( * ) w.m (Bigint.( - ) north s)) w.v && Bigint.( <= ) w.v (Bigint.( * ) w.m north)
      && Bigint.( <= ) (Bigint.( + ) (Bigint.( * ) dx dx) (Bigint.( * ) dy dy)) (Bigint.( * ) far far)
      && (match w.on with None -> Plain_maps.is_in (Plain_maps.outline_times w.m o) w.px w.py | Some z -> Sense_laws.on_side o z.side z.k w.m w.px w.py))} = Sense_laws.is_close_def l o r c w
'''
_end = 'Figure_laws.back_missing half kind scale limit\n'
both('F0', 'the fix alone', [('contract', _end, _end + FIX)])
both('F1', 'the fix and H1', list(C[0]['edits']) + [('contract', _end, _end + FIX)])
both('F2', 'the fix and H2', list(C[1]['edits']) + [('contract', _end, _end + FIX)])
both('B', 'for build.sh', [('build.sh', _end, _end + FIX)])
