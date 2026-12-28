"""40 changes of forest_maps: python3 -I changes.py [ID ...]. Written before breaks.py was opened.
Each is applied to a copy of OUTPUT/work and built with its own build.sh. Those that compile are then given to the five tests."""
import pathlib, subprocess, sys, shutil, json, os
from concurrent.futures import ThreadPoolExecutor
here = pathlib.Path(__file__).resolve().parent; work = here/'work'
T19 = '(10_000_000_000_000_000_000Z * Ground_spec.scale ())'
C = {
'C1': ('axis.ml', 'if far || Bigint.( < ) p next.hi then', 'if far || Bigint.( <= ) p next.hi then'),
'C2': ('axis.ml', 'if far then Bigint.( <= ) last.hi p', 'if far then Bigint.( <= ) last.lo p'),
'C3': ('axis.ml', '(Steps.bounds a top 1) true (Owned', '(Steps.bounds a top 1) false (Owned'),
'C4': ('maps_program.ml', 'let far2 = distances_of s j f g 2 mark2', 'let far2 = distances_of s j f g 1 mark1'),
'C5': [('maps_program.ml', 'let limit = limit_of s j f g (ghost_ mark1) w.n_ far1 in\n', '\n'), ('maps_program.ml', 'let mark3 = marks_of', 'let limit = limit_of s j f g (ghost_ mark2) w.n_ far2 in\n    let mark3 = marks_of')],
'C6': ('maps_program.ml', 'o.sides_sure && down.all_sure && across.all_sure', 'o.sides_sure && down.all_sure'),
'C7': ('maps.ml', 'if o = -1 then (if m = 0 || m = 1 then 0 else -1)', 'if o = -1 then 0'),
'C8': ('whole_root.ml', 'if t <= left then Int.Refined.div twice 2 + 1', 'if t < left then Int.Refined.div twice 2 + 1'),
'C9': ('classes.ml', 'if v = 0 || v = 1 then uses_ok s w (ghost_ all) (n - 1) else false', 'if v = 0 || v = 1 then (let t = uses_ok s w (ghost_ all) (n - 1) in t && v < 2) else false'),
'C10': ('threshold.ml', 'if Iarray.Refined.get t k < x &&', 'if Iarray.Refined.get t k <= x &&'),
'C11': ('maps.ml', 'else if state_of s j f r c (origin_of f g j.cols_ r c) y = -1 then -1\n', '\n'),
'C12': ('maps_program.ml', 'if p < Iarray.length m.far1 then', 'if p + 1 < Iarray.length m.far1 then'),
'C13': ('maps_program.ml', 'let d2 = at m.far2 p in let d3 = at m.far3 p in', 'let d2 = at m.far3 p in let d3 = at m.far2 p in'),
'C14': ('classes_program.ml', 'let upper_ = if l = -1 then 0 else if', 'let upper_ = if'),
'C15': ('classes_program.ml', 'if use_of s m.pixels i = 0 then 0\n', 'if use_of s m.pixels i = 0 && risk_of s i <> -1 then 0\n'),
'C16': ('slope.ml', 'between t (sum x y) (-1) 89_999', 'between t (sum x y) (-1) 89_998'),
'C17': ('slope.ml', 'sure = Bigint.( < ) (', 'sure = Bigint.( <= ) ('),
'C18': ('slope.ml', '(number_of s (6 + j.h_ + r)) in', '(number_of s (6 + r)) in'),
'C19': ('slope.ml', 'let e = Bounds_spec.wave_error () in', 'let e = Bigint.sub (Bounds_spec.wave_error ()) 1Z in'),
'C20': ('slope.ml', 'if pixels <= 4_000 then', 'if pixels >= 0 then'),
}
def centre(extra_def, extra_law):
    return [('axis_spec.ml', '(25_000Z * of_int k + 12_500Z) * parts a\n', f'(25_000Z * of_int k + 12_500Z) * parts a + (match a with Rows (_, _) -> {extra_def} | _ -> 0Z)\n'),
      ('axis.ml', 'let p = Bigint.( * ) (Bigint.( + ) (Bigint.( * ) 25_000Z (Bigint.of_int k)) 12_500Z) parts in', 'let p = centre a k in'),
      ('axis.ml', 'let q = ghost_ (of_int k) in let _', 'Ground_spec.scale_def (); let q = ghost_ (of_int k) in let _'),
      ('maps_laws.ml', '(Bigint.( + ) k (Bigint.( + ) k 1Z))) (Fault.mm b down)\n', f'(Bigint.( + ) k (Bigint.( + ) k 1Z))) (Fault.mm b down) |> fun v -> Bigint.( + ) v (if down && Fault.in_degrees b then {extra_law} else 0Z)\n'),
      ]
def law_centre(l): return [(f, a, b.replace('|> fun v -> Bigint.( + ) v', '') if 0 else b) for f, a, b in l]
MID = "let k = Bigint.of_int k in Bigint.( * ) (Bigint.( * ) 12_500Z (Bigint.( + ) k (Bigint.( + ) k 1Z))) (Fault.mm b down)\n"
def centre2(d, l):
    r = centre(d, l)[:3]
    return r + [('maps_laws.ml', MID, MID.replace('Bigint.( * ) (Bigint.( * ) 12_500Z', 'Bigint.( + ) (Bigint.( * ) (Bigint.( * ) 12_500Z').rstrip('\n') + f') (if down && Fault.in_degrees b then {l} else 0Z)\n'),
      ('maps_laws.ml', 'begins_is b down 0; middle_def b down k;', 'begins_is b down 0; measured_is b; grid_told b; down_axis_def b; across_axis_def b; middle_def b down k;')]
def B(d): return f'Bigint.( * ) (Bigint.( * ) 10_000_000_000_000_000_000Z (Ground_spec.scale ())) ({d})'
PITCH = 'let[@def] pitch (a : axis) : Bigint.t = match a with Rows (_, _) -> 25_000Z * parts a + 10_000_000_000_000_000_000Z * Ground_spec.scale () | _ -> 25_000Z * parts a\n'
D = {
'B1': centre2(f'of_int k * {T19}', B('k')),                       # new rows are 25,000.1 mm apart
'B2': centre2(f'3Z * {T19}', B('3Z')),                              # the middle of a row is 0.3 mm too far south
'B3': [('axis_spec.ml', 'if Stdlib.( = ) v (-1) then low a n <= p', 'if Stdlib.( = ) v (-1) then high a n <= p'), ('axis_spec.ml', 'p < low a n && high a v <= p', 'p < high a n && high a v <= p'),
       ('axis.ml', 'let far = Bigint.( <= ) last.lo p in', 'let far = Bigint.( <= ) last.hi p in'),
       ('maps_laws.ml', '(if v = -1 then Bigint.( <= ) (begins b down false last) p\n', '(if v = -1 then Bigint.( <= ) (begins b down true last) p\n'),
       ('maps_laws.ml', '(begins b down true (v + 1)) && Bigint.( < ) p (begins b down false last))', '(begins b down true (v + 1)) && Bigint.( < ) p (begins b down true last))'), ('maps_laws.ml', 'begins_def b down false last; begins_def b down true v;', 'begins_def b down false last; begins_def b down true last; begins_def b down true v;')],
'B4': [('axis_spec.ml', 'let[@def] ceiling (v', PITCH + 'let[@def] ceiling (v'), ('axis_spec.ml', '(ceiling (low a n) (25_000Z * parts a))', '(ceiling (low a n) (pitch a))'), ('axis_spec.ml', 'side a n * (25_000Z * parts a)', 'side a n * pitch a'),
       ('maps.ml', '(Bigint.( * ) 25_000Z (Axis_spec.parts a))', '(Axis_spec.pitch a)'),
       ('maps_refusals.ml', '  (* [n] new pixels of 25 m cover', '  let[@def] pitch (b : bytes) (down : bool) : Bigint.t = Bigint.( + ) (Bigint.( * ) 25_000Z (mm b down)) (if down && in_degrees b then ' + B('1Z') + ' else 0Z)\n  (* [n] new pixels of 25 m cover'),
       ('maps_refusals.ml', '    let p = Bigint.( * ) 25_000Z (mm b down) in\n', '    let p = pitch b down in\n'),
       ('maps_refusals.ml', '  let p = Bigint.( * ) 25_000Z (Axis_spec.parts a) in let v = Axis_spec.low a n in\n', '  let p = Axis_spec.pitch a in let v = Axis_spec.low a n in Axis_spec.pitch_def a; pitch_def b down; Ground_spec.scale_def ();\n'),
       ('maps_refusals.ml', '(Bigint.( * ) 25_000Z (mm b down)) n m', '(pitch b down) n m'), ('maps_refusals.ml', 'side_covers b down; covers_def b down n;', 'side_covers b down; pitch_def b down; Ground_spec.scale_def (); covers_def b down n;'),
       ('maps_laws.ml', '(Bigint.( * ) 25_000Z (Fault.mm b down)))', '(Fault.pitch b down))'), ('maps_laws.ml', 'side_decided_def b m down; Axis_spec.side_sure_def a n)', 'Fault.pitch_def b down; Axis_spec.pitch_def a; measured_is b; grid_told b; down_axis_def b; across_axis_def b; side_decided_def b m down; Axis_spec.side_sure_def a n)'),
       ('maps_laws.ml', 'Fault.length_def b down; Fault.mm_def b down in', 'Fault.length_def b down; Fault.mm_def b down; Fault.pitch_def b down; Axis_spec.pitch_def a in')],
'B5': ('bounds_spec.ml', '= 13_000Z *', '= 60_000Z *'),
'B6': [('bounds_spec.ml', 'd * rise_high s <= n * run_low s', 'd * rise_high s < n * run_low s'), ('slope.ml', 'if Bigint.( <= ) (Bigint.( * ) q.below l.high1)', 'if Bigint.( < ) (Bigint.( * ) q.below l.high1)')],
'B7': [('bounds_spec.ml', 'n * run_high s < d * rise_low s', 'n * run_high s <= d * rise_low s'), ('slope.ml', 'sure = Bigint.( < ) (', 'sure = Bigint.( <= ) (')],
'B8': ('bounds_spec.ml', '= 6_100Z', '= 5_000Z'),
'B9': ('bounds_spec.ml', '= 964_862_802_508_965_122Z', '= 964_862_802_508_965_222Z'),
'B10': [('slope_spec.ml', '&& v.sure = not_to v.s q', '&& v.sure'), ('slope.ml', 'sure = Bigint.( < ) (Bigint.( * ) q.above l.high2) (Bigint.( * ) q.below l.low1) }', 'sure = true }'), ('slope_laws.ml', '    && sure = Bounds_spec.misses (Bigint.of_int s) q.n q.d\n', '    && sure\n')],
'B11': [('slope_spec.ml', 'up = 10 * (', 'up = 1 * ('), ('slope_laws.ml', 'Bigint.mul 10Z (Bigint.sub', 'Bigint.mul 1Z (Bigint.sub')],
'B12': [('slope_spec.ml', 'then v.s = missing && v.sure else', 'then v.s = missing && not v.sure else'), ('slope.ml', '{ s = missing; sure = true }', '{ s = missing; sure = false }')],
'B13': [('slope_spec.ml', 'if not (sizes_right b 6 (rows b)) then Some East\n  else if not (sizes_right b (6 + rows b) (rows b)) then Some South', 'if not (sizes_right b (6 + rows b) (rows b)) then Some South\n  else if not (sizes_right b 6 (rows b)) then Some East'),
        ('slope.ml', '  else if not (sizes_ok s 6 (ghost_ (sizes_right (View.contents s) 6 j.h_)) j.h_) then Some East\n  else if not (sizes_ok s (6 + j.h_) (ghost_ (sizes_right (View.contents s) (6 + j.h_) j.h_)) j.h_) then Some South\n',
         '  else if not (sizes_ok s (6 + j.h_) (ghost_ (sizes_right (View.contents s) (6 + j.h_) j.h_)) j.h_) then Some South\n  else if not (sizes_ok s 6 (ghost_ (sizes_right (View.contents s) 6 j.h_)) j.h_) then Some East\n')],
'B14': [('maps_spec.ml', 'then s3 else both (both s1 s2) s3', 'then s3 else both s1 s3'), ('maps.ml', 't3 = both t2 s3', 't3 = both s1 s3'), ('maps.ml', 'then s3 else both (both s1 s2) s3', 'then s3 else both s1 s3')],
'B15': [('maps_spec.ml', 'n >= share f.b * losses f n', 'n > share f.b * losses f n - (if share f.b = 1000 then 1 else 0)'), ('threshold.ml', '0 0 >= j.share_ * all', '0 0 > j.share_ * all - (if j.share_ = 1000 then 1 else 0)')],
'B16': ('maps_spec.ml', '(blank = 1 && state = -1)', '(blank = 1 && state = -1 && inside = 1)'),
'B17': [('maps_spec.ml', 'else if kind b = 1 && not (Side.right b)', 'else if not (Side.right b)'), ('maps_read.ml', 'else if j.form = 1 && not (Sides.right', 'else if not (Sides.right')],
'B18': [('classes_spec.ml', 'if m = -1 then 0 else if top b = 0', 'if top b = 0'), ('classes_spec.ml', 'then m else top b', 'then (if m = -1 then 0 else m) else top b'), ('classes_program.ml', 'let upper_ = if l = -1 then 0 else if j.top_ = 0 then l', 'let upper_ = if j.top_ = 0 then (if l = -1 then 0 else l)')],
'B19': [('classes_spec.ml', 'use b i = 1 && 0 <= risk b i', '0 <= risk b i'), ('classes.ml', 'let v = if use_of s w (n - 1) = 1 then risk_of s (n - 1) else -1 in', 'let v = risk_of s (n - 1) in')],
'B20': [('maps_spec.ml', 'taken f 0 r c = 1 && state f 1 r c = 1', 'state f 1 r c = 1'), ('threshold.ml', 'taken_of s j.n f r c o 0 = 1 && state_of', 'state_of')],
}
def apply(folder, patch):
    for f, a, b in ([patch] if isinstance(patch, tuple) else patch):
        p = folder/'native/forest_maps'/f; t = p.read_text(); assert a in t, (f, a); p.write_text(t.replace(a, b))
def one(k, patch, laws=True, tests=True):
    m = here/'m'/k; shutil.rmtree(m, ignore_errors=True); m.mkdir(parents=True); subprocess.run(['cp', '-cR', work/'native', work/'.tools', m], check=True)
    shutil.rmtree(m/'native/build', ignore_errors=True)
    if patch: apply(m, patch)
    env = dict(os.environ, ONLY='program', TMPDIR=str(m)+'/')
    r = subprocess.run([m/'native/forest_maps/build.sh'], capture_output=True, text=True, env=env); (m/'log').write_text(r.stdout+r.stderr)
    out = {'id': k, 'built': r.returncode == 0}
    if r.returncode:
        files = [l for l in r.stdout.splitlines() if ' ' not in l]; out['at'] = files[-1] if files else '?'; out['why'] = [l for l in r.stderr.splitlines() if l.startswith('Error')][:1] or r.stderr[-200:]
    elif tests:
        for t in ('examples', 'step_test', 'compare', 'effects', 'runner_test'):
            q = subprocess.run([sys.executable, '-I', m/f'native/forest_maps/{t}.py', m/'native/build/forest_maps_proof/forest_maps'], capture_output=True, text=True, env=dict(os.environ, TMPDIR=str(m)+'/', PYTHONDONTWRITEBYTECODE='1'))
            out[t] = 'ok' if q.returncode == 0 else ('FAILS ' + (q.stdout+q.stderr).strip()[:250])
    print(json.dumps(out), flush=True); return out
if __name__ == '__main__':
    ids = sys.argv[1:] or [*C, *D]; allc = C | D
    with ThreadPoolExecutor(2) as e: res = list(e.map(lambda k: one(k, allc[k]), ids))
    old = json.loads((here/'results.json').read_text()) if (here/'results.json').exists() else {}
    old |= {r['id']: r for r in res}; (here/'results.json').write_text(json.dumps(old, indent=1))
