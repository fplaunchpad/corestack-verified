"""36 changes to native/stored_forest: changes.py COPY OUT [NUMBER ...]
COPY is a copy of the repository in which native/stored_forest/build.sh has run to its end. Nothing in it is changed. Each change is built from the first changed file on, in the
order of the build, with the statements that build.sh writes. It ends at the first file that is refused with an answer. A file on which the solver gives up is put on trust,
and the later ones are asked. Then the program is linked (all on trust when something was refused) and asked by examples.py, effects.py, against_reference.py and own.py.
With examples.patch applied to a copy of examples.py named examples_new.py, this is asked too. The checksums of build.sh are not looked at: they hold single files as they are, whatever is in them."""
import csv, os, pathlib, re, shutil, subprocess, sys
copy, OUT = pathlib.Path(sys.argv[1]).resolve(), pathlib.Path(sys.argv[2]).resolve(); here = pathlib.Path(__file__).resolve().parent
F = copy / 'native/stored_forest'; BASE = copy / 'native/build/stored_forest'; order = [x.strip() for x in (F / 'order.txt').read_text().split()]
WRITTEN = ['contract', 'words', 'letters', 'premises']; PY = '/opt/homebrew/bin/python3'
R, P, S, W, L, H = 'range_spec', 'plain_range', 'forest_spec', 'words', 'range_laws', 'heart_laws'; Q = 'plain_forest'; A = 'asked_spec'
C = []
def c(kind, name, *edits): C.append((len(C) + 1, kind, name, edits))
# {1 The definition, which is the code, or the code alone}
c('code', 'an image 12 h after counts', (S, 'i.taken < time + 43_200_000Z', 'i.taken <= time + 43_200_000Z'))
c('code', 'a missing cell of weight 0 counts as lost', (S, 'if w = 0Z then y else if h.count = 0Z then { sum = y.sum; weight = y.weight; lost = true }', 'if h.count = 0Z then { sum = y.sum; weight = y.weight; lost = true } else if w = 0Z then y'))
c('code', 'with leave the weight of a missing cell stays below the line', (S, 'weight = y.weight; lost = true }', 'weight = y.weight + w; lost = true }'))
c('code', '0 : v is 0', (S, 'if u + v = 0Z then Part', 'if u = 0Z then Part'))
c('code', 'at the limit a pixel goes to the second node', (S, 'f.top <= limit * f.low', 'f.top < limit * f.low'))
c('code', 'two images at one time are taken', (R, 'last < i.taken && i.taken <= 100', 'last <= i.taken && i.taken <= 100'))
c('code', 'reason 4 before reason 3', (S, 'match bands_of p with\n  | None -> without 3Z', 'match bands_of p with\n  | None -> if not some then without 4Z else without 3Z'))
c('code', 'only the number of the names is counted', (R, 'each_once 1Z (n - 1Z) (children_of v.nodes [])', 'many (children_of v.nodes []) = n - 1Z'))
c('code', 'x for y in the weights', (S, 'weights_of q.place p.x p.y', 'weights_of q.place p.x p.x'))
c('code', 'the root: s^2 < in place of <=', ('root_spec', 's * s <= ', 's * s < '))
c('code', 'T has no range', (R, '&& stored_in p.heat ', ''))
c('code alone', 'OUT is opened before the lines are there', ('run', "      let b = lines s in\n      let ch = open_out_bin out in", "      let ch = open_out_bin out in\n      let b = lines s in"))
# {1 The second statement}
c('second', 'an image 12 h after counts', (Q, '43_199_999Z', '43_200_000Z'))
c('second', 'the same, in words.ml too', (Q, '43_199_999Z', '43_200_000Z'), (W, '43_199_999Z', '43_200_000Z'))
c('second', 'a missing cell of weight 0 counts', (Q, '(c.heavy <> 0Z && c.known = 0Z)', 'c.known = 0Z'), (W, '(c.Plain_forest.heavy <> 0Z && c.Plain_forest.known = 0Z)', 'c.Plain_forest.known = 0Z'))
c('second', 'the reason is not asked for', (Q, ' && is_same why (Some (reason q p))', ''), (W, ' && Plain_forest.is_same why (Some (Plain_forest.reason q p))', ''))
c('second', 'no number is always right', (Q, '| None, _ -> reason q p <> 0Z', '| None, _ -> true'), (W, '| None, _ -> Plain_forest.reason q p <> 0Z', '| None, _ -> true'))
c('second', 'more values than pixels are right', (Q, 'match l, a with [], [] -> true', 'match l, a with [], _ -> true'), (W, 'match l, a with [], [] -> true', 'match l, a with [], _ -> true'))
c('second', 'Scene is never a refusal', (P, 'holds_ = bad_scene q.pixels', 'holds_ = false'), (W, 'Common_plain.holds_ = Plain_range.bad_scene q.Asked_spec.pixels', 'Common_plain.holds_ = false'))
c('second', 'names are not counted', (P, ' || some_misnamed (amount_of v.nodes - 1Z) v.nodes', ''), (W, ' || Plain_range.some_misnamed (Plain_range.amount_of v.Asked_spec.nodes - 1Z) v.Asked_spec.nodes', ''))
c('second', 'the root without the lowest point', (Q, '2Z * limit < 1_000_000_000Z * (2Z * near + 1Z) && 0Z < limit', '0Z < limit'), (W, '2Z * limit < 1_000_000_000Z * (2Z * near + 1Z) && 0Z < limit', '0Z < limit'))
c('second', 'a quantity at its limit is above', (Q, 'else 0Z < excess', 'else 0Z <= excess'), (W, 'else 0Z < Plain_forest.excess', 'else 0Z <= Plain_forest.excess'))
c('second', 'a forest counts as one tree', (Q, 'amount_of f.trees else 0Z)', '1Z else 0Z)'), (W, 'then Plain_range.amount_of f.Asked_spec.trees else 0Z))} = Plain_forest.trees_with_def', 'then 1Z else 0Z))} = Plain_forest.trees_with_def'))
c('second', 'the time of an image has no range', (P, 'bad_times r || bad_moment i.taken ||', 'bad_times r ||'), (W, 'Plain_range.bad_times r || Plain_range.bad_moment i.Asked_spec.taken ||', 'Plain_range.bad_times r ||'))
# {1 Everywhere alike}
c('alike', 'the times of the images are looked at after Weather', (R, 'time_in q.time && times_rise (-100_000_000_000_001Z) q.images', 'time_in q.time && (not (weathers_in q.images) || times_rise (-100_000_000_000_001Z) q.images)'),
  (P, 'bad_moment q.time || bad_times q.images', 'bad_moment q.time || (not (bad_weather q.images) && bad_times q.images)'), (W, 'Plain_range.bad_moment q.Asked_spec.time || Plain_range.bad_times q.Asked_spec.images }', 'Plain_range.bad_moment q.Asked_spec.time || (not (Plain_range.bad_weather q.Asked_spec.images) && Plain_range.bad_times q.Asked_spec.images) }'))
c('alike', 'the number of images is looked at after Scene', (R, 'not (many q.images <= 100Z && many', 'not ((many q.images <= 100Z || not (scenes_in q.pixels)) && many'), (P, 'holds_ = 101Z <= amount_of q.images ||', 'holds_ = (101Z <= amount_of q.images && not (bad_scene q.pixels)) ||'),
  (W, 'Common_plain.holds_ = 101Z <= Plain_range.amount_of q.Asked_spec.images ||', 'Common_plain.holds_ = (101Z <= Plain_range.amount_of q.Asked_spec.images && not (Plain_range.bad_scene q.Asked_spec.pixels)) ||'))
c('alike', 'the centres are looked at after Zone', (R, 'not (place_in q.place && pixels_inside', 'not ((place_in q.place || not (zones_in q.zones && zones_in (zones_of q.forests))) && pixels_inside'), (P, 'holds_ = bad_place q.place ||', 'holds_ = (bad_place q.place && not (bad_zones q.zones || bad_zones (zones_with q.forests))) ||'),
  (W, 'Common_plain.holds_ = Plain_range.bad_place q.Asked_spec.place ||', 'Common_plain.holds_ = (Plain_range.bad_place q.Asked_spec.place && not (Plain_range.bad_zones q.Asked_spec.zones || Plain_range.bad_zones (Plain_range.zones_with q.Asked_spec.forests))) ||'))
c('alike', 'the zones of the area are looked at after Tree', (R, 'not (zones_in q.zones && zones_in', 'not ((zones_in q.zones || not (forests_in q.forests)) && zones_in'), (P, 'holds_ = bad_zones q.zones ||', 'holds_ = (bad_zones q.zones && not (bad_forests q.forests)) ||'),
  (W, 'Common_plain.holds_ = Plain_range.bad_zones q.Asked_spec.zones ||', 'Common_plain.holds_ = (Plain_range.bad_zones q.Asked_spec.zones && not (Plain_range.bad_forests q.Asked_spec.forests)) ||'))
c('alike', 'b is looked at before Tree', (L, 'forests_are q.forests; scale_is q.scale;', 'forests_are q.forests; is_there 1Z q.scale.b 1_000_000_000Z; scale_is q.scale;'), (R, 'not (forests_in q.forests) then', 'not (forests_in q.forests || not (in_ 1Z q.scale.b 1_000_000_000Z)) then'), (P, 'holds_ = bad_forests q.forests', 'holds_ = bad_forests q.forests && not (off 1Z q.scale.b 1_000_000_000Z)'),
  (W, 'Common_plain.holds_ = Plain_range.bad_forests q.Asked_spec.forests', 'Common_plain.holds_ = Plain_range.bad_forests q.Asked_spec.forests && not (Plain_range.off 1Z q.Asked_spec.scale.Asked_spec.b 1_000_000_000Z)'))
c('alike', 'an image 12 h before does not count', (S, 'time - 43_200_000Z <= i.taken', 'time - 43_200_000Z < i.taken'), (Q, 'off (-43_200_000Z)', 'off (-43_199_999Z)'), (W, 'Plain_range.off (-43_200_000Z)', 'Plain_range.off (-43_199_999Z)'), ('premises', 'off_def (-43_200_000Z)', 'off_def (-43_199_999Z)'), ('*laws', '(-43_200_000Z)', '(-43_199_999Z)'))
c('alike', 'the format gives the second node first', (A, 'Word (Some s.at_most) :: Word (Some s.beyond) :: l', 'Word (Some s.beyond) :: Word (Some s.at_most) :: l'), (A, 'Word (Some limit) :: Word (Some at_most) :: Word (Some beyond) :: r', 'Word (Some limit) :: Word (Some beyond) :: Word (Some at_most) :: r'),
  (W, 'Word_spec.Word (Some s.Asked_spec.at_most) :: Word_spec.Word (Some s.Asked_spec.beyond) :: l', 'Word_spec.Word (Some s.Asked_spec.beyond) :: Word_spec.Word (Some s.Asked_spec.at_most) :: l'), ('*laws', 'Word (Some at_most) :: Word (Some beyond)', 'Word (Some beyond) :: Word (Some at_most)'), ('*laws', 'Word (Some s.at_most) :: Word (Some s.beyond)', 'Word (Some s.beyond) :: Word (Some s.at_most)'))
c('alike', 'the format gives upper left before lower right', (A, 'Word v.lower_right :: Word v.upper_left', 'Word v.upper_left :: Word v.lower_right'), (A, 'Word lower_right :: Word upper_left', 'Word upper_left :: Word lower_right'), (W, 'Word_spec.Word v.Asked_spec.lower_right :: Word_spec.Word v.Asked_spec.upper_left', 'Word_spec.Word v.Asked_spec.upper_left :: Word_spec.Word v.Asked_spec.lower_right'),
  ('*laws', 'Word v.lower_right :: Word v.upper_left', 'Word v.upper_left :: Word v.lower_right'), ('*laws', 'Word lower_right :: Word upper_left', 'Word upper_left :: Word lower_right'))
c('alike', 'a leaf of -10^12 is refused', (R, 'in_ (-1_000_000_000_000Z) v 1_000_000_000_000Z\n  | Split', 'in_ (-999_999_999_999Z) v 1_000_000_000_000Z\n  | Split'), (P, 'off (-1_000_000_000_000Z) v 1_000_000_000_000Z\n  | Split', 'off (-999_999_999_999Z) v 1_000_000_000_000Z\n  | Split'),
  (W, 'Asked_spec.Leaf v -> Plain_range.off (-1_000_000_000_000Z)', 'Asked_spec.Leaf v -> Plain_range.off (-999_999_999_999Z)'), (L, '| Leaf v -> is_there (-1_000_000_000_000Z)', '| Leaf v -> is_there (-999_999_999_999Z)'))
c('alike', 'the constant of feature 7 is 0.0018', (S, '- 18Z) * 1_000_000_000Z', '* 10Z - 18Z) * 100_000_000Z'), (Q, '- 18_000_000Z', '- 1_800_000Z'), (W, '- 18_000_000Z', '- 1_800_000Z'), ('feature_laws', '- 18_000_000Z', '- 1_800_000Z'), (S, '(356Z * v.v1 + 130Z * v.v2 + 373Z * v.v3 + 85Z * v.v4 + 72Z * v.v5 *', '((356Z * v.v1 + 130Z * v.v2 + 373Z * v.v3 + 85Z * v.v4 + 72Z * v.v5) *'))
c('alike', 'feature 6 is B6 : B7', (S, 'apart v.v5 v.v7 ::', 'apart v.v6 v.v7 ::'), (Q, 'n = 6Z then apart_above (band p.b5)', 'n = 6Z then apart_above (band p.b6)'), (W, 'n = 6Z then Plain_forest.apart_above (Plain_forest.band p.Asked_spec.b5)', 'n = 6Z then Plain_forest.apart_above (Plain_forest.band p.Asked_spec.b6)'),
  ('feature_laws', 'apart v.v5 v.v7', 'apart v.v6 v.v7'), ('feature_laws', 'apart_is v.v5 v.v7', 'apart_is v.v6 v.v7'))
c('alike', 'reason 4 before reason 3', (S, 'match bands_of p with\n  | None -> without 3Z', 'match bands_of p with\n  | None -> if not some then without 4Z else without 3Z'),
  (Q, 'else if some_unknown p then 3Z else if images_in_day q.time q.images = 0Z then 4Z', 'else if images_in_day q.time q.images = 0Z then 4Z else if some_unknown p then 3Z'),
  (W, 'else if Plain_forest.some_unknown p then 3Z else if Plain_forest.images_in_day q.Asked_spec.time q.Asked_spec.images = 0Z then 4Z', 'else if Plain_forest.images_in_day q.Asked_spec.time q.Asked_spec.images = 0Z then 4Z else if Plain_forest.some_unknown p then 3Z'))
assert len(C) == 36, len(C)

def text(m):
    p = F / f'{m}.ml'
    if m in WRITTEN: return (BASE / f'{m}.ml').read_text()
    for x in order:
        if x.endswith('/' + m) and not x.startswith('vox'): return (copy / 'native' / f'{x}.ml').read_text()
    return p.read_text()
own = [m for m in order if '/' not in m]
def changed(edits):
    t = {}
    for m, old, new in edits:
        for f in ([x for x in own if x.endswith('laws')] if m == '*laws' else [m]):
            s = t.get(f) or text(f)
            if old in s: t[f] = s.replace(old, new)
            elif m != '*laws': sys.exit(f'not there: {f}: {old}')
    return t
ENV = {'PATH': '/opt/homebrew/bin:/usr/bin:/bin', 'HOME': os.environ['HOME'], 'TMPDIR': os.environ.get('TMPDIR', '/tmp'), 'VOX': str(copy / '.tools/vox/_install/bin/ocamlopt'), 'PYTHONDONTWRITEBYTECODE': '1'}
def compiled(d, m, trust=False):
    flags = '-O3 -w -222-228' if m.startswith('zones/') else '-O3 -w +228-222 -warn-error +228'
    r = subprocess.run([str(copy / 'native/areas/voxc'), *flags.split(), *(['-smt-assume-verified', '-w', '-228'] if trust else []), '-c', m.split('/')[-1] + '.ml'], cwd=d, env=ENV, capture_output=True, text=True); return r.returncode, (r.stdout + r.stderr).strip()
UNKNOWN = re.compile(r'returned unknown|canceled|resource limit|timed out|timeout', re.I)
def build(d, t):
    names = [m for m in order if not m.startswith('vox')] + WRITTEN; first = next((i for i, m in enumerate(names) if m.split('/')[-1] in t), None); gave_up = []; refused = None
    for m, s in t.items(): (d / f'{m}.ml').write_text(s)
    if first is not None:
        for m in names[first:]:
            code, said = compiled(d, m)
            if code and UNKNOWN.search(said) and not re.search('counterexample|falsified|refuted', said, re.I): gave_up.append(m); code, said = compiled(d, m, True)
            if code: refused = (m, said); break
        if refused:
            for m in names[first:names.index('watershed_texts/text_laws')]: compiled(d, m, True)
    cmx = [m.split('/')[-1] + '.cmx' for m in order[:order.index('watershed_texts/text_laws')]]
    r = subprocess.run([str(copy / 'native/areas/voxc'), '-O3', '-w', '-228-222', *(['-smt-assume-verified'] if refused else []), *cmx, 'run.ml', '-o', 'stored_forest'], cwd=d, env=ENV, capture_output=True, text=True)
    return refused, gave_up, r.returncode, (r.stdout + r.stderr)[-400:]
def ran(*call, env={}): r = subprocess.run([PY, '-I', '-B', *map(str, call)], env=ENV | env, capture_output=True, text=True); return r.returncode, (r.stdout + r.stderr).strip()
def main():
    OUT.mkdir(exist_ok=True); want = set(map(int, sys.argv[3:]))
    for n, kind, name, edits in C:
        if want and n not in want: continue
        t = changed(edits); d = OUT / f'b{n}'; shutil.rmtree(d, ignore_errors=True); subprocess.run(['cp', '-Rc', BASE, d], check=True)
        refused, gave_up, linked, why = build(d, t); log = [f'=== {n} [{kind}] {name}', f'files: {", ".join(t)}', f'refused: {refused[0] if refused else "no"}', f'gave up: {gave_up}', *(['  ' + refused[1][:900]] if refused else []), f'linked: {linked} {why if linked else ""}']
        if not linked and kind != 'second':   # the program is as it was when only the second statement changes
            run = d / 'stored_forest'; tests = dict(examples=(F / 'examples.py', run), **({'examples_new': (F / 'examples_new.py', run)} if (F / 'examples_new.py').exists() else {}), effects=(F / 'effects.py', run), own=(here / 'own.py', run, 7, 6000))
            if kind == 'code alone' or n in (25, 26, 27, 29): tests['runner_test'] = (F / 'runner_test.py', run)
            for k, call in tests.items(): code, said = ran(*call); log.append(f'{k}: {"finds it" if code else "says nothing"}: {said[:700] if code else said[-150:]}')
            for seed in (1, 4): code, said = ran(F / 'against_reference.py', seed, 5000, env={'FOREST': str(run)}); log.append(f'against_reference {seed}: {"finds it" if code else "says nothing"}: {said[-60:]}')
        (OUT / f'{n}.log').write_text('\n'.join(log) + '\n'); print('\n'.join(x[:230] for x in log if not x.startswith('  ')), flush=True); shutil.rmtree(d)
if __name__ == '__main__': main()
