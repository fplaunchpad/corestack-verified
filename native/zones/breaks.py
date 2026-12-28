"""Deliberate mistakes, each of which has to be rejected: python3 -I breaks.py [NAME-PART] [lean].

BOTH: the same mistake in the definition and in the code, so that they agree. Here the definition is run or is followed by the
proofs, and it has to be a law (one of LAWS) that fails. CODE: in the code alone. LEAN: in real_spec.ml, which is definition and
code in one, and lean/Results.lean has to fail; these need `lean`, and the unpacked Mathlib of "lean/check.py keep"."""
import os, pathlib, re, shutil, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
here = pathlib.Path(__file__).resolve().parent; built = here.parent/'build/zones_proof'
LAWS = 'body_laws map_laws figure_laws zone_laws algebra outline_laws refusal_laws window_laws decimal_laws laws'.split()
corner = '(match j with Corner -> true | Side -> false)'
BOTH = {
 'code 4 is no water': [('maps_spec', 'c = 2 || c = 3 || c = 4', 'c = 2 || c = 3'), ('bodies', '(2 <= c && c <= 4)', '(2 <= c && c <= 3)')],
 'code 13 is missing': [('maps_spec', '1 <= c && c <= 13', '1 <= c && c <= 12'), ('bodies', '(1 <= c && c <= 13)', '(1 <= c && c <= 12)')],
 'pixels outside count': [('maps_spec', 'byte g.inside i <> 0 && ', ''), ('bodies', '  get g.inside i <> 0 && ', '  ')],
 'but_last drops the only map': [('maps_spec', 'But_last, _ :: _ :: _ ->', 'But_last, _ :: _ ->')],
 'strict is ignore': [('maps_spec', 'Strict -> known_always (used g) i', 'Strict -> true'), ('bodies', 'Strict -> always codes i', 'Strict -> true')],
 '4 neighbours are 8': [('walk_spec', '(down = 0 && right <> 0) || (down <> 0 && right = 0)', 'down <> 0 || right <> 0'), ('forest', corner, 'true'), ('trees', corner, 'true')],
 'a body needs more than least': [('maps_spec', 'Bigint.( <= ) g.least (total', 'Bigint.( < ) g.least (total'), ('bodies', 'Bigint.( <= ) g.least (Bigint.of_int', 'Bigint.( < ) g.least (Bigint.of_int')],
 'the corner of a pixel is its centre': [('maps_spec', '(Bigint.( + ) (Bigint.( * ) 2Z c) 1Z)', '(Bigint.( + ) (Bigint.( * ) 2Z c) 0Z)'), ('bodies', '(2Z * g.x0 + g.dx)', '(2Z * g.x0)')],
 'rows go north': [('maps_spec', '| North -> Bigint.( - )', '| North -> Bigint.( + )'), ('bodies', '(2Z * g.y0 - g.dy)', '(2Z * g.y0 + g.dy)'),
                   ('bodies', '- 2Z * g.dy * ', '+ 2Z * g.dy * ')],
 'the width leaves out a pixel': [('maps_spec', '(of_int high - of_int low + 1Z)', '(of_int high - of_int low)')],
 'a body up to 10^16': [('maps_spec', '= 1_000_000_000_000_000Z', '= 10_000_000_000_000_000Z')],
 'a grid up to 90 degrees': [('maps_spec', 'g.y0 <= 60Z', 'g.y0 <= 90Z')],
 'a pixel without area': [('maps_spec', '1 <= at a (n - 1)', '0 <= at a (n - 1)'), ('bodies', 'if 1 <= v &&', 'if 0 <= v &&'), ('bodies', '1 <= at a r', '0 <= at a r')],
 'half of the centre is lost': [('outline_spec', '(3Z * s.a * u)', '(6Z * s.a * u)')],
 'one corner twice in a side': [('outline_spec', 'mx = (p.x + q.x) * t', 'mx = (p.x + p.x) * t')],
 'a ring the other way round': [('outline_spec', 'my = ~-(s.my)', 'my = s.my')],
 'a ring without area counts': [('outline_spec', 'else if s.a = 0Z then none () else s', 'else s')],
 'holes are added': [('outline_spec', 'plus (negated (of_ring r)) (holes rest)', 'plus (of_ring r) (holes rest)')],
 'two corners are enough': [('outline_spec', '3Z <= corners r', '2Z <= corners r')],
 'a repeated corner counts': [('outline_spec', 'if same q first then 0Z else 1Z', '1Z')],
 'a corner up to 90 degrees': [('outline_spec', 'p.y <= 60Z * u', 'p.y <= 90Z * u')],
 'three degrees across': [('outline_spec', 'h.y - l.y <= 2Z * u', 'h.y - l.y <= 3Z * u')],
 'twice the area': [('outline_spec', '(200Z * u * u)', '(100Z * u * u)')],
 'an outline of no area': [('outline_spec', 'if s.a <= 0Z then', 'if s.a < 0Z then')],
 'a stored area of 0': [('outline_spec', 'when 0Z < v', 'when 0Z <= v')],
 'shape takes the stored area': [('outline_spec', 'with Stored, Area v when', 'with _, Area v when')],
 'an area up to 10^16': [('outline_spec', 'a <= 1_000_000_000_000_000Z', 'a <= 10_000_000_000_000_000Z')],
 'a year from June': [('window_spec', 'if 7Z <= d.month', 'if 6Z <= d.month')],
 '1900 is a leap year': [('window_spec', '(not (modulo y 100Z = 0Z) || modulo y 400Z = 0Z)', 'true')],
 'whole keeps the last year': [('window_spec', 'else year_of b - 1Z', 'else year_of b')],
 'a day after itself': [('window_spec', 'a.day < b.day', 'a.day <= b.day')],
 'June has 31 days': [('window_spec', 'm = 4Z || m = 6Z', 'm = 4Z')],
 'the circle is not in the zone': [('zone_spec', 'right * right + up * up <= far * far', 'right * right + up * up < far * far')],
 'the scales change places': [('zone_spec', '* s.east in', '* s.north in'), ('zone_spec', '(1_000_000_000Z * py - y * u) * s.north', '(1_000_000_000Z * py - y * u) * s.east')],
 'the digits after the point': [('decimal', 'power = e - all.count', 'power = e + all.count')],
 'ten times the stored area': [('decimal', '(d.power + 8Z)', '(d.power + 9Z)')],
 '41 characters': [('decimal', 'if 40Z < letters l', 'if 41Z < letters l')],
}
CODE = {
 'the later root is kept': [('trees', '{ trees = Owned_array.set_int b s r; r }', '{ trees = Owned_array.set_int b r s; r = s }')],
 'the pixel in the north-west is not looked at': [('trees', 'let w2 = corner && 0 < c', 'let w2 = false && 0 < c')],
 'a walk around the edge of the map': [('trees', 'let w1 = 0 < x && (0 < c ||', 'let w1 = 0 < x && (true ||')],
 'a pixel is led to its parent': [('trees', 'let r = read (borrow_ a) v in flatten', 'let r = v in flatten')],
 'the bodies are numbered from 1': [('bodies', 'give g (ghost_ map) (ghost_ found.steps) first n counts 0 0', 'give g (ghost_ map) (ghost_ found.steps) first n counts 0 1')],
 'a body that is left out takes a number': [('bodies', '(if stay then next + 1 else next)', '(next + 1)')],
 'the area of the column': [('bodies', 'at g.areas (row_at g.cols i)', 'at g.areas (col_at g.cols i)')],
 'the last pixel is not counted': [('bodies', 'if i = n then t', 'if i >= n - 1 then t')],
 'a sum that stops too soon': [('bodies', 'if 4_000_000_000_000_000_000 < s then 4_000_000_000_000_000_000', 'if 4_000_000_000 < s then 4_000_000_000')],
 'width and height change places': [('bodies', 'Figure.wider g g.dx (item t.left_ b)', 'Figure.wider g g.dy (item t.left_ b)')],
 'the step is not looked at': [('bodies', 'else if not (Reach.steps_right g) then Some Bad_step ', '')],
 'every run is refused': [('bodies', '  match refusal g with\n', '  match Some Bad_step with\n')],
 'a root that is one too small': [('zone', 'if high = low + 1Z then low', 'if high = low + 1Z then low - 1Z')],
 'always sure': [('zone', '(Real_spec.clear (first + second) u slack)', 'true')],
 'second rounds as none': [('zone', '(Real_spec.nearest sum u)', '(Real_spec.nearest (first + second) u)')],
 'the zone at the longitude': [('program', 'Zone.scales f.y', 'Zone.scales f.x')],
 'the scales of an outline that is not rounded': [('outline', 'Zone.scales centre.cy', 'Zone.scales (centre.cy + 1Z)')],
 'an outline is lost': [('program', 'let later = outlines rest in ghost_ (all_answered_def l (a :: later)); a :: later', 'let later = outlines rest in ghost_ (all_answered_def l (a :: later)); later')],
 'a file without its last character': [('program', 'characters file n []', 'characters file (n - 1) []')],
}
LEAN = {
 'pi': ('979_323_846Z', '979_323_845Z'), 'ln 2': ('121_458_176_568Z', '121_458_177_568Z'), '38357': ('38_357Z', '38_375Z'), '12684': ('12_684Z * log', '12_648Z * log'),
 '500 m': ('50_000Z * one', '50_001Z * one'), '0.05 ha': ('a + 5_000_000Z', 'a + 500_000Z'), 'the weight turns at 0.02 ha': ('(20_000_000Z - a)', '(2_000_000Z - a)'),
 'one term of the logarithm': ('let y33 = odd 33Z x 0Z in\n  let y31 = odd 31Z x y33 in\n  let y29 = odd 29Z x y31 in', 'let y29 = odd 29Z x 0Z in'),
 'too close bounds': ('= 1_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000Z', '= 1_000Z'), 'sure with one bound': ('&& (2Z * n + 2Z * s + d)', '|| (2Z * n + 2Z * s + d)'),
 'halves go down': ('= (2Z * n + d) / (2Z * d)\n', '= (2Z * n + d - 1Z) / (2Z * d)\n'), 'whole metres of one term': ('1000Z * nearest (first a + second a)', '1000Z * nearest (first a)'),
 'the radius of the earth': ('6_378_137_000Z', '6_378_136_000Z'), 'the flattening': ('298_257_223_563Z', '298_257_222_101Z'), 'a term of the cosine': ('bracket 12Z x y3', 'bracket 20Z x y3'),
 'hundredths of a hectare': ('(100_000_000Z * ten20 ())', '(1_000_000_000Z * ten20 ())'), 'beyond with pi / 10': ('<= 100Z * ten20 () * a\n', '<= 1000Z * ten20 () * a\n'),
}

def changed(name, changes):
    folder = built/'breaks'/re.sub(r'\W', '_', name); shutil.rmtree(folder, ignore_errors=True); (folder/'source').mkdir(parents=True)
    for f in here.glob('*.ml'): shutil.copy(f, folder/'source')
    for file, old, new in changes:
        p = folder/'source'/f'{file}.ml'; s = p.read_text()
        if old not in s: raise SystemExit(f'{name}: {file}.ml has no "{old}"')
        p.write_text(s.replace(old, new))
    return folder

def vox(kind, name, changes):
    folder = changed(name, changes)
    r = subprocess.run([here/'build.sh'], env=os.environ | {'SOURCE': str(folder/'source'), 'OUT': str(folder/'out'), 'ONLY': 'proof'}, capture_output=True, text=True)
    last = r.stdout.split()[-1] if r.stdout.split() else '?'
    refused = r.returncode != 0 and ('Refinement' in r.stderr or 'refinement' in r.stderr)
    good = refused and (kind == 'CODE' or last in LAWS)
    where = re.search(r'File "(\S+)", lines? (\d+)', r.stderr)
    shutil.rmtree(folder)
    return good, f'{kind:5}{name}: ' + ('NOT REJECTED' if r.returncode == 0 else ('' if good else 'NOT AS IT SHOULD: ') + (f'{where[1]} line {where[2]}' if where else r.stderr[:300]))

def lean(name, old, new):
    folder = changed(name, [('real_spec', old, new)])
    r = subprocess.run([sys.executable, '-I', here/'lean/check.py', 'keep', f'real_spec.ml={folder}/source/real_spec.ml', f'out={folder}/lean'], capture_output=True, text=True)
    good = r.returncode != 0 and 'not translated' not in r.stdout and 'error' in r.stdout
    where = re.search(r'(\w+\.lean):(\d+)', r.stdout); shutil.rmtree(folder)
    return good, f'LEAN {name}: ' + (f'{where[1]} line {where[2]}' if good and where else r.stdout[:300])

if __name__ == '__main__':
    part = next((a for a in sys.argv[1:] if a != 'lean'), '')
    work = [(vox, 'BOTH', n, c) for n, c in BOTH.items()] + [(vox, 'CODE', n, c) for n, c in CODE.items()]
    if 'lean' in sys.argv: work = [(lean, n, a, b) for n, (a, b) in LEAN.items()]
    work = [w for w in work if any(part in x for x in w[1:3])]
    with ThreadPoolExecutor(3) as pool:
        done = []
        for good, line in pool.map(lambda w: w[0](*w[1:]), work): done.append((good, line)); print(line, flush=True)
    wrong = sum(not good for good, _ in done); print(f'{len(done)} mistakes, {len(done) - wrong} rejected as they should be'); sys.exit(wrong > 0)
