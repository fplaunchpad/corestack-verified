"""changes.py COPY [NUMBER ...]: twelve changes (and one more) to entry 299 at report-chains-v3. For each: which file of laws refuses it, and what the tests say of the
program built with the change. COPY has the tag, built once. Nothing in COPY is changed but the program of build/report_chains, which is put back."""
import pathlib, re, shutil, subprocess, sys, os, signal
signal.alarm(3400)
C = pathlib.Path(sys.argv[1]).resolve(); N = C / 'native'; B = N / 'build/report_chains'; T = pathlib.Path(__file__).resolve().parent / 'tmp'; voxc = N / 'areas/voxc'
AFTER = 'slopes_spec spells_spec fish_spec question_spec index text_spec scan writing program text_laws plain place_laws rows_plain rows_laws grid_plain grid_laws marked_plain marked_laws steps_laws slopes_plain slopes_laws spells_plain spells_laws fish_plain fish_laws rule_plain rule_laws figure_plain figure_laws whole_laws same_laws contract'.split()
ALL = [pathlib.Path(x).name for x in (N / 'report_chains/order.txt').read_text().split()]
S = lambda a, b, n=1: ('slopes_spec', a, b, n); P = lambda a, b, n=1: ('slopes_plain', a, b, n); L = lambda a, b, n=1: ('slopes_laws', a, b, n)
PROD = 'num area * (num plains + num slopes)'; PP = 'number_at l p * (number_at l (p + 2Z) + number_at l (p + 4Z))'; X = '1_000_000Z'
WS = 'if whole = 1Z then area else over (first_missing [ area; plains; slopes ]) (' + PROD + ')'
WP = 'if number_at l 7Z = 1Z then number_at l p else ' + PP
NUM = 'let (number_is @ total) (l : word list) (p : t) : {u : unit | why l p = 0Z || number_at l p = 0Z} = why_def l p; is_mark_def l p; is_number_def l p; number_at_def l p\n'
MARK = '''let (area_mark @ total) (l : word list) (p : t) (n : {n : t | 1Z <= n && shares_right l p n}) : {u : unit | why l p = 0Z || number_at l p = 0Z} =
  let h = 100_000_000_000_000Z in shares_right_def l p n; bad_in_watersheds_def l p 2Z 1Z 34Z n 0Z h; bad_column_def l p 2Z 1Z 0Z h; bad_cell_def l p 0Z h; is_mark_def l p; number_at_def l p
'''
def mode(spec, plain):
    """A weight that is the area where the arguments say so: [spec] in put_slopes, [plain] by places. The reasons stay."""
    return [S(WS, WS.replace('(' + PROD + ')', '(if whole = 2Z then num area else ' + PROD + ')')),
      S('let weights = weights_of whole n l in', f'let weights = weights_of (if whole = 0Z && {spec} then 2Z else whole) n l in'),
      P('let[@def] weight_at', f'let[@def transparent] mode_of (l : word list) : t = if number_at l 7Z = 0Z && {plain} then 2Z else number_at l 7Z\nlet[@def] weight_at'),
      P(WP, 'if number_at l 7Z = 1Z || mode_of l = 2Z then number_at l p else ' + PP),
      L('weight_of (number_at l 7Z)', 'weight_of (mode_of l)'), L('weight_of_def (number_at l 7Z)', 'weight_of_def (mode_of l)'), L('(weights_of (number_at l 7Z) n c)', '(weights_of (mode_of l) n c)'),
      L('let whole = number_at l 7Z in weights_of_def', 'let whole = mode_of l in weights_of_def'), L('let weights = weights_of whole n c in', 'let weights = weights_of (mode_of l) n c in'),
      # over (reason) (value): the value that weight_is names
      L('over_def g (num area * (num plains + num slopes)); missing_def g; known_def (num area * (num plains + num slopes))', 'let v = (if mode_of l = 2Z then num area else ' + PROD + ') in over_def g v; missing_def g; known_def v')]
FARM = [S('let[@def] weight_of (whole : t)', 'let[@def] weight_of (k : t) (whole : t)'), S(WS, WS.replace('(' + PROD + ')', '(if k = 4Z then num area else ' + PROD + ')')),
  S('rec weights_of (whole : t)', 'rec weights_of (k : t) (whole : t)'), S('weight_of whole l :: weights_of whole (n', 'weight_of k whole l :: weights_of k whole (n'),
  S('rec put_means (gaps : t) (weights : cell list)', 'rec put_means (k : t) (areas : cell list) (gaps : t) (weights : cell list)'), S('(beside shares weights))) (put_means gaps weights more rest)', '(beside shares (if k = 4Z then areas else weights)))) (put_means (if k = 4Z then 1Z else k + 1Z) areas gaps weights more rest)'),
  S('let weights = weights_of whole n l in', 'let weights = weights_of 1Z whole n l in let areas = weights_of 4Z whole n l in'), S('  put_means gaps weights shares (put_used', '  put_means 1Z areas gaps weights shares (put_used'),
  P('let[@def] weight_at (l : word list) (p : t)', 'let[@def] weight_at (k : t) (l : word list) (p : t)'), P(WP, 'if number_at l 7Z = 1Z || k = 4Z then number_at l p else ' + PP), P('then weight_at l p', 'then weight_at k l p', 2),
  ('figure_laws', 'weight_at l p', 'weight_at k l p', 0), ('figure_laws', 'weight_at_def l p', 'weight_at_def k l p', 0), ('figure_laws', 'let (weight_fits @ total) (l', 'let (weight_fits @ total) (k : t) (l', 1), ('figure_laws', 'weight_fits l p n', 'weight_fits k l p n', 1),
  L('weight_at l p', 'weight_at k l p', 0), L('weight_at_def l p', 'weight_at_def k l p', 0), L('rec are_weights (l', 'rec are_weights (k : t) (l'), L('are_weights l ', 'are_weights k l ', 0), L('are_weights_def l ', 'are_weights_def k l ', 0),
  L('let (weight_is @ total) (l', 'let (weight_is @ total) (k : t) (l'), L('weight_is l p', 'weight_is k l p'), L('weight_of (number', 'weight_of k (number'), L('weight_of_def (number', 'weight_of_def k (number'),
  L('over_def g (num area * (num plains + num slopes)); missing_def g; known_def (num area * (num plains + num slopes))', 'let v = (if k = 4Z then num area else ' + PROD + ') in over_def g v; missing_def g; known_def v'),
  L('let rec (weights_are @ total) (l', 'let rec (weights_are @ total) (k : t) (l'), L('weights_are l', 'weights_are k l', 0), L('(weights_of (', '(weights_of k ('), L('weights_of whole', 'weights_of k whole', 0), L('weights_of_def whole', 'weights_of_def k whole', 0),
  # the counts use the first weights: whether a watershed is used is the same with both
  L('let[@def] is_use (l', """let rec (same_used @ total) (l : word list) (side : t) (k : t) (p : t) (n : {n : t | 0Z <= n}) (c : {c : cell list | are_uses l side k p n c}) (w : {a : cell list | are_weights 1Z l p n a}) :
    {u : unit | used_pairs (beside c w) = land_used l side k p n} =
  let e = beside c w in beside_def c w; are_uses_def l side k p n c; are_weights_def 1Z l p n w; used_pairs_def e; land_used_def l side k p n;
  match c, w with
  | x :: c, y :: w -> let h = { x; y } in gap_of_def h; let b = weight_gap l p in let q = weight_at 1Z l p in over_def b q; missing_def b; known_def q; use_lack_def l p side k; let g = use_gap l p side k in let v = use_share l p side k in or_else_def g b; over_def g v; missing_def g; known_def v;
    let s = use_lack l p side k in one_if_def (s = 0Z); flag_def (s = 0Z); same_used l side k (p + 34Z) (n - 1Z) c w
  | _ -> ()
[@@decreases n]
let[@def] is_use (l"""), L('is_use_def l side k c; uses_sum l side k 8Z n c weights; use_count_def', 'is_use_def l side k c; same_used l side k 8Z n c weights; use_count_def'),
  ]
def farm_laws(t):
    t = t.replace('(used_pairs (beside c weights)) :: r)', '(used_pairs (beside c weights)) :: r)')
    a = t.index('let (used_put'); b = t.index('(* The eight uses'); t = t[:a] + t[a:b].replace('are_weights k l', 'are_weights 1Z l') + t[b:]
    a = t.index('let rec (means_put'); b = t.index('let rec (counts_put'); m = t[a:b]
    m = m.replace('(weights : {a : cell list | are_weights k l 8Z (number_at l 2Z) a})', '(weights : {a : cell list | are_weights 1Z l 8Z (number_at l 2Z) a}) (areas : {a : cell list | are_weights 4Z l 8Z (number_at l 2Z) a})').replace('(k : t) (c : {c : cell list list', '(k : {k : t | 1Z <= k && k <= 4Z}) (c : {c : cell list list')
    m = m.replace('put_means (number', 'put_means k areas (number').replace('put_means_def (number', 'put_means_def k areas (number').replace("more weights r items; mean_put l side k x weights (put_means k areas", "more weights areas r items; let w = (if k = 4Z then areas else weights) in same_weights l k 8Z (number_at l 2Z) weights; mean_put l side k x w (put_means k' areas")
    same = """let rec (same_weights @ total) (l : word list) (k : t) (p : t) (n : t) (c : {c : cell list | are_weights 1Z l p n c}) : {u : unit | k = 4Z || are_weights k l p n c} =
  are_weights_def 1Z l p n c; are_weights_def k l p n c; weight_at_def 1Z l p; weight_at_def k l p; match c with [] -> () | _ :: more -> same_weights l k (p + 34Z) (n - 1Z) more
"""
    t = t[:a] + same + m + t[b:]; a = t.index('let rec (counts_put'); b = t.index('(* {1 The answer}'); t = t[:a] + t[a:b].replace('are_weights k l', 'are_weights 1Z l') + t[b:]
    t = t.replace('let weights = weights_of k whole n c in weights_are k l 8Z n c;', 'let weights = weights_of 1Z whole n c in let areas = weights_of 4Z whole n c in weights_are 1Z l 8Z n c; weights_are 4Z l 8Z n c;')
    return t.replace('means_put l 0Z 1Z l1 weights', 'means_put l 0Z 1Z l1 weights areas')
CH = {
 # 3 in the definition and the code
 1: ('with parts, a watershed without plains and slopes weighs its area', 'definition', [S('(' + PROD + ')', '(if num plains + num slopes = 0Z then num area else ' + PROD + ')')]),
 2: ('with parts, the weight is rounded to whole units of the area', 'definition', [S('(' + PROD + ')', '(nearest (' + PROD + ') 1_000_000Z)')]),
 3: ('missing slopes are named before missing plains', 'definition', [S('[ area; plains; slopes ]', '[ area; slopes; plains ]')]),
 # 3 in the second statement
 4: ('the reason of the slopes is not looked at when the area is 0', 'second', [P('else or_else (why l p) (or_else (why l (p + 2Z)) (why l (p + 4Z)))', 'else or_else (why l p) (or_else (why l (p + 2Z)) (if why l p = 0Z && number_at l p = 0Z then 0Z else why l (p + 4Z)))')]),
 5: ('plains and slopes above 1,000,000 are read as 1,000,000', 'second', [P(PP, f'number_at l p * (let s = number_at l (p + 2Z) + number_at l (p + 4Z) in if {X} < s then {X} else s)')]),
 6: ('with whole, a watershed without plains and slopes has no weight', 'second', [P('then number_at l p else ' + PP, 'then (if why l (p + 2Z) = 0Z && why l (p + 4Z) = 0Z && number_at l (p + 2Z) + number_at l (p + 4Z) = 0Z then 0Z else number_at l p) else ' + PP)]),
 # 6 everywhere alike, and one more
 7: ('with parts, a watershed without a line for all three weighs 0 and is no gap', 'alike', [S('else over (first_missing', 'else if area.why = 2Z && plains.why = 2Z && slopes.why = 2Z then known 0Z else over (first_missing'),
     P('then why l p else or_else', 'then why l p else if why l p = 2Z && why l (p + 2Z) = 2Z && why l (p + 4Z) = 2Z then 0Z else or_else'), P(WP, 'if number_at l 7Z = 1Z then number_at l p else share_at l p * (number_at l (p + 2Z) + number_at l (p + 4Z))'), L('missing_def g; known_def (num area', 'known_def 0Z; missing_def g; known_def (num area'), L('let (weight_is @ total)', 'let (weight_is @ total)'), L('is_at_def l p area; is_at', 'share_at_def l p; share_at_def l (p + 2Z); share_at_def l (p + 4Z); is_at_def l p area; is_at'),
     ('figure_laws', 'weight_gap_def l p; weight_at_def l p; or_else_def (why l (p', 'weight_gap_def l p; weight_at_def l p; share_at_def l p; or_else_def (why l (p', 1),
     ('figure_laws', 'let rec (parts_are @ total) (l : {l : word list | number_at l 7Z = 0Z}) (side : t) (k : t) (p : t) (n : t)', MARK + 'let rec (parts_are @ total) (l : {l : word list | number_at l 7Z = 0Z}) (side : t) (k : t) (p : t) (n : {n : t | shares_right l p n})', 1),
     ('figure_laws', 'weight_at_def l p; if n <= 0Z then () else parts_are', 'weight_at_def l p; share_at_def l p; if n <= 0Z then () else begin weight_fits l p n; area_mark l p n end; if n <= 0Z then () else parts_are', 1)]),
 8: ('with parts, missing and both, as the rule recommends, the weight is the area', 'alike', mode('absent = 0Z && single = 0Z', 'number_at l 5Z = 0Z && number_at l 6Z = 0Z')),
 9: ('with whole and missing, the weight is that of parts when the two shares are known and not 0', 'alike', [
     S('let weights = weights_of whole n l in', 'let weights = weights_of (if whole = 1Z && absent = 0Z then 3Z else whole) n l in'), S(WS, 'let sum = num plains + num slopes in if whole = 1Z || (whole = 3Z && not (plains.why = 0Z && slopes.why = 0Z && sum <> 0Z)) then area else over (first_missing [ area; plains; slopes ]) (' + PROD + ')'),
     P('let[@def] weight_at', 'let[@def transparent] mode_of (l : word list) : t = if number_at l 7Z = 1Z && number_at l 5Z = 0Z then 3Z else number_at l 7Z\nlet[@def] weight_at'), L('let (weight_is @ total) (l : word list)', 'let (weight_is @ total) (l : {l : word list | number_at l 7Z = 0Z || number_at l 7Z = 1Z})'), L('let rec (weights_are @ total) (l : word list)', 'let rec (weights_are @ total) (l : {l : word list | number_at l 7Z = 0Z || number_at l 7Z = 1Z})'),
     L('let three = [ area; plains; slopes ] in', 'share_at_def l (p + 2Z); share_at_def l (p + 4Z); let three = [ area; plains; slopes ] in'), L('1Z <= n && (number_at l 6Z = 0Z', '1Z <= n && (number_at l 7Z = 0Z || number_at l 7Z = 1Z) && (number_at l 6Z = 0Z'),
     P(WP, 'if number_at l 7Z = 1Z && not (number_at l 5Z = 0Z && why l (p + 2Z) = 0Z && why l (p + 4Z) = 0Z && share_at l (p + 2Z) + share_at l (p + 4Z) <> 0Z) then number_at l p else ' + PP),
     L('weight_of (number_at l 7Z)', 'weight_of (mode_of l)'), L('weight_of_def (number_at l 7Z)', 'weight_of_def (mode_of l)'), L('(weights_of (number_at l 7Z) n c)', '(weights_of (mode_of l) n c)'),
     L('let whole = number_at l 7Z in weights_of_def', 'let whole = mode_of l in weights_of_def'), L('let weights = weights_of whole n c in', 'let weights = weights_of (mode_of l) n c in')]),
 10: ('with whole, a watershed whose plains and slopes are above 1,000,000 weighs 0', 'alike', [S('if whole = 1Z then area', f'if whole = 1Z then (if area.why = 0Z && {X} < num plains + num slopes then known 0Z else area)'),
     P('then number_at l p else ' + PP, f'then (if {X} < share_at l (p + 2Z) + share_at l (p + 4Z) then 0Z else number_at l p) else ' + PP), L('missing_def g; known_def (num area', 'known_def 0Z; missing_def g; known_def (num area'),
     L('let (weight_is @ total)', 'let (weight_is @ total)'), L('is_at_def l p area; is_at', 'share_at_def l p; share_at_def l (p + 2Z); share_at_def l (p + 4Z); is_at_def l p area; is_at'),
     ('figure_laws', 'then no_less (', 'then (if number_at l 7Z = 1Z then () else no_less (', 1), ('figure_laws', '(number_at l (p + 2Z) + number_at l (p + 4Z)) else ()\nlet rec (land_lies', '(number_at l (p + 2Z) + number_at l (p + 4Z))) else ()\nlet rec (land_lies', 1)]),
 11: ('with parts and more than 11 watersheds the weight is the area', 'alike', mode('11Z < n', '11Z < number_at l 2Z')),
 12: ('with parts, the farmland is weighed with the area', 'alike', FARM),
 13: ('with parts and strict the weight is the area', 'alike', mode('gaps = 0Z', 'number_at l 4Z = 0Z')),
 14: ('with whole and more than 11 watersheds, the weight is that of parts when the two shares are known and not 0', 'alike', [
     S('let weights = weights_of whole n l in', 'let weights = weights_of (if whole = 1Z && 11Z < n then 3Z else whole) n l in'), S(WS, 'let sum = num plains + num slopes in if whole = 1Z || (whole = 3Z && not (plains.why = 0Z && slopes.why = 0Z && sum <> 0Z)) then area else over (first_missing [ area; plains; slopes ]) (' + PROD + ')'),
     P('let[@def] weight_at', 'let[@def transparent] mode_of (l : word list) : t = if number_at l 7Z = 1Z && 11Z < number_at l 2Z then 3Z else number_at l 7Z\nlet[@def] weight_at'), L('let (weight_is @ total) (l : word list)', 'let (weight_is @ total) (l : {l : word list | number_at l 7Z = 0Z || number_at l 7Z = 1Z})'), L('let rec (weights_are @ total) (l : word list)', 'let rec (weights_are @ total) (l : {l : word list | number_at l 7Z = 0Z || number_at l 7Z = 1Z})'),
     L('let three = [ area; plains; slopes ] in', 'share_at_def l (p + 2Z); share_at_def l (p + 4Z); let three = [ area; plains; slopes ] in'), L('1Z <= n && (number_at l 6Z = 0Z', '1Z <= n && (number_at l 7Z = 0Z || number_at l 7Z = 1Z) && (number_at l 6Z = 0Z'),
     P(WP, 'if number_at l 7Z = 1Z && not (11Z < number_at l 2Z && why l (p + 2Z) = 0Z && why l (p + 4Z) = 0Z && share_at l (p + 2Z) + share_at l (p + 4Z) <> 0Z) then number_at l p else ' + PP),
     L('weight_of (number_at l 7Z)', 'weight_of (mode_of l)'), L('weight_of_def (number_at l 7Z)', 'weight_of_def (mode_of l)'), L('(weights_of (number_at l 7Z) n c)', '(weights_of (mode_of l) n c)'),
     L('let whole = number_at l 7Z in weights_of_def', 'let whole = mode_of l in weights_of_def'), L('let weights = weights_of whole n c in', 'let weights = weights_of (mode_of l) n c in')]),
 15: ('with whole and more than 60 watersheds, the weight is that of parts when the two shares are known and not 0', 'alike', [
     S('let weights = weights_of whole n l in', 'let weights = weights_of (if whole = 1Z && 60Z < n then 3Z else whole) n l in'), S(WS, 'let sum = num plains + num slopes in if whole = 1Z || (whole = 3Z && not (plains.why = 0Z && slopes.why = 0Z && sum <> 0Z)) then area else over (first_missing [ area; plains; slopes ]) (' + PROD + ')'),
     P('let[@def] weight_at', 'let[@def transparent] mode_of (l : word list) : t = if number_at l 7Z = 1Z && 60Z < number_at l 2Z then 3Z else number_at l 7Z\nlet[@def] weight_at'), L('let (weight_is @ total) (l : word list)', 'let (weight_is @ total) (l : {l : word list | number_at l 7Z = 0Z || number_at l 7Z = 1Z})'), L('let rec (weights_are @ total) (l : word list)', 'let rec (weights_are @ total) (l : {l : word list | number_at l 7Z = 0Z || number_at l 7Z = 1Z})'),
     L('let three = [ area; plains; slopes ] in', 'share_at_def l (p + 2Z); share_at_def l (p + 4Z); let three = [ area; plains; slopes ] in'), L('1Z <= n && (number_at l 6Z = 0Z', '1Z <= n && (number_at l 7Z = 0Z || number_at l 7Z = 1Z) && (number_at l 6Z = 0Z'),
     P(WP, 'if number_at l 7Z = 1Z && not (60Z < number_at l 2Z && why l (p + 2Z) = 0Z && why l (p + 4Z) = 0Z && share_at l (p + 2Z) + share_at l (p + 4Z) <> 0Z) then number_at l p else ' + PP),
     L('weight_of (number_at l 7Z)', 'weight_of (mode_of l)'), L('weight_of_def (number_at l 7Z)', 'weight_of_def (mode_of l)'), L('(weights_of (number_at l 7Z) n c)', '(weights_of (mode_of l) n c)'),
     L('let whole = number_at l 7Z in weights_of_def', 'let whole = mode_of l in weights_of_def'), L('let weights = weights_of whole n c in', 'let weights = weights_of (mode_of l) n c in')]),
}
def patched(ch):
    t = {}
    for f, a, b, n in ch[2]:
        x = t.get(f) or (N / f'report_chains/{f}.ml').read_text(); c = x.count(a)
        assert c == n or (n == 0 and c), (f, a, c); t[f] = x.replace(a, b)
    if ch[2] is FARM: t['slopes_laws'] = farm_laws(t['slopes_laws'])
    return t
def compile(d, m, strict=True):
    r = subprocess.run([voxc, '-O3', '-w', '+228-222' if strict else '-222-228', *([] if strict else ['-smt-assume-verified']), '-c', m + '.ml'], cwd=d, capture_output=True, text=True, timeout=900); return r.returncode, r.stdout + r.stderr
def short(e): 
    m = re.search(r'line (\d+)', e); k = 'GAVE UP' if re.search('unknown|canceled|resource limit|timed out', e) else 'counterexample' if re.search('counterexample|counter-example|could not be proved', e, re.I) else 'error'
    return f'line {m and m[1]}: {k}'
def main(n):
    ch = CH[n]; t = patched(ch); d = T / f'c{n}'; shutil.rmtree(d, ignore_errors=True); shutil.copytree(B, d); print(f'== {n} [{ch[1]}] {ch[0]}', flush=True); (d / 'report_chains').unlink()
    for f, x in t.items(): (d / f'{f}.ml').write_text(x)
    first = min(AFTER.index(f) for f in t); refused = []
    for m in AFTER[first:]:
        c, e = compile(d, m)
        if c: refused.append(m); (d / f'{m}.err').write_text(e); print('  refused:', m, short(e), flush=True); c, e = compile(d, m, False); assert not c, e[:1500]
    if ch[1] == 'second': print('  the program is the same'); return
    r = subprocess.run([voxc, '-O3', '-w', '-222-228', *[m + '.cmx' for m in ALL], 'run.ml', '-o', 'report_chains'], cwd=d, capture_output=True, text=True); assert not r.returncode, r.stderr[:800]
    env = os.environ | {'TMPDIR': str(T)}
    r = subprocess.run(['/opt/homebrew/bin/python3', '-I', '-B', '-c', """
import sys; sys.path.insert(0, sys.argv[1]); import examples as e
e.every(20000, 1); got = e.run(sys.argv[2], [l for _, _, l, _ in e.asked]); g = {}
for (k, name, l, w), v in zip(e.asked, got, strict=True):
    if v != w: g.setdefault(k, []).append(name)
print('  examples:', {k: (len(v), v[0]) for k, v in g.items()} or 'none')""", N / 'report_chains', d / 'report_chains'], capture_output=True, text=True, env=env); print(r.stdout.rstrip(), r.stderr[-300:])
    keep = B / 'report_chains'; shutil.copy(keep, T / 'kept'); shutil.copy(d / 'report_chains', keep)
    try:
        for a in ((4, 200), (1, 2000)):
            r = subprocess.run(['/opt/homebrew/bin/python3', '-I', '-B', N / 'report_chains/against_reference.py', *map(str, a)], capture_output=True, text=True, env=env); print(f'  second program, seed {a[0]}, {a[1]} each:', (r.stdout.strip().splitlines() or [r.stderr[-200:]])[-1])
    finally: shutil.copy(T / 'kept', keep)
if __name__ == '__main__':
    for n in map(int, sys.argv[2:] or CH): main(n)
