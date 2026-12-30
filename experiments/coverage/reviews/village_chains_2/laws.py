#!/usr/bin/env python3
"""laws.py COPY [NAME...]: L: does a law for a reader (figure_laws.ml) refuse the change of the second statement alone?  D: 8 changes in the definition or the
code. S: 8 in the second statement. D and S run the chain of proofs as breaks.py does."""
import sys, pathlib, shutil
C = pathlib.Path(sys.argv[1]).resolve(); W = C.parent / 'mut2'; W.mkdir(exist_ok=True); sys.path[:0] = [str(C / 'native/village_chains'), str(C.parent)]; names = sys.argv[2:]
sys.argv = ['x', str(C)]; import mutate as u; b = u.b
def only(k): return next(v[0] for n, v in u.A.items() if n.split()[0] == k)
MIN = '(let e = behind_bag l q in if q + 101Z < e then q + 101Z else e)'
L = {
 'A7': [('homes_plain', 'why_gaps (number_at l 2Z)', 'why_gaps (if 50Z < all 1Z then 1Z else number_at l 2Z)')],
 'A9': [('marked_plain', 'some_passes l (q + 1Z) (behind_bag l q)', f'some_passes l (q + 1Z) {MIN}'), ('marked_plain', 'first_silent l (q + 1Z) (behind_bag l q))', f'first_silent l (q + 1Z) {MIN})')],
 'A12': [('marked_plain', 'else passes l (works_of l w 0Z (number_at l 9Z))', 'else let n = number_at l 9Z in passes l (if 24Z <= n && 0Z < works_there l w 0Z n then works_of l w 0Z n * n / works_there l w 0Z n else works_of l w 0Z n)')],
 'A14': [('works_plain', 'why_gaps (number_at l 2Z)', 'why_gaps (if 100Z < number_at l 10Z && number_at l 10Z - works_known l p = 1Z then 1Z else number_at l 2Z)')],
 'A15': [('marked_plain', 'outside 1Z (number_at l 8Z) 100_000Z', 'outside 1Z (number_at l 8Z) 50_000Z')],
 'A17': [('marked_plain', 'outside 1Z (number_at l 8Z) 100_000Z', 'outside 1Z (number_at l 8Z) 100_000Z || (number_at l 2Z = 1Z && 1_000_000Z * number_at l 9Z < number_at l 4Z)')],
 'none': [],

 'A2': [('works_plain', 'let[@def] why_works', 'let[@def] rec last_lack (l : t option list) (i : t) (stop : t) (z : t) : t = if stop <= i then 0Z else let r = last_lack l (i + 2Z) stop z in if r <> 0Z then r else if number_at l (i + 1Z) = 2Z && z = 1Z then 0Z else number_at l (i + 1Z)\n[@@decreases if i < stop then stop - i else 0Z]\nlet[@def] why_works'),
   ('works_plain', '(first_lack l (p + 4Z)', '((if 12Z < number_at l 10Z then last_lack else first_lack) l (p + 4Z)')],
 'A3': [('reach_plain', 'class_says (or_else (why_group l p 1Z) (why_group l p 2Z)) (near_or_far (out a o - number_at l 4Z) (out a (o + 2Z) - number_at l 5Z))', 'class_says (or_else (why_group l p 1Z) (why_group l p 2Z)) (if 999_000_000Z < out a o && number_at l 4Z < out a o then 3Z else near_or_far (out a o - number_at l 4Z) (out a (o + 2Z) - number_at l 5Z))')],
 'A4': [('reach_plain', 'class_says (or_else (why_group l p 1Z) (why_group l p 2Z)) (near_or_far (out a o - number_at l 4Z) (out a (o + 2Z) - number_at l 5Z))', 'class_says (or_else (why_group l p 1Z) (why_group l p 2Z)) (if known_of l p 1Z < 2Z && out a o < number_at l 4Z && out a (o + 2Z) < number_at l 5Z then 2Z else near_or_far (out a o - number_at l 4Z) (out a (o + 2Z) - number_at l 5Z))')],
 'A6': [('homes_plain', '(all 3Z) && out', '(if 100_000_000Z < all 3Z then 100_000_000Z else all 3Z) && out')],
 'A8': [('marked_plain', 'let[@def] speaks', 'let[@def] rec before (l : t option list) (x : t) (w : t) : t = if w <= 1Z then 0Z else before l x (w - 1Z) + yes (lists (lists_of l (w - 1Z)) x)\n[@@decreases if w <= 1Z then 0Z else w]\nlet[@def] speaks'), ('marked_plain', 'yes (lists (lists_of l w) x && (what', 'yes (lists (lists_of l w) x && before l x w < 50Z && (what'), ('marked_plain', 'else if lists (lists_of l w) x && why_marked', 'else if lists (lists_of l w) x && before l x w < 50Z && why_marked')],
 'A19': [('reach_plain', 'let[@def] group_says', 'let[@def] rec some_upto (l : t option list) (i : t) (stop : t) (d : t) : bool = i < stop && ((number_at l (i + 1Z) = 0Z && d < number_at l i && number_at l i <= 100_000_000Z) || some_upto l (i + 2Z) stop d)\n[@@decreases if i < stop then stop - i else 0Z]\nlet[@def] group_says'),
   ('reach_plain', 'not (some_past (is_far n) l (from_class p n) (to_class p n) (out a o))', '(if is_far n && some_upto l (from_class p n) (to_class p n) (-1Z) then out a o <= 100_000_000Z && not (some_upto l (from_class p n) (to_class p n) (out a o)) else not (some_past (is_far n) l (from_class p n) (to_class p n) (out a o)))')],
 'A20': [('homes_plain', 'homes_say l 1Z (all_groups l 8Z (number_at l 7Z)) a 1Z', 'homes_say l 1Z (let n = all_groups l 8Z (number_at l 7Z) in if 50Z < n then 50Z else n) a 1Z')],
 'A5': [('reach_plain', 'if far then d < number_at l i else number_at l i < d', 'if far then d < number_at l i else 0Z < number_at l i && (number_at l i < d || d = 0Z)')],
 'A10': [('marked_plain', 'number_at l 6Z = 1Z || list_passes l w', 'number_at l 6Z = 1Z || (20Z < number_at l q && home v = 7Z) || list_passes l w')],
 'A11': [('marked_plain', 'number_at l 6Z = 1Z || list_passes', '1_000Z < number_at l 8Z || number_at l 6Z = 1Z || list_passes')],
 'A13': [('marked_plain', '&& passes l (seen v 1Z)', '&& passes l (seen v 1Z) && not (number_at l 3Z = 4Z && 0Z < number_at l 4Z && seen v 1Z = 0Z)')],
 'A13 inside passes': [('marked_plain', 'bool = is_so (number_at l 3Z) (v - number_at l 4Z)', 'bool = is_so (number_at l 3Z) (v - number_at l 4Z) && not (number_at l 2Z = 0Z && number_at l 3Z = 4Z && 0Z < number_at l 4Z && v = 0Z)')],
 'A16': [('marked_plain', 'number_at v.l (home v + v.g) = gone ()', 'number_at v.l (home v + v.g) = gone () || 500Z < number_at v.l (home v + v.g)')],
 'A18': [('works_plain', 'let[@def] level_of_works (l : t option list) (p : t) : t = level', 'let[@def] level_of_works (l : t option list) (p : t) : t = if 40Z <= number_at l 10Z && works_sum l p < number_at l 10Z then 3Z else level')]}
D = {k: only(k) for k in ('A1', 'A3', 'A5', 'A6', 'A10', 'A13', 'A16')} | {'A11 in the quick code alone': [('quick_marked', 'any_of q.unknown (tests_quick', 'any_of (if 1_000Z < q.last then 1Z else q.unknown) (tests_quick')]}
S = {
 'nothing is said of a village of more than 500 numbers': b.wop('else village_says l p a o &&', 'else (500Z < number_at l 10Z || village_says l p a o) &&'),
 'the nearest is not said for groups of four': b.rep('not (some_past (is_far n)', '(classes n = 4Z || not (some_past (is_far n)') + b.rep('(to_class p n) (out a o)))\n', '(to_class p n) (out a o))))\n'),
 'more groups may follow': b.hop('if last < n then size a = o', 'if last < n then o <= size a'),
 'k of a village is at most n': b.map_('out a (o + 2Z) = spoken l x 2Z 1Z', 'out a (o + 2Z) <= spoken l x 1Z 1Z'),
 'the last cell has no range': b.asp('i < stop && (is_wrong_cell l i low high ||', 'i + 2Z < stop && (is_wrong_cell l i low high ||'),
 'numbers behind a refusal': b.asp('size a = 1Z && out a 0Z = why', 'out a 0Z = why'),
 'the reason of works is that of the last': b.map_('if lacks l w j <> 0Z then lacks l w j else first_lacking l w (j + 1Z) n', 'let r = first_lacking l w (j + 1Z) n in if r <> 0Z then r else lacks l w j'),
 'the lists may have a key 0': b.map_('some_low_key l (e + 2Z) 1Z 1Z n || ', '')}
def laws(k, ch):
    d = W / k; shutil.rmtree(d, ignore_errors=True); d.mkdir(); b.copied(d, b.altered(k, ch)); r = b.compiled(d, [x for x in b.ALL[b.ALL.index('ask_plain'):] if x.endswith('_plain')] + ['figure_laws']); shutil.rmtree(d); return r
b.built = C / 'native/build/village_chains'
for kind, table in (('L', L), ('D', D), ('S', S)):
    for k, ch in table.items():
        if 'ONLY' in __import__('os').environ and __import__('os').environ['ONLY'].split(',').count(k) == 0: continue
        if names and kind not in names: continue
        if kind == 'L': r = laws(k, ch); print('L', k, 'laws hold' if r is None else r, flush=True)
        else: print(kind, k, b.proof('BOTH' if kind == 'D' else 'LOOSE', k, ch), flush=True)
