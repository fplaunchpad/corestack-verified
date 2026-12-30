#!/usr/bin/env python3
"""mutate.py COPY [NAME...]: the 20 changes that are made everywhere alike, as a program. For each the definition is changed in the .ml text and the program is
linked without the laws (as breaks.py does), the same change is made in model.py, and then: examples.py whole, with the changed model; and against_reference.py, as
build.sh calls it (4 50) and for more seeds."""
import sys, pathlib, shutil, subprocess, re, os
C = pathlib.Path(sys.argv[1]).resolve(); H = C / 'native/village_chains'; B = C / 'native/build/village_chains'; W = C.parent / 'mut'; W.mkdir(exist_ok=True)
sys.path.insert(0, str(H)); sys.argv = [sys.argv[0]] + sys.argv[2:]
import breaks as b
S = 'let numbers = all_filled (arg l 3Z) numbers in let works = total (arg l 2Z) numbers in'
A = {
# 324
'A1 a score needs one in twenty of the works known': ([('works_spec', 'put (village_score organic c)', 'put (village_score organic (if c.why = 0Z && 20Z * knowns numbers < count numbers then missing 4Z else c))')],
   [('mean = NO(organic[1] or d[1])', 'thin = 20 * sum(not w for _, w in numbers) < len(numbers); d0, d = d, NO(4) if thin and not d[1] else d; mean = NO(organic[1] or d[1])'), ('return flat(mean, scored(c), scored(d)', 'return flat(mean, scored(c), scored(d0)')]),
'A2 strict, more than 12 numbers: the last missing gives the reason': ([('works_spec', S, 'let numbers = all_filled (arg l 3Z) numbers in let works = total (arg l 2Z) numbers in let works = if arg l 2Z = 0Z && works.why <> 0Z && 12Z < count numbers then missing (last_why numbers) else works in'),
    ('works_spec', 'let[@def] village (l', 'let[@def] rec last_why (l : figure list) : t = match l with [] -> 0Z | c :: r -> let x = last_why r in if x <> 0Z then x else c.why\nlet[@def] village (l')],
   [('works = total(numbers, gaps)', 'works = total(numbers, gaps); works = NO([w for _, w in numbers if w][-1]) if works[1] and not gaps and len(numbers) > 12 else works')]),
'A14 strict, more than 100 numbers: one missing is let pass': ([('works_spec', S, 'let numbers = all_filled (arg l 3Z) numbers in let works = total (if 100Z < count numbers && count numbers - knowns numbers = 1Z then 1Z else arg l 2Z) numbers in')],
   [('works = total(numbers, gaps)', 'works = total(numbers, gaps or (len(numbers) > 100 and sum(w > 0 for _, w in numbers) == 1))')]),
'A18 fewer works than numbers, from 40 numbers on: class 3': ([('works_spec', '(arg l 9Z) works in', '(arg l 9Z) works in let c = if c.why = 0Z && 40Z <= count numbers && works.v < count numbers then known 3Z else c in')],
   [('(level(works[0], *limits), 0)', '(3 if len(numbers) >= 40 and works[0] < len(numbers) else level(works[0], *limits), 0)')]),
# 322
'A3 a school beyond 999 km and the limit: class 3': ([('reach_spec', '(schools (arg l 4Z) (arg l 5Z) far near cells)', '(let s = schools (arg l 4Z) (arg l 5Z) far near cells in if s.why = 0Z && 999_000_000Z < (distance far near cells { far = true; classes = [ 1Z; 2Z; 3Z ] }).v && arg l 4Z < (distance far near cells { far = true; classes = [ 1Z; 2Z; 3Z ] }).v then known 3Z else s)')],
   [('(3 if e[0] > le and h[0] > lh', '(3 if e[0] > le and (h[0] > lh or e[0] > 999_000_000)')]),
'A4 class 1 needs two known schools': ([('reach_spec', '(schools (arg l 4Z) (arg l 5Z) far near cells)', '(let s = schools (arg l 4Z) (arg l 5Z) far near cells in if s.why = 0Z && s.v = 1Z && knowns (chosen cells [ 1Z; 2Z; 3Z ]) < 2Z then known 2Z else s)')],
   [('else 1 if e[0] < le and h[0] < lh', 'else 1 if e[0] < le and h[0] < lh and ks[0] > 1')]),
'A5 a nearest distance of 0 gives way to another one': ([('reach_spec', 'if c.why <> 0Z || (r <> m () && r < c.v) then r', 'if c.why <> 0Z || (r <> m () && r < c.v && r <> 0Z) || (c.v = 0Z && r <> m ()) then r')],
   [('((max if i in FAR else min)(known), 0)', '(max(known) if i in FAR else min([v for v in known if v] or known), 0)')]),
'A19 a farthest distance above 100 km gives way to one below': ([('reach_spec', 'if g.far then Rule_spec.largest l else', 'if g.far then (if smallest l <= 100_000_000Z then Rule_spec.largest (near_ones l) else Rule_spec.largest l) else'),
    ('reach_spec', 'let[@def] distance (far', 'let[@def] rec near_ones (l : figure list) : figure list = match l with [] -> [] | c :: r -> if c.why = 0Z && 100_000_000Z < c.v then near_ones r else c :: near_ones r\nlet[@def] distance (far')],
   [('((max if i in FAR else min)(known), 0)', '(max([v for v in known if v <= 10 ** 8] or known) if i in FAR else min(known), 0)')]),
# 326
'A6 the households of a group end at 100,000,000': ([('homes_spec', 'put (total gaps l)', 'put (let c = total gaps l in if c.why = 0Z && 100_000_000Z < c.v then known 100_000_000Z else c)')],
   [('*total([c for _, c in l], gaps)', '*(lambda c: (c[0] and min(c[0], 10 ** 8), c[1]))(total([c for _, c in l], gaps))')]),
'A7 strict, more than 50 records of a group: as skip': ([('homes_spec', 'put (total gaps l)', 'put (total (if 50Z < count l then 1Z else gaps) l)')], [('*total([c for _, c in l], gaps)', '*total([c for _, c in l], gaps or len(l) > 50)')]),
'A20 at most 50 groups are given': ([('homes_spec', 'all_answers gaps keys cells (Rule_spec.sorted keys)', 'all_answers gaps keys cells (first_ones 50Z (Rule_spec.sorted keys))'),
    ('homes_spec', 'let[@def] settlements_of', 'let[@def] rec first_ones (n : t) (l : t list list) : t list list = match l with [] -> [] | g :: r -> if n <= 0Z then [] else g :: first_ones (n - 1Z) r\nlet[@def] settlements_of')], [('sorted(groups.items())))', 'sorted(groups.items())[:50]))')]),
# 319
'A8 only the first 50 watersheds of a village count': ([('marked_spec', 'Rule_spec.mark gaps (marks_on lists l 1Z v)', 'Rule_spec.mark gaps (first_ones 50Z (marks_on lists l 1Z v))'),
    ('marked_spec', 'let[@def] rec village_marks', 'let[@def] rec first_ones (n : t) (l : figure list) : figure list = match l with [] -> [] | c :: r -> if n <= 0Z then [] else c :: first_ones (n - 1Z) r\nlet[@def] rec village_marks')], [('for w in at.get(x, [])]', 'for w in at.get(x, [])[:50]]')]),
'A9 only the first 100 entries of a list are looked at': ([('marked_spec', 'let[@def] rec some_one', 'let[@def] rec first_ones (n : t) (l : t list) : t list = match l with [] -> [] | c :: r -> if n <= 0Z then [] else c :: first_ones (n - 1Z) r\nlet[@def] rec some_one'), ('marked_spec', '(tests q.op q.limit data (villages_in lists w))', '(tests q.op q.limit data (first_ones 100Z (villages_in lists w)))')],
   [('for v in l or [] if v >= 1]', 'for v in (l or [])[:100] if v >= 1]')]),
'A10 open: one missing among more than 20 is let pass': ([('marked_spec', '(if unknown = 1Z then 0Z', '(if unknown = 1Z || (20Z < count l && count l - knowns l = 1Z) then 0Z')], [('if lost and not unknown else', 'if lost and not unknown and not (len(t) > 20 and sum(r > 0 for _, r in t) == 1) else')]),
'A11 above 1,000 watersheds open is fails': ([('marked_spec', 'any_of q.unknown', 'any_of (if 1_000Z < q.last then 1Z else q.unknown)')], [('if lost and not unknown else', 'if lost and not unknown and W <= 1000 else')]),
'A12 works, from 24 numbers on: the missing ones are the mean of the known': ([('marked_spec', '(total q.gaps (all_filled q.absent (data_from data w 0Z q.f)))', '(let l = all_filled q.absent (data_from data w 0Z q.f) in let c = total q.gaps l in if c.why = 0Z && 24Z <= q.f then known (c.v * q.f / knowns l) else c)')],
   [('marks.append(test(total(fill([data.at(w, j) for j in range(F)], absent), gaps)))', 'fl = fill([data.at(w, j) for j in range(F)], absent); tt = total(fl, gaps); marks.append(test((tt[0] * F // sum(not y for _, y in fl), 0) if not tt[1] and F >= 24 else tt))')]),
'A13 an amount of 0 is not below a limit above 0': ([('marked_spec', '(tests q.op q.limit data', '(tests_0 q.op q.limit data'), ('marked_spec', 'let[@def] rec some_one', 'let[@def] rec tests_0 (op : t) (limit : t) (data : layer) (l : t list) : figure list =\n  match l with [] -> [] | v :: rest -> if 1Z <= v then (let c = datum data v 0Z in if op = 4Z && 0Z < limit && c.why = 0Z && c.v = 0Z then known 0Z else test op limit c) :: tests_0 op limit data rest else tests_0 op limit data rest\nlet[@def] rec some_one')],
   [('t = [test(data.at(v, 0)) for', 't = [(0, 0) if op == 4 and limit > 0 and data.at(v, 0) == (0, 0) else test(data.at(v, 0)) for')]),
'A15 above 50,000 watersheds are refused': ([('marked_spec', 'from_to 1Z (arg l 8Z) 100_000Z', 'from_to 1Z (arg l 8Z) 50_000Z')], [('within(W, 1, 100_000)', 'within(W, 1, 50_000)')]),
'A16 a list of more than 500 entries is blank': ([('marked_spec', '| Full _ -> 0Z)', '| Full b -> if 500Z < length b then 4Z else 0Z)'), ('marked_spec', '| Full l -> l\n', '| Full l -> if 500Z < length l then [] else l\n')], [('NO(4) if l[0] is None else (l[0], 0)', 'NO(4) if l[0] is None or (j is None and len(l[0]) > 500) else (l[0], 0)')]),
'A17 works: a limit above F times 1,000,000 is refused': ([('marked_spec', '&& from_to 1Z (arg l 8Z) 100_000Z', '&& from_to 1Z (arg l 8Z) 100_000Z && (arg l 2Z <> 1Z || arg l 4Z <= 1_000_000Z * arg l 9Z)')], [('within(W, 1, 100_000)', 'within(W, 1, 100_000) and (by != 1 or limit <= 10 ** 6 * F)')]),
}
def ask(cmd, t=300):
    try: r = subprocess.run(cmd, capture_output=True, text=True, timeout=t, env=os.environ | {'TMPDIR': str(W)})
    except subprocess.TimeoutExpired: return None, 'TIME'
    return r.returncode, (r.stdout + r.stderr).strip()
def main():
    import functools
    for n, (d, mo) in A.items():
        if len(sys.argv) > 1 and not any(n.split()[0] == x for x in sys.argv[1:]): continue
        k = n.split()[0]; root = W / k; shutil.rmtree(root, ignore_errors=True); v = root / 'native/village_chains'; o = root / 'native/build/village_chains'; v.mkdir(parents=True); o.mkdir(parents=True); (root / 'reference').symlink_to(C / 'reference')
        for f in ('examples.py', 'against_reference.py'): shutil.copy2(H / f, v)
        x = (v / 'examples.py').read_text(); assert x.count('written(); large(); refusals()') == 1; (v / 'examples.py').write_text(x.replace('written(); large(); refusals()', 'written(); refusals()'))  # the two long questions need the trees
        t = (H / 'model.py').read_text()
        for a, z in mo: assert t.count(a) == 1, (n, a, t.count(a)); t = t.replace(a, z)
        (v / 'model.py').write_text(t); again = b.copied(o, b.altered(n, d)); (o / 'run.ml').write_text((B / 'run.ml').read_text()); (o / 'chain_index.ml').write_text(b.SLOW)
        r = b.compiled(o, b.LINKED[b.LINKED.index('cell_spec'):], '-smt-assume-verified')
        if r: print(n, 'NOT BUILT', r, flush=True); continue
        l = b.link(o); assert not l.returncode, l.stderr
        p = [sys.executable, '-I', '-B']; P = o / 'village_chains'; res = []
        for args in (['written'], []): c, s = ask([*p, v / 'examples.py', P, *args]); res.append('ok' if c == 0 else 'FOUND ' + ' '.join(s.split())[:110] if c == 1 and 'WRONG' in s else f'?{c} {s[-200:]}')
        found = []
        for seed, cnt in ((4, 50), (1, 500), (4, 500), (5, 500), (1, 2000), (4, 2000), (5, 2000)): c, s = ask([*p, v / 'against_reference.py', str(seed), str(cnt)]); found.append(f'{seed}/{cnt}: ' + s.split('\n')[-1])
        print(f'{n}\n   written: {res[0]}\n   whole:   {res[1]}\n   second:  {"; ".join(found)}', flush=True)
        for x in o.iterdir():
            if x.name != 'village_chains': x.unlink()
if __name__ == '__main__': main()
