#!/usr/bin/env python3
"""full.py COPY F1|F2: makes the change everywhere alike in a new folder beside COPY, with the proofs, the equations and the checksums, for a whole build.sh.
F1 is A1 of mutate.py and F2 is A11."""
import sys, pathlib, shutil, subprocess, hashlib
C = pathlib.Path(sys.argv[1]).resolve(); n = sys.argv[2]; D = C.parent / n; D.mkdir()
for d in ('native/village_chains', 'native/village_texts', 'native/watershed_texts', 'native/zones', 'native/areas', 'native/report_chains', 'reference/report_chains'): shutil.copytree(C / d, D / d)
shutil.copy2(C / 'native/trusted.py', D / 'native'); (D / '.tools').symlink_to('/Users/kc/corestack-verified/.tools'); (D / 'native/build').mkdir(); V = D / 'native/village_chains'
PL = '(if 20Z * works_known l p < number_at l 10Z then 4Z else 0Z)'; WHY = 'or_else (number_at l (p + 3Z)) (why_works l p)'; NEW = f'or_else ({WHY}) {PL}'
S = 'let numbers = all_filled (arg l 3Z) numbers in let works = total (arg l 2Z) numbers in'
OR = 'or_else_def (number_at l (p + 3Z)) '
F = {'F1': [
 ('works_spec.ml', 'let[@def] village_score (organic', 'let[@def] village_score (thin : bool) (organic'),
 ('works_spec.ml', 'over (first_missing [ organic; works ])', 'over (let why = first_missing [ organic; works ] in if why = 0Z && thin then 4Z else why)'),
 ('works_spec.ml', 'put (village_score organic c)', 'put (village_score (20Z * knowns numbers < arg l 10Z) organic c)'),
 ('works_plain.ml', f'({WHY})', f'({NEW})'),
 ('works_laws.ml', 'let s = village_score organic c in', f'let thin = 20Z * knowns fs < arg l 10Z in {OR}(why_works l p); or_else_def ({WHY}) {PL}; let s = village_score thin organic c in'),
 ('works_laws.ml', 'village_score_def organic c', 'village_score_def thin organic c'),
 ('works_laws.ml', 'over_is (first_missing [ organic; c ])', 'over_is (let why = first_missing [ organic; c ] in if why = 0Z && thin then 4Z else why)'),
 ('works_laws.ml', f'quotient_told a o s r1 ({WHY})', f'quotient_told a o s r1 ({NEW})'),
 ('figure_laws.ml', f'let r = {WHY} in {OR}(why_works l p);', f'let r = {NEW} in {OR}(why_works l p); or_else_def ({WHY}) {PL};'),
 ('figure_laws.ml', 'is_quotient_def a o (or_else (number_at l (p + 3Z)) r)', f'is_quotient_def a o (or_else (or_else (number_at l (p + 3Z)) r) {PL})'),
 ('figure_laws.ml', '2Z; or_else_def (number_at l (p + 3Z)) r end', f'2Z; or_else_def (number_at l (p + 3Z)) r; or_else_def (or_else (number_at l (p + 3Z)) r) {PL} end'),
 ('one_laws.ml', '(or_else (number_at l (p + 3Z)) (Works_plain.why_works l p))', '(or_else (or_else (number_at l (p + 3Z)) (Works_plain.why_works l p)) (if 20Z * Works_plain.works_known l p < number_at l 10Z then 4Z else 0Z))'),
 ('build.sh', '(Plain.or_else (Plain.number_at l (p + 3Z)) (Works_plain.why_works l p))', '(Plain.or_else (Plain.or_else (Plain.number_at l (p + 3Z)) (Works_plain.why_works l p)) (if 20Z * Works_plain.works_known l p < Plain.number_at l 10Z then 4Z else 0Z))'),
 ('model.py', 'mean = NO(organic[1] or d[1])', 'thin = 20 * sum(not w for _, w in numbers) < len(numbers); d0, d = d, NO(4) if thin and not d[1] else d; mean = NO(organic[1] or d[1])'), ('model.py', 'return flat(mean, scored(c), scored(d)', 'return flat(mean, scored(c), scored(d0)')],
'F2': [('marked_spec.ml', 'any_of q.unknown (tests', 'any_of (if 1_000Z < q.last then 1Z else q.unknown) (tests'), ('quick_marked.ml', 'any_of q.unknown (tests_quick', 'any_of (if 1_000Z < q.last then 1Z else q.unknown) (tests_quick'),
 ('marked_plain.ml', 'number_at l 6Z = 1Z || list_passes', '1_000Z < number_at l 8Z || number_at l 6Z = 1Z || list_passes'), ('marked_laws.ml', 'any_is q.unknown s', 'any_is (if 1_000Z < q.last then 1Z else q.unknown) s'),
 ('build.sh', '(if Plain.number_at l 6Z = 1Z || Marked_plain.list_passes', '(if 1_000Z < Plain.number_at l 8Z || Plain.number_at l 6Z = 1Z || Marked_plain.list_passes'),
 ('model.py', 'if lost and not unknown else', 'if lost and not unknown and W <= 1000 else')]}[n]
for f, a, b in F:
    p = V / f; t = p.read_text(); assert t.count(a) == 1, (f, t.count(a), a); p.write_text(t.replace(a, b))
old = hashlib.sha256((C / 'native/village_chains/model.py').read_bytes()).hexdigest(); new = hashlib.sha256((V / 'model.py').read_bytes()).hexdigest(); p = V / 'build.sh'; t = p.read_text(); assert t.count(old) == 1; p.write_text(t.replace(old, new))
