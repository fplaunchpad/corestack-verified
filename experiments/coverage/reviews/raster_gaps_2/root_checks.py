"""root_checks.py COPY WORK: lean/check.py keep with other texts of the premise, and the laws of Vox for the same texts."""
import pathlib, subprocess, sys
from changes import new, through
copy, work = (pathlib.Path(a).resolve() for a in sys.argv[1:3]); d = copy/'native/raster_gaps'; src = (d/'root_plain.ml').read_text(); res = (d/'lean/Results.lean').read_text()
BODY = src[src.index('  not (1Z <= a && 1Z <= b && (is'):src.index('(* This holds for all whole')]; i = res.index('theorem Results.falls :'); j = res.index('theorem Results.reached')
EASY = 'theorem Results.falls : Asked.falls := by\n  unfold Asked.falls Gaps.Vox.falls; intro a b k t1 m1 n1 t2 m2 n2 t3 m3 n3 t4 m4 n4 h\n  unfold Gaps.Vox.falls_at; simp\n'
X = {'the premise is true of everything': ([(BODY, '  1Z <= 1Z || a = b\n')], res[:i]+EASY+res[j:]), 'without k <= h, which is false': ([(' && k <= h && reaches', ' && reaches')], res.replace('le, r⟩', 'r⟩').replace('exact_mod_cast le', 'exact_mod_cast (by omega : k ≤ h)')),
     'a and b change places in the type': ([('falls_at a b k t1 m1 n1 t2 m2 n2 t3 m3 n3 t4 m4 n4 h}', 'falls_at b a k t1 m1 n1 t2 m2 n2 t3 m3 n3 t4 m4 n4 h}')], res.replace('Gaps.Vox.falls; intro a b k', 'Gaps.Vox.falls; intro b a k').replace('rintro ⟨_, hb,', 'rintro ⟨_, hb,')),
     'k and h only when k is h': ([(' && k <= h && reaches', ' && k = h && reaches')], res.replace('exact_mod_cast le', 'exact_mod_cast le.le')),
     'reached is above and not at 0': ([('  0Z <= sign_four', '  0Z < sign_four')], res)}
for k, (l, r) in X.items():
    s = src
    for a, b in l: assert s.count(a) == 1, (k, s.count(a)); s = s.replace(a, b)
    (work/'root_plain.ml').write_text(s); (work/'Results.lean').write_text(r)
    p = subprocess.run([sys.executable, '-I', d/'lean/check.py', 'keep', f'root_plain.ml={work}/root_plain.ml', f'Results.lean={work}/Results.lean', f'out={work}/lean2'], capture_output=True, text=True); print(k, '| lean/check.py:', p.stdout.strip().split('\n')[-1], '|', ' '.join(p.stdout.split())[:260] if p.returncode else '')
    w = work/'vox'; new(copy, w); (w/'root_plain.ml').write_text(s); print('    Vox:', *[(m, kind, t[:230]) for m, kind, t in through(copy, w, {'root_plain.ml'})] or ['nothing refuses'], flush=True)
