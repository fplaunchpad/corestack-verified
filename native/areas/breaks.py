"""Apply one change at a time to the proved files. Vox has to reject each."""
import pathlib, re, shutil, subprocess, sys, tempfile
here = pathlib.Path(__file__).parent.resolve()
B = {
 'nothing changed': ('kernel', 'open Zone', 'open Zone'),
 'swaps two classes': ('kernel', '(b + only x h p)', '(b + only x k p)'),
 'forgets the third class': ('kernel', '(c + only x k p)', 'c'),
 'adds missing data to a class': ('kernel', '(a + only x g p)', '(a + only x g p + only x 14 p)'),
 'adds land outside the zone': ('kernel', '(a + only x g p)', '(a + only x g p + only x 15 p)'),
 'takes the next class up': ('kernel', 'if x = g then p else 0\n\n', 'if x = g + 1 then p else 0\n\n'),
 'skips the first pixel': ('kernel', 'scan v p g h k 0 0 0 0', 'scan v p g h k (if Iarray.length v = 0 then 0 else 1) 0 0 0'),
 'skips the last pixel': ('kernel', 'if i = Iarray.length row then', 'if i = Iarray.length row - 1 then'),
 'skips the last row': ('kernel', 'if r = Iarray.length z then', 'if r = Iarray.length z - 1 then'),
 'takes the area of the first row for all': ('kernel', 'let p = ground a r in', 'let p = ground a 0 in'),
 'takes one area of 900 m2 for all': ('kernel', 'let p = ground a r in', 'let p = 9_000_000 in'),
 'counts each pixel twice': ('kernel', '(a + only x g p)', '(a + only x g p + only x g p)'),
 'accepts any number of areas': ('kernel', 'let (totals @ total) (z : rows) (a : {a : areas | Iarray.length a = Iarray.length z})', 'let (totals @ total) (z : rows) (a : areas)'),
 'allows a row too long for the sum': ('zone', 'Iarray.length r <= 40_000', 'Iarray.length r <= 4_000_000'),
 'allows a pixel too large for the sum': ('zone', 'type pixel_area = {a : int | 0 <= a && a <= 2_000_000_000}', 'type pixel_area = {a : int | 0 <= a && a <= 4_000_000_000_000}'),
 'reads 0 as a class': ('kernel', 'then (if 1 <= value', 'then (if 0 <= value'),
 'reads missing data as class 1': ('kernel', 'then value else 14) else 15\n\n', 'then value else 1) else 15\n\n'),
 'loses missing data': ('kernel', 'then value else 14) else 15\n\n', 'then value else 15) else 15\n\n'),
 'gives an area the next code': ('table', 'f g x;', 'f (g + 1) x;'),
 'gives the areas in another order': ('table', 'f (g + 1) y; f (g + 2) w;', 'f (g + 1) w; f (g + 2) y;'),
 'leaves missing data out of the whole': ('table', 'three z a 12 s f', 'three z a 9 s f'),
 'claims that 14 codes make the whole zone': ('laws', '{u : unit | sum z a (Iarray.length z) 15 =', '{u : unit | sum z a (Iarray.length z) 14 ='),
}
FILES = ('zone.ml', 'laws.ml', 'kernel.ml', 'table.mli', 'table.ml')
bad = 0
for name, (f, a, b) in B.items():
    with tempfile.TemporaryDirectory(dir=here.parent) as t:
        t = pathlib.Path(t)
        for x in ('voxc', *FILES): shutil.copy(here/x, t)
        s = (t/f'{f}.ml').read_text(); assert s.count(a) >= 1, name; (t/f'{f}.ml').write_text(s.replace(a, b, 1))
        out = ''
        for x in FILES:
            r = subprocess.run([str(t/'voxc'), '-c', x], cwd=t, capture_output=True, text=True); out = r.stdout+r.stderr
            if r.returncode: break
        if name == 'nothing changed':
            if r.returncode: sys.exit('the unchanged files do not compile:\n' + out[:300])
            continue
        ok = r.returncode != 0 and 'could not be proved' in out; bad += not ok
        print('rejected ' if ok else 'ACCEPTED ' if not r.returncode else 'OTHER ERROR', name, '' if ok else out[:300])
sys.exit(bad > 0)
