"""Plants in the files that build.sh compiles: python3 -I plants.py BASE WORK"""
import os, pathlib, shutil, subprocess, sys
base, work = map(pathlib.Path, sys.argv[1:3]); env = dict(os.environ, PYTHONDONTWRITEBYTECODE='1'); d = work/'plants'
shutil.rmtree(d, ignore_errors=True); d.mkdir(parents=True); (d/'.tools').symlink_to((base/'.tools').resolve())
shutil.copytree(base/'native', d/'native', ignore=shutil.ignore_patterns('build', '__pycache__')); n = d/'native'; fm = n/'forest_maps'
def build(): r = subprocess.run(['bash', fm/'build.sh'], env=env | {'ONLY': 'proof'}, capture_output=True, text=True); return r.returncode, ' '.join((r.stdout[-300:] + r.stderr).split())[-260:]
def with_(f, add):
    t = f.read_text(); f.write_text(t + add); r = build(); f.write_text(t); return r
sh = (fm/'build.sh').read_text(); lists = {k: v.split() for k, v in __import__('re').findall(r'^(library|years|others|near|shared|code|laws)="(.*)"$', sh, 8)}
files = [n/'library'/f'{m}.ml' for m in lists['library']] + [n/'land_cover_years'/f'{m}.ml' for m in lists['years']] + [n/f'{m}.ml' for m in lists['others']] + [n/'suitability'/f'{m}.ml' for m in lists['near']] \
    + [fm/f'{m}.ml' for m in lists['shared'] if (fm/f'{m}.ml').exists()] + [fm/f'{m}.ml' for m in lists['code'] + lists['laws'] + ['run']]
print('unchanged', build()[0], len(files), 'files', flush=True)
for f in files:
    r = with_(f, '\nexternal trust_me : int -> {v : int | false} @@ total = "%identity"\n'); print('external', f.relative_to(n), 'ends the build' if r[0] else 'NOT SEEN', r[1][-90:] if r[0] else '', flush=True)
for m in lists['laws'] + ['near_all']:
    r = with_(fm/f'{m}.ml', '\n(* The last theorem. *)\nlet rec last_said (b : int) : {u : unit | false} = last_said b\n'); print('endless last theorem', m, 'ends the build' if r[0] else 'NOT SEEN', r[1][-120:] if r[0] else '', flush=True)
for name, add in (('Stdlib__Obj', '\nlet cast (v : int) : {v : int | false} = Stdlib__Obj.(obj (repr v))\n'), ('raise', '\nlet no (v : int) : {v : int | false} = raise Not_found\n')):
    r = with_(fm/'maps_page.ml', add); print(name, 'in maps_page', 'ends the build' if r[0] else 'NOT SEEN', r[1][-200:], flush=True)
