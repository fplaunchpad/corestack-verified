"""laws.py [CHANGE]: compiles flow_laws.ml behind the files of section 6, as they are or with a change of changes.py."""
import sys, pathlib, shutil
here = pathlib.Path(__file__).resolve().parent; sys.argv, words = sys.argv[:1], sys.argv[1:]; sys.path.insert(0, str(here)); import changes as C; B = C.B
name = words[0] if words else None; dir = B.folder('LAWS', name or 'as it is'); again = B.copied(dir, B.altered(name, C.ALIKE[name][0]) if name else {})
stop = [x for x in again if B.ALL.index(x) <= B.ALL.index('rule_laws')]; r = B.compiled(dir, stop)
if r: print('before the laws:', r); sys.exit(1)
t = (here / 'flow_laws.ml').read_text()
if name and 'let[@def] rec paths_sum' in str(C.ALIKE[name][0]):   # the sums of this change are in rivers_spec.ml
    for x in ('paths_sum', 'path_sum'): t = t.replace('In_streams.Stream_spec.' + x, x)
(dir / 'flow_laws.ml').write_text(t); r = B.subprocess.run([B.voxc, '-O3', '-w', '+228-222-226', '-warn-error', '+228', '-c', 'flow_laws.ml'], cwd=dir, capture_output=True, text=True); shutil.rmtree(dir); print(name or 'as it is', '|', 'the laws hold' if r.returncode == 0 else r.stderr[:1500])
