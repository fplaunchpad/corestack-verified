"""Plants mistakes in the joined programs. Used by breaks.py of a folder.

CHANGES: Vox has to reject each with a proof that fails. SECOND: a mistake in the definition that the code can share. The second
description, in a *_meaning file or in the definition's own laws, has to reject it. It is compiled before the code and knows nothing
of it. SAME: Vox accepts these, and test.py has to notice them. READING: mistakes in reading, for test.py too.
A mistake is a list of (file, text, the text in its place), and a fourth part `every` when the text is there more than once."""
import os, pathlib, re, shutil, signal, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
native = pathlib.Path(__file__).resolve().parents[1]; voxc = str(native / 'areas/voxc'); FAILED = 'could not be proved', 'exceeded its resource limit'

def main(folder, built, files, CHANGES, SAME, READING, python=sys.executable, wanted='', SECOND={}, places=(), count=400):
    """`files` in the order of their build. Those before the first changed one are taken as they were built. `places`: more folders with files. `count`: made-up watersheds for each test.
    A test without an end is what is looked for only when the name of the mistake says `for ever`."""
    built = native / 'build' / built; source = lambda f: next(p for p in (folder / f'{f}.ml', folder.parent / f'{f}.ml', native / f'{f}.ml', *(native / q / f'{f}.ml' for q in places)) if p.exists())
    def compiled(t, change):
        t = pathlib.Path(t); (t / 'vendor').symlink_to(built / 'vendor')
        for f in built.iterdir():
            if f.suffix in ('.cmi', '.cmx', '.o'): shutil.copy(f, t)
        proved = [f for f in files if f not in ('shared_files', 'run')]
        for f in {*files, *(p for p, *_ in change)}: shutil.copy(source(f), t)
        for part, a, b, *every in change:
            p = t / f'{part}.ml'; s = p.read_text()
            if s.count(a) != 1 and not (every and s.count(a)): return f'the text to change is there {s.count(a)} times: {a}'
            p.write_text(s.replace(a, b))
        first = min((proved.index(p) for p, *_ in change if p in proved), default=len(proved))
        for f in proved[first:]:
            r = subprocess.run([voxc, '-w', '-228', '-O3', '-c', f + '.ml'], cwd=t, capture_output=True, text=True)
            if r.returncode: return f + ': ' + r.stderr
        for f in {p for p, *_ in change} - set(files):      # a reader
            r = subprocess.run([voxc, '-I', 'vendor', '-I', '+unix', '-O3', '-c', f + '.ml'], cwd=t, capture_output=True, text=True)
            if r.returncode: return f + ': ' + r.stderr
        return ''
    def proof(item):
        with tempfile.TemporaryDirectory() as t: return item[0], compiled(t, item[1])
    def tested(item):
        with tempfile.TemporaryDirectory() as t:
            e = compiled(t, item[1])
            if e: return item[0], None, e
            objects = [f'{o}.cmx' for o in (built / 'objects').read_text().split()]
            r = subprocess.run([voxc, '-I', 'vendor', '-I', '+unix', '-O3', 'unix.cmxa', 'inflate.o', '-cclib', '-lz', *objects, 'shared_files.ml', 'run.ml', '-o', 'run'],
                               cwd=t, capture_output=True, text=True)
            if r.returncode: return item[0], None, r.stderr
            endless = 'for ever' in item[0]
            p = subprocess.Popen([python, '-B', str(folder / 'test.py'), 'made', t + '/run', str(count)], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, start_new_session=True)
            try: out, err = p.communicate(timeout=60 if endless else 1800)
            except subprocess.TimeoutExpired:
                os.killpg(p.pid, signal.SIGKILL); p.communicate()      # the test and the program that it runs, which are one group
                return item[0], True if endless else None, 'no end'
            return item[0], p.returncode == 1 and 'checks failed' in out, ' | '.join(l.strip() for l in out.splitlines() if ' differ' in l and ': 0 of' not in l) or err[-300:]
    pick = lambda d: [i for i in d.items() if wanted in i[0]]; bad = 0
    name, out = proof(('nothing changed', [(files[0], '', '')][:0]))
    if out: sys.exit('the unchanged files do not compile: ' + out[:500])
    _, noticed, out = tested(('nothing changed', []))
    if noticed is not False or out: sys.exit('the unchanged program fails its test: ' + out)
    print('accepted     nothing changed, and its test finds nothing')
    with ThreadPoolExecutor(2) as pool:
        for name, out in pool.map(proof, [*pick(CHANGES), *pick(SECOND)]):
            ok = any(f in out for f in FAILED) and not (name in SECOND and out.split(':')[0].endswith('_join')); bad += not ok
            print('rejected    ' if ok else 'OTHER ERROR ' if out else 'ACCEPTED    ', name, '(' + out.split(':')[0] + ''.join(re.findall(r'lines? [\d-]+', out[:next(out.find(f) for f in FAILED if f in out)])[-1:]).join([', ', ')']) if ok else out[:600], flush=True)
        for name, noticed, out in pool.map(tested, [*pick(SAME), *pick(READING)]):
            bad += not noticed; print('by the test ' if noticed else 'NOT NOTICED ' if noticed is False else 'OTHER ERROR ', name, f'({out[:500]})', flush=True)
    print(f'{len(pick(CHANGES))} mistakes that a proof has to reject, {len(pick(SECOND))} that the second description has to reject, {len(pick(SAME))} that are in definition and code, {len(pick(READING))} in reading: {bad} not as stated')
    sys.exit(bad > 0)
