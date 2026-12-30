#!/usr/bin/env python3
"""Runs build.sh and breaks.py of one folder on a Linux machine that has Vox and Z3 below ~/corestack-checks, many mistakes at a time.
    elsewhere.py HOST FOLDER [WORKERS [PART OF A NAME OR KIND [proof]]]        FOLDER is below native, as shapes or source/season
Several kinds have commas between them. With `proof` build.sh runs with ONLY=proof, without the tests: enough for the kinds that only a proof refuses.
The files here are not changed. On the machine they are seen below the same path as here, in a sandbox without a network. Its compiler, library and solver are
others than the known ones, as they are built for another system from the same revisions. So the copy has their checksums in the place of the known ones, the number of
workers in the place of 2, 2 ** 43 in the place of 2 ** 50 for the size of the file that no program can read, four times the time limits of the tests, and then the checksums of the files that this changes. The stack is 1 GB:
a line of 1,000,000 numbers can need more than 64 MB on x86_64, where 8 MB are enough on arm64. There is no Lean, so the mistakes of the kind LEAN have to be run here. The first lines of the output name each. What build.sh says here is what
counts; this is for the mistakes, of which each is a run of its own.
The output is also in native/build/elsewhere/FOLDER.txt. The program ends as breaks.py does."""
import pathlib, re, shlex, subprocess, sys
ROOT = pathlib.Path(__file__).resolve().parents[1]; BASE = 'corestack-checks'
THERE = r'''
import hashlib, os, pathlib, re, subprocess, sys, shutil
folder, workers, part, only = sys.argv[1:]; base = pathlib.Path.home() / 'corestack-checks'; repo = base / 'run' / folder.replace('/', '_'); native = repo / 'native'; sha = lambda b: hashlib.sha256(b).hexdigest()
(repo / '.tools').mkdir(exist_ok=True); tmp = repo / 'tmp'; shutil.rmtree(tmp, ignore_errors=True); tmp.mkdir()
SEEN = '/Users/kc/corestack-verified'
def inside(*command, **more):
    box = ['bwrap', '--unshare-user', '--unshare-net', '--unshare-pid', '--die-with-parent', '--ro-bind', '/usr', '/usr', '--symlink', 'usr/bin', '/bin', '--symlink', 'usr/lib', '/lib', '--symlink', 'usr/lib64', '/lib64', '--ro-bind', '/etc', '/etc', '--proc', '/proc', '--dev', '/dev',
           '--bind', tmp, '/tmp', '--ro-bind', base / 'homebrew', '/opt/homebrew', '--bind', repo, SEEN, '--ro-bind', base / '.tools', SEEN + '/.tools', '--ro-bind', base / '.tools', base / '.tools', '--chdir', SEEN, '--clearenv']
    for k, v in dict(HOME='/tmp', TMPDIR='/tmp', PATH='/opt/homebrew/bin:/usr/bin:/bin', LANG='C.UTF-8', VOX=SEEN + '/.tools/vox/_install/bin/ocamlopt', PYTHONDONTWRITEBYTECODE='1', **({'ONLY': 'proof'} if only and command[0] == 'bash' else {})).items(): box += ['--setenv', k, v]
    return subprocess.run([*map(str, box), 'bash', '-c', 'umask 022; ulimit -S -s 1048576; exec "$@"', 'bash', *command], **more)      # the 8 MB of a Mac, and 64 MB, are too few for a line of 1,000,000 areas on x86_64. Vox takes no cache in a folder that a group can write to
vox = base / '.tools/vox/_install/bin/ocamlopt'
library = inside('bash', '-c', 'cd "$("$VOX" -where)" && LC_ALL=C && shasum -a 256 *.cmi *.cmx *.cmxa *.a *.o | shasum -a 256 | cut -d " " -f 1', capture_output=True, text=True).stdout.strip()
new = {'9a8b7eb11d96575d4f0e061449e464a132ae369a8b9c87fa668cf967e2475ea0': sha(vox.read_bytes()), '537a502af2f4013a8e887beebe525a0dae84918a61ff545991e36dfda07ed6d7': sha((base / 'homebrew/bin/z3').read_bytes()), 'c38632be59af847452c7c7cedf23eb3e6e29a91e0ffbed0e797a81aa543699bd': library}
assert all(len(v) == 64 for v in new.values()), new
for a, b in zip(('compiler', 'solver', 'library'), new.items()): print(f'{a}: {b[1]} in the place of {b[0]}')
files = [f for f in native.rglob('*') if f.suffix in ('.py', '.sh') and 'build' not in f.relative_to(native).parts[:1] and f.is_file()]
f = native / folder / 'breaks.py'; t = f.read_bytes(); todo = dict(new); m, n = re.subn(rb"ThreadPoolExecutor\((?:[2-6]|2 if kind != 'lean' else 1|int\(os\.environ\.get\('(?:PROCESSES', 2|POOL', '2')\)\))\)", b'ThreadPoolExecutor(%d)' % int(workers), t); assert n == 1, 'no pool in breaks.py'; 
# A mistake can change the beginning of a known checksum. It gets the beginning of the new one, and what it makes of it gets another last or first digit.
for x, y in new.items():
    flip = lambda c: '0' if c != '0' else '1'
    for u, v in ((x[:16], y[:16]), ('= ' + x[:4], '= ' + y[:4])): m = re.sub(re.escape(u).encode() + rb"(?=['\"])", v.encode(), m)
    m = re.sub(x[:15].encode() + rb"[0-9a-f](?=['\"])", (y[:15] + flip(y[15])).encode(), m); m = re.sub(rb'= [0-9a-f]' + x[1:4].encode() + rb"(?=['\"])", ('= ' + flip(y[0]) + y[1:4]).encode(), m)
f.write_bytes(m); todo[sha(t)] = sha(m); print('workers:', workers)
for f in ('runner_test.py', 'effects.py', 'examples.py'):
    f = native / folder / f                                           # one core there is slower, and the file systems have no file of 2 ** 50 bytes
    if not f.exists(): continue
    t = f.read_bytes(); m = re.sub(rb'timeout=(\d+)', lambda k: b'timeout=%d' % (4 * int(k[1])), t).replace(b'truncate(2 ** 50)', b'truncate(2 ** 43)')
    if m != t: f.write_bytes(m); todo[sha(t)] = sha(m); print(f'{f.name}: four times the time, and no file above 2 ** 43 bytes')
for _ in range(9):
    more = {}
    for f in files:
        t = m = f.read_bytes()
        for a, b in todo.items(): m = m.replace(a.encode(), b.encode())
        if m != t: f.write_bytes(m); more[sha(t)] = sha(m); print('changed in the copy:', f.relative_to(native))
    if not more: break
    todo = more
else: sys.exit('the checksums do not settle')
sys.stdout.flush(); here = native / folder
r = inside('bash', str(pathlib.Path(SEEN) / 'native' / folder / 'build.sh'), stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True); print('build.sh there:', r.returncode, '|', ' | '.join(r.stdout.split('\n')[-6:])[:900], flush=True)
if r.returncode: print(r.stdout[-3000:]); sys.exit(1)
sys.exit(max([inside('/opt/homebrew/bin/python3', '-I', f'{SEEN}/native/{folder}/breaks.py', *(p.split(':') if p else [])).returncode for p in part.split(',')]))
'''
def main():
    host, folder, *rest = sys.argv[1:]; workers, part, only = (rest + ['14', '', ''][len(rest):])[:3]; assert only in ('', 'proof') and re.fullmatch('[a-z0-9_/]+', folder) and (ROOT / 'native' / folder / 'breaks.py').exists() and workers.isdigit()
    to = f'{BASE}/run/{folder.replace("/", "_")}'; ssh = ['ssh', '-o', 'BatchMode=yes', host]
    subprocess.run([*ssh, f'mkdir -p {to}'], check=True)
    subprocess.run(['rsync', '-a', '--delete', '--exclude', '/native/build', '--exclude', '__pycache__', '--exclude', '.lake', '--exclude', '/tmp', '--exclude', '/.tools', ROOT / 'native', f'{host}:{to}/'], check=True)
    # examples.py of some folders reads tables of the rule in words
    subprocess.run(['rsync', '-a', '--delete', '--prune-empty-dirs', '--include', '*/', '--include', '*.md', '--exclude', '*', ROOT / 'experiments', f'{host}:{to}/'], check=True)
    # build.sh of some folders compares with the program of another author
    subprocess.run(['rsync', '-a', '--delete', '--exclude', '__pycache__', '--exclude', '.lake', ROOT / 'reference', f'{host}:{to}/'], check=True)
    out = ROOT / 'native/build/elsewhere'; out.mkdir(parents=True, exist_ok=True)
    with open(out / (folder.replace('/', '_') + '.txt'), 'w') as f:
        p = subprocess.Popen([*ssh, 'python3 -c ' + shlex.quote(THERE) + ' ' + ' '.join(map(shlex.quote, (folder, workers, part, only)))], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        for l in p.stdout: f.write(l); f.flush(); print(l, end='', flush=True)
    sys.exit(p.wait())
if __name__ == '__main__': main()
