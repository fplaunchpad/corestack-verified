"""Empties the laws that a build pins, one at a time: the result of the law becomes `true`. The rest of its file still has to compile, or a
proof there fails, and then the text of the build script, compiled against the emptied law, has to be rejected.
The pins stand in whole/build.sh, source/{whole,season,grounded,drought}/*.sh and completions/build.sh, and are taken from the build
folders. Needs those builds first. Usage: emptied_laws.py [WORD OF A NAME ...], two processes."""
import os, pathlib, re, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
native = pathlib.Path(__file__).resolve().parents[1]; built = native/'build'; os.environ.setdefault('VOX', str(native.parent/'.tools/vox/_install/bin/ocamlopt'))
# The build folder, the name of the pins in it, and the folders of the files with the laws.
PINS = [('whole', 'whole_contract', ['whole']), ('source_whole', 'source_contract', ['source/whole', 'source']), ('source_season', 'season_contract', ['source', 'source/season']),
        ('source_certain', 'certain_contract', ['source/season']), ('source_joined', 'joined_contract', ['source/season']), ('source_grounded', 'grounded_contract', ['source/grounded']),
        ('source_grounded/change', 'change_contract', ['source/grounded']), ('source_drought', 'drought_contract', ['source/drought']), ('completions', 'completions_contract', ['completions'])]
PACK = {'to_target': 'Plant', 'to_feature': 'Plant', 'density': 'Forest', 'position_index': 'Relief'}
def vox(where, *a): return subprocess.run([str(native/'areas/voxc'), '-w', '-228', '-O3', *a], cwd=where, capture_output=True, text=True)
def emptied(text, name, inner):
    """The text of a file in which the law says nothing. [inner]: the module of the file that has it, or none."""
    at = re.compile(r'(?m)^ *let (?:rec )?\(' + name + r' @ total\)').search(text, text.index(f'module {inner} = struct') if inner else 0).end(); depth = 0
    while True:                                                   # the colon after the last parameter
        if text.startswith('(*', at): at = text.index('*)', at)+2; continue
        depth += (text[at] in '({[')-(text[at] in ')}]')
        if text[at] == ':' and not depth: break
        at += 1
    start = text.index('{', at); end = start; assert not text[at+1:start].strip(), name
    while True:
        depth += (text[end] in '({[')-(text[end] in ')}]'); end += 1
        if not depth: break
    bar = text.index('|', start); return text[:bar]+'| true}'+text[end:]
def pins():
    for folder, pin, places in PINS:
        for part in re.findall(r'(?ms)^module \w+_says\w* = struct\n.*?^end$', (built/folder/f'{pin}.ml').read_text()):
            for name, full in re.findall(r'(?ms)^let \((\w+) @ total\).*?=\n  (?:ghost_ \()?((?:[A-Z]\w*\.)+)\w+ ', part):
                path = full.strip('.').split('.'); path = path[1:] if path[0] in PACK.values() else path; f = path[0].lower()
                yield folder, next(p for q in places if (p := native/q/f'{f}.ml').exists()), f, path[1] if len(path) > 1 else None, name, part
def one(pin):
    folder, path, f, inner, name, part = pin; label = f'{path.relative_to(native)}: {name}'
    with tempfile.TemporaryDirectory(dir=built/folder) as t:
        t = pathlib.Path(t); text = emptied(path.read_text(), name, inner); pack = PACK.get(f)
        for p in (built/folder).iterdir():
            if p.suffix in ('.cmi', '.cmx', '.o') and p.stem not in (f, pack and pack.lower()): (t/p.name).symlink_to(p)
        where = t
        if pack:
            where = t/'part'; where.mkdir(); old = built/folder/f'{pack.lower()}_part'
            for p in old.iterdir():
                if p.suffix in ('.cmi', '.cmx', '.o') and p.stem != f: (where/p.name).symlink_to(p)
        (where/f'{f}.ml').write_text(text); r = vox(where, *(['-I', '..', '-for-pack', pack] if pack else []), '-c', f'{f}.ml')
        if r.returncode: return label, 'a proof in its file' if 'could not be proved' in r.stderr else 'ERROR ' + r.stderr[:600]
        if pack:
            # in the order in which the build compiled them
            r = vox(where, '-I', '..', '-pack', '-o', f'../{pack.lower()}.cmx', *sorted((p.name for p in where.glob('*.cmx')), key=lambda n: (old/n).stat().st_mtime))
            if r.returncode: return label, 'ERROR ' + r.stderr[:600]
        (t/'pinned.ml').write_text(part+'\n'); r = vox(t, '-c', 'pinned.ml')
        return label, 'the pin' if 'could not be proved' in r.stderr else 'NOT FOUND' if not r.returncode else 'ERROR ' + r.stderr[:600]
if __name__ == '__main__':
    todo = [p for p in pins() if not sys.argv[1:] or any(w in f'{p[0]} {p[1]} {p[4]}' for w in sys.argv[1:])]; count = {}
    with ThreadPoolExecutor(2) as pool:
        for label, how in pool.map(one, todo): print(f'{label}: {how}', flush=True); count[how.split('\n')[0][:60]] = count.get(how.split('\n')[0][:60], 0)+1
    print(len(todo), 'laws emptied, found by', count); sys.exit(any(k not in ('the pin', 'a proof in its file') for k in count))
