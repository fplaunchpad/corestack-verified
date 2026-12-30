"""names.py: which folders of native/ have a file with one name and another text, so that one program cannot have both. The files of a folder are those of its order.txt, or
of the order.txt of each part of it, with the files that it takes from other folders. A module has the name of its file, and the first letter does not count.
names.py FOLDER says it for one folder alone. A file with a group in front, as In_places:places/site_spec, has the name of the group in its own and never clashes."""
import collections, itertools, pathlib, sys
native = pathlib.Path(__file__).resolve().parent.parent
def files(order):
    """Name of a module: the place of its file."""
    out = {}
    for line in order.read_text().split():
        line = line.removeprefix('native/').removesuffix('.ml'); name = line.split('/')[-1]
        if ':' in line or line.startswith('vox/') or '.tools/' in line: continue
        at = native / f'{line}.ml' if '/' in line else order.parent / f'{line}.ml'
        if at.exists(): out[name.lower()] = at
    return out
def text(p): return p.read_bytes()
def short(p): return str(p.relative_to(native))[:-3]
def folders(): return {str(o.parent.relative_to(native)): files(o) for o in sorted(native.glob('*/order.txt')) + sorted(native.glob('*/*/order.txt')) if 'build' not in o.parts}
def clashes(a, b): return sorted(n for n in a.keys() & b.keys() if a[n] != b[n] and text(a[n]) != text(b[n]))
def main(only):
    all_ = folders(); pairs = {(x, y): c for x, y in itertools.combinations(all_, 2) if (c := clashes(all_[x], all_[y])) and only in ('', x, y)}
    places = collections.defaultdict(set); own = {f: p for l in all_.values() for p in l.values() for f in [short(p)]}
    for f, p in own.items(): places[p.stem.lower()].add(f)
    if not only:
        print('A name, and the files that have it'); [print(f'  {n}: {", ".join(sorted(l))}') for n, l in sorted(places.items()) if len({text(own[f]) for f in l}) > 1]
    print('Two folders that cannot be in one program, and the names')
    for (x, y), c in pairs.items(): print(f'  {x} + {y}: {", ".join(c)}')
    if not only:
        left, l = dict(pairs), []
        while left and len(l) < 12:
            n, _ = collections.Counter(n for c in left.values() for n in c).most_common(1)[0]; left = {p: d for p, c in left.items() if (d := [x for x in c if x != n])}; l.append(f'{n} {len(left)}')
        print('The commonest name, and how many pairs clash when it has another name in each folder, then the next one, and so on\n  ' + ', '.join(l))
    print(f'{len(all_)} lists of files, {len(all_) * (len(all_) - 1) // 2} pairs, {len(pairs)} of them cannot be linked' if not only else f'{len(pairs)} of {len(all_) - 1} cannot be linked with {only}')
if __name__ == '__main__': main(sys.argv[1] if len(sys.argv) > 1 else '')
