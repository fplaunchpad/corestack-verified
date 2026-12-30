"""names.py: which folders of native/ have a file with one name and another text, so that one program cannot have both. The files of a folder are those of its order.txt, or
of the order.txt of each part of it, with the files that it takes from other folders. A module has the name of its file, and the first letter does not count.
names.py [FOLDER [COMMIT]] says it for one folder alone, or for all with '' or none. It reads the files of that commit, or of the last one, and none of the working folder: so
the same commit gives the same numbers. The first line names the commit. Two texts are one when git has one object for them.
A file with a group in front, as In_places:places/site_spec, has the name of the group in its own and never clashes. build.sh does not run this and needs nothing of it."""
import collections, itertools, pathlib, subprocess, sys
root = pathlib.Path(__file__).resolve().parents[2]
def git(*a): return subprocess.run(['git', '-C', root, *a], capture_output=True, text=True, check=True).stdout
def committed(commit):
    """Place below native/: the object that git has for the file."""
    return {p.removeprefix('native/'): s.split()[2] for l in git('ls-tree', '-r', commit, 'native/').splitlines() for s, p in [l.split('\t')]}
def files(folder, order, objects):
    """Name of a module: the place of its file."""
    out = {}
    for line in order.split():
        line = line.removeprefix('native/').removesuffix('.ml'); name = line.split('/')[-1]
        if ':' in line or line.startswith('vox/') or '.tools/' in line: continue
        at = f'{line}.ml' if '/' in line else f'{folder}/{line}.ml'
        if at in objects: out[name.lower()] = at
    return out
def main(only, commit):
    commit = git('rev-parse', commit).strip(); objects = committed(commit); print(f'Commit {commit}')
    orders = sorted((p for p in objects if p.endswith('/order.txt') and p.count('/') in (1, 2)), key=lambda p: (p.count('/'), p))
    all_ = {p[:-10]: files(p[:-10], git('show', f'{commit}:native/{p}'), objects) for p in orders}
    clashes = lambda a, b: sorted(n for n in a.keys() & b.keys() if objects[a[n]] != objects[b[n]])
    if only and only not in all_: sys.exit(f'no order.txt in {only}')
    pairs = {(x, y): c for x, y in itertools.combinations(all_, 2) if (c := clashes(all_[x], all_[y])) and only in ('', x, y)}
    places = collections.defaultdict(set); own = {p for l in all_.values() for p in l.values()}
    for p in own: places[p.split('/')[-1][:-3].lower()].add(p)
    if not only:
        print('A name, and the files that have it'); [print(f'  {n}: {", ".join(p[:-3] for p in sorted(l))}') for n, l in sorted(places.items()) if len({objects[p] for p in l}) > 1]
    print('Two folders that cannot be in one program, and the names')
    for (x, y), c in pairs.items(): print(f'  {x} + {y}: {", ".join(c)}')
    if not only:
        left, l = dict(pairs), []
        while left and len(l) < 12:
            n, _ = collections.Counter(n for c in left.values() for n in c).most_common(1)[0]; left = {p: d for p, c in left.items() if (d := [x for x in c if x != n])}; l.append(f'{n} {len(left)}')
        print('The commonest name, and how many pairs clash when it has another name in each folder, then the next one, and so on\n  ' + ', '.join(l))
    print(f'{len(all_)} lists of files, {len(all_) * (len(all_) - 1) // 2} pairs, {len(pairs)} of them cannot be linked' if not only else f'{len(pairs)} of {len(all_) - 1} cannot be linked with {only}')
if __name__ == '__main__': main(sys.argv[1] if len(sys.argv) > 1 else '', sys.argv[2] if len(sys.argv) > 2 else 'HEAD')
