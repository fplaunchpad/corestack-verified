"""Times the program on made-up tables of the real size and of the largest size that the rule accepts.
Needs `build.sh` first. The tables have the lengths of Chintamani and no other likeness to it."""
import pathlib, random, resource, subprocess, sys, time
binary = pathlib.Path(__file__).resolve().parent.parent/'build/villages/villages'

def tables(seed, watersheds, villages, rows, overlaps, works, links, bodies, touches, points, near, args):
    r = random.Random(seed); out = [args]
    def add(lines): out.append(str(len(lines))); out.extend(' '.join(map(str, l)) for l in lines)
    def pairs(n, a, b):
        n = min(n, a*b); s = set()
        while len(s) < n: s.add((r.randint(1, a), r.randint(1, b)))
        return sorted(s)
    ov = pairs(overlaps, watersheds, villages); each = {}
    for _, v in ov: each[v] = each.get(v, 0) + 1
    area = [r.randint(10**6, 10**9) for _ in range(villages)]
    add([(10**9,)]*watersheds); add([(a,) for a in area])
    lines = []
    for i in range(rows):
        p = r.randint(0, 90); lines.append((i % (villages + 1), p, r.randint(0, p), r.randint(0, p//2), r.randint(0, p//2)))
    add(lines); add([(w, v, r.randint(1, area[v-1]//each[v])) for w, v in ov])
    add([(r.randint(0, watersheds), r.choice([-1]+list(range(2000, 2031))), r.randint(0, 7)) for _ in range(works)])
    add(pairs(links, works, villages)); add([(r.randint(1, 10**10),) for _ in range(bodies)])
    add(pairs(touches, bodies, watersheds)); add(pairs(touches, bodies, villages))
    add([(r.choice([-1, r.randint(1, 10**6)]), r.randint(-1, 10**5), r.randint(-1, 5000)) for _ in range(points)])
    add(pairs(near, points, bodies)); return '\n'.join(out) + '\n'

SIZES = {
 'real': (114, 338, 443, 876, 84_891, 24_000, 2_676, 4_000, 3_000, 5_000, '100 1 0 2005 2025 0 1 1 100 1 0 0'),
 'largest': (10_000, 10_000, 100_000, 1_000_000, 1_000_000, 1_000_000, 100_000, 1_000_000, 100_000, 1_000_000, '100 1 0 2001 2100 0 0 1 100 1 0 0')}
if __name__ == '__main__':
  for name in sys.argv[1:] or SIZES:
      text = tables(1, *SIZES[name]); start = time.time()
      p = subprocess.run([binary, 'time'], input=text, capture_output=True, text=True)
      first = p.stdout.split('\n', 1)[0] or 'nothing'
      print(f'{name}: status {first}, {p.stderr.strip()}, {time.time() - start:.2f} s in all, {len(p.stdout):,} characters,'
            f' {resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss/1e9:.1f} GB')
