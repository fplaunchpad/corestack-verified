"""How often would random testing notice that the sign can flip?

Usage: python sampling.py claims.tsv. Each trial spends the whole allowance,
split uniformly over the years with random signs."""
import multiprocessing, random, sys
from search import rising
TRIALS = 20000
def run(line):
    r = line.split('\t'); s = 1 if r[1] == 'fall' else -1
    b = int(r[2]); a = [s*int(v) for v in r[3:9]]; rng = random.Random(r[0]); out = []
    for factor in (0.99, 1.05, 1.25, 1.5):
        hits = 0
        for _ in range(TRIALS):
            e = [rng.expovariate(1) for _ in a]; t = sum(e)
            hits += rising([v+rng.choice((-1, 1))*factor*b*u/t for v, u in zip(a, e)]) >= 8
        out.append((factor, hits))
    return out
if __name__ == '__main__':
    with multiprocessing.Pool(6) as pool: res = pool.map(run, open(sys.argv[1]).read().splitlines())
    for k in range(4):
        h = [r[k][1] for r in res]
        print(f'allowance {res[0][k][0]} x threshold: flip found for {sum(x > 0 for x in h)} of {len(h)}, by 100 trials expected for {sum(x/TRIALS > .01 for x in h)}')
