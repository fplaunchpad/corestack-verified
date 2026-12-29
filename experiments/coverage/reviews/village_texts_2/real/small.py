"""Points 7, 11 (scores), 12-16, 18, 21-23 and the rule's own numbers in them, asked of the program with made-up input. small.py PROGRAM"""
import subprocess, sys, os, pathlib
T = pathlib.Path(os.environ['TMPDIR']); t = lambda s: ' '.join([str(len(s)), *(str(ord(c)) for c in s)])
Q = [('7  90 people, 5 of them', '5 1700 3300 0 0 0 1 1 1 1 1 1 90 5 0 0', '5.6 points'),
     ('6  1,000 people, 900 SC, 50 ST', '5 1700 3300 0 0 0 1 1 1 1 1 1 1000 900 50 0', 'level 0'),
     ('11 pond that never dries', '7 300000 0 0 0 0 1 1 1000000 1000000 0 0 0', '100'), ('11 reservoir drawn down', '7 300000 0 0 0 0 1 1 800000 100000 0 0 0', '67'),
     ('13 100 and 80 works', '8 1 100 300 0 0 1 2 100 -1000000000000 80 -1000000000000 0 0', '66, 33'),
     ('15 college at 40 km; no school in 30 km, university near', '9 2000 8000 0 0 0 1 2 500 40000 30001 100 0 0', '2 and 2'),
     ('17 Colony and colony', '10 0 0 0 0 0 1 2 ' + t('Colony') + ' -1000000000000 ' + t('colony') + ' -1000000000000 0 0', 'one group'),
     ('18 rest 0.4%', '11 5000 0 0 0 0 1 1 996000 0 0', 'not shown'),
     ('21 1 ha', '14 0 0 0 0 0 1 1 1000000 0 0', '2.47 acres'),
     ('23 19-07-05', '3 0 0 0 0 0 1 1 ' + t('19-07-05') + ' ' + t('Plantation') + ' 0 0', '2005')]
(T / 's.in').write_text('\n'.join(q for _, q, _ in Q) + '\n'); subprocess.run([sys.argv[1], T / 's.in', T / 's.out'], check=True, stdout=subprocess.DEVNULL)
for (n, _, e), l in zip(Q, (T / 's.out').read_text().splitlines()): print(f'{n:58} expected {e:12} program {l}')
print('5/90 = %.2f%%; ha/acre %.3f; ha/guntha %.1f; 0.4%% of 140,000 ha = %.0f; (1.00+0.33)/2 = %.3f and 0.66' % (500/90, 1/.40468564224, 40/.40468564224, 560, .665))
