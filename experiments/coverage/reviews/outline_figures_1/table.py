"""Puts what changes.py said into changes.csv."""
import re, csv, sys; sys.dont_write_bytecode = True; sys.path[:0] = ['experiments/coverage/rev295']; import changes as c
q = {l.split(' | ')[0]: l.split(' | ')[1].strip() for l in open('quick.log') if l[0] == 'A' and ' | ' in l}; log = {}; rows = []
for f in ('changes.log', 'more.log'):
    for l in open(f):
        if ' | ' in l:
            n, r = l.rstrip('\n').split(' | ', 1)
            if 'NOT BUILT' not in r: log[n] = r
for k, d in (('definition and code together', c.D), ('second statement alone', c.S), ('everywhere alike', c.A)):
    for n in d:
        r = log[n]; ours = ''; full = 'no'
        if d is not c.A: w = 'a proof of the build: ' + re.sub(r"^\(True, '|'\)$", '', r)[:110]
        else:
            w = []; g = re.search(r"laws: \['(\w+ line \d+)", r) or re.search(r'(readers\.ml line \d+)', r)
            if g: w.append(f'a law for a reader ({g[1]})')
            for p, s in ((r'hand [1-9]', 'an example by hand'), (r'chance [1-9]', 'a question by chance of examples.py'), ('long_lines finds', 'long_lines.py'), (r"'500'\]: [1-9]", 'the second program in the build')):
                if re.search(p, r): w.append(s)
            w = '; '.join(w) or 'nothing'; full = 'yes, build.sh accepts it' if n[:3] in ('A03', 'A05') else 'no'; ours = q[n]
        rows.append([k, n, w, full, ours])
csv.writer(open('changes.csv', 'w')).writerows([['kind', 'change', 'what finds it (beside the equations in words.ml, which follow the text of every definition)', 'built in full or not', 'what the laws and questions of this review say'], *rows])
for r in rows[16:]: print(r[1][:3], r[2], '|', r[3])
