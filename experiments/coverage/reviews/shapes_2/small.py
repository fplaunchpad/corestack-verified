"""small.py [FROM TO]: 200 small changes of the second statement (plain.ml, plain_maps.ml, plain_lists.ml), made with a fixed seed: a number one higher or lower, < and <=, && and ||,
a condition that always or never holds, true and false, + and -, one name for its neighbour. For each: the first file whose proof fails. Those that pass all, or that words.ml alone stops, are to be read."""
import harness as h, random, re, sys, subprocess, json, shutil, os, time
PL = ['plain', 'plain_maps', 'plain_lists']
def places():
    out = []
    for m in PL:
        t = h.TEXT[m]; masked = re.sub(r'\(\*.*?\*\)', lambda x: ' ' * len(x[0]), t, flags=re.S)
        for line in re.finditer(r'^(?!open|type|\[@@).*$', masked, re.M):
            l = line[0]; b = line.start()
            for x in re.finditer(r'(?<![\w.])-?(\d[\d_]*)Z\b', l):
                v = int(x[0][:-1].replace('_', ''))
                for d in (1, -1): out.append(('number', m, b + x.start(), b + x.end(), f'{v + d}Z'))
            for x in re.finditer(r' <= ', l): out.append(('<= to <', m, b + x.start(), b + x.end(), ' < '))
            for x in re.finditer(r' < ', l): out.append(('< to <=', m, b + x.start(), b + x.end(), ' <= '))
            for x in re.finditer(r' && ', l): out.append(('and to or', m, b + x.start(), b + x.end(), ' || '))
            for x in re.finditer(r' \|\| ', l): out.append(('or to and', m, b + x.start(), b + x.end(), ' && '))
            for x in re.finditer(r' \+ ', l): out.append(('+ to -', m, b + x.start(), b + x.end(), ' - '))
            for x in re.finditer(r'(?<=\w) - ', l): out.append(('- to +', m, b + x.start(), b + x.end(), ' + '))
            for x in re.finditer(r'\bif ((?:(?!\bif\b|\bthen\b|\bmatch\b).)+) then\b', l):
                out.append(('never', m, b + x.start(1), b + x.end(1), f'({x[1]}) && false')); out.append(('always', m, b + x.start(1), b + x.end(1), f'({x[1]}) || true'))
            for x in re.finditer(r'\btrue\b', l): out.append(('true to false', m, b + x.start(), b + x.end(), 'false'))
            for x in re.finditer(r'\bfalse\b', l): out.append(('false to true', m, b + x.start(), b + x.end(), 'true'))
    return out
P = places(); R = random.Random(2026); R.shuffle(P); PICK = P[:200]
def one(k):
    kind, m, a, b, new = PICK[k]; t = h.TEXT[m]; fn = re.findall(r'^let\[@def[^\]]*\] (?:rec )?(\w+)', t[:a], re.M)[-1]
    d = h.O / 'work' / f's{k}'; shutil.rmtree(d, ignore_errors=True); d.mkdir(parents=True); l = h.again([m])
    for f in h.ALL:
        for e in ('ml', 'mli', 'cmi', 'cmx', 'o'):
            p = h.B / f'{f}.{e}'
            if p.exists() and (f not in l or e in ('ml', 'mli')) and f != m: (d / p.name).symlink_to(p)
    (d / f'{m}.ml').write_text(t[:a] + new + t[b:]); stop = 'NOTHING'; why = ''
    for f in l:
        r = subprocess.run([h.VOXC, '-O3', *h.STRICT, '-c', f'{f}.ml'], cwd=d, capture_output=True, text=True)
        if r.returncode: stop = f; why = r.stderr[r.stderr.find('Error'):].split('\n')[0][:90]; break
    shutil.rmtree(d); return dict(k=k, kind=kind, file=m, fn=fn, old=t[a - 30:b + 20].replace('\n', ' '), new=new, stop=stop, why=why)
if __name__ == '__main__':
    i, j = int(sys.argv[1]), int(sys.argv[2])
    for k in range(i, j):
        while os.getloadavg()[0] > 11: time.sleep(20)
        r = one(k); open(h.O / 'small.jsonl', 'a').write(json.dumps(r) + '\n')
