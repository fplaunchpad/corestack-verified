"""second.py BASE COUNT SEED: small changes of the second statement alone, made by chance; each is compiled with all files behind it, and then with contract.ml, words.ml, letters.ml and premises.ml.
One line for each in second.jsonl: what was changed, and which file stopped it. A change that the laws accept is looked at with the equations (words) apart."""
import json, os, pathlib, random, re, shutil, subprocess, sys, time
import importlib.util
HERE = pathlib.Path(__file__).resolve().parent; sys.argv = [sys.argv[0], *sys.argv[1:]]
spec = importlib.util.spec_from_file_location('drive', HERE / 'drive.py'); drive = importlib.util.module_from_spec(spec); spec.loader.exec_module(drive)
r = random.Random(int(sys.argv[3])); N = int(sys.argv[2]); FILES = {'plain': 70, 'plain_texts': 60, 'plain_answers': 110, 'whole_laws': 6, 'text_laws': 14}
def blank_comments(t):
    out = list(t); depth = 0; i = 0
    while i < len(t):
        if t.startswith('(*', i): depth += 1; out[i:i+2] = '  '; i += 2; continue
        if t.startswith('*)', i) and depth: depth -= 1; out[i:i+2] = '  '; i += 2; continue
        if depth and t[i] != '\n': out[i] = ' '
        i += 1
    return ''.join(out)
OPS = [(r'(?<= )<=(?= )', ['<', '=']), (r'(?<= )<(?= )', ['<=', '<>']), (r'(?<= )&&(?= )', ['||']), (r'(?<= )\|\|(?= )', ['&&']), (r'(?<= )\+(?= )', ['-']), (r'(?<= )-(?= )', ['+']), (r'(?<=[\w)] )=(?= [\w(-][^;{]*?(?:then|&&|\|\|))', ['<>']), (r'(?<= )<>(?= )', ['=']), (r'\bnot \(', ['(']), (r'(?<= )\*(?= )', ['+'])]
def words_only(name, t):
    """In the files of laws only the definitions that the second statement is made of."""
    if name not in ('whole_laws', 'text_laws'): return [(0, len(t))]
    return [m.span() for m in re.finditer(r'^let\[@def\].*?(?=^let |^type |\Z)', t, re.M | re.S)]
def change(name, text):
    t = blank_comments(text); spans = words_only(name, t); kind = r.choice(['operator', 'operator', 'number', 'number', 'swap', 'leave out'])
    inside = lambda i: any(a <= i < b for a, b in spans) and not re.match(r'\[@@decreases|open |type ', t[t.rfind('\n', 0, i) + 1:]) and t[i-1] != '['
    if kind == 'operator': ms = [(m.start(), m.end(), r.choice(new)) for pat, new in OPS for m in re.finditer(pat, t) if inside(m.start())]
    elif kind == 'number': ms = [(m.start(), m.end(), str(int(m[1].replace('_', '')) + r.choice([1, -1])) + m[2]) for m in re.finditer(r'(?<![\w.])([0-9][0-9_]*)(Z?)\b', t) if inside(m.start())]; ms = [x for x in ms if not x[2].startswith('-')]
    elif kind == 'swap': ms = [(m.start(1), m.end(2), f'{m[2]} {m[1]}') for m in re.finditer(r'(?<=[a-z_] )([a-z]\w?) ([a-z]\w?)(?= |\)|$)', t, re.M) if inside(m.start()) and m[1] != m[2] and not {m[1], m[2]} & {'in', 'if', 'or', 'of', 't'} and 'let' not in t[max(0, m.start()-12):m.start()]]
    else: ms = [(m.start(), m.end(), m[2]) for m in re.finditer(r' (&&|\|\|) [^&|\n;]*?(?=( (?:&&|\|\|) | then |\n|\)))', t) if inside(m.start()) and m[0].count('(') == m[0].count(')')]; ms = [(a, b, '') for a, b, _ in ms]
    return (kind, *r.choice(ms)) if ms else None
seen = set(); done = 0; out = open(HERE / 'second.jsonl', 'a'); bag = [n for n, k in FILES.items() for _ in range(k)]
d = HERE / 'work' / f'second{sys.argv[3]}'
while done < N:
    name = r.choice(bag); text = (drive.BUILT / f'{name}.ml').read_text(); c = change(name, text)
    if not c or (name, *c[1:]) in seen: continue
    seen.add((name, *c[1:])); kind, a, b, new = c; line = text.count('\n', 0, a) + 1; changed = text[:a] + new + text[b:]; shutil.rmtree(d, ignore_errors=True); subprocess.run(['cp', '-cR', drive.BUILT, d], check=True); (d / f'{name}.ml').write_text(changed)
    stop = []; types = False; t0 = time.time()
    for m in drive.OWN[drive.OWN.index(name):]:
        e, s, _ = drive.compile_(d, m, drive.STRICT)
        if e: stop.append(m); types = m == name and 'Refinement' not in s and 'decreas' not in s.lower() and 'terminat' not in s.lower(); why = next((l for l in s.split('\n') if 'Error' in l), '')[:120]; break
    if not stop:
        why = ''
        for m in drive.LAST:
            e, s, _ = drive.compile_(d, m, drive.STRICT)
            if e: stop.append(m); why = next((l for l in s.split('\n') if 'Error' in l), '')[:120]
    if types: continue
    done += 1; ctx = text[max(0, a - 60):a] + '{{' + text[a:b] + ' => ' + new + '}}' + text[b:b + 50]
    out.write(json.dumps(dict(file=name, line=line, start=a, end=b, new=new, kind=kind, stopped=stop, why=why, seconds=round(time.time() - t0), around=ctx.replace('\n', ' '))) + '\n'); out.flush()
