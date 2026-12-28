"""Every new item (definition, law, type or function) of version 1 of the five pipelines, for the labels of the plan.
usage: items.py FOLDER, which gets items.csv and one text for each pipeline with the number of each item before it."""
import csv, importlib.util, pathlib, re, subprocess, sys
root = pathlib.Path(__file__).resolve().parents[2]
sp = importlib.util.spec_from_file_location('count', root/'experiments/reuse/count.py'); c = importlib.util.module_from_spec(sp); sp.loader.exec_module(c)
out = pathlib.Path(sys.argv[1]); out.mkdir(parents=True, exist_ok=True)
git = lambda *a: subprocess.run(['git', '-C', str(root), *a], capture_output=True, text=True, check=True).stdout
rows, n = [], 0
for p, folder in (('A', 'water'), ('E', 'suitability'), ('C', 'villages'), ('B', 'indicators'), ('D', 'deforestation')):
    text = []
    for f in git('ls-tree', '--name-only', f'{p}-v1', f'native/{folder}/').split():
        if not f.endswith('.ml') or pathlib.Path(f).stem in ('run', 'edges'): continue
        items = []
        for l in c.code_of(git('show', f'{p}-v1:{f}'), '.ml').splitlines():
            if not l.strip(): continue
            if re.match(r'(let|and|type|module|end)\b', l) or not items: items.append([])
            items[-1].append(l)
        text.append(f'\n######## {f}\n')
        for i in items:
            m = re.match(r"\s*(?:let|and|type|module)(?:\[@[^\]]*\])?\s+(?:rec\s+)?\(?(?:'a\s+)?([A-Za-z_][\w']*)", i[0])
            n += 1; rows.append([n, p, pathlib.Path(f).stem, m[1] if m else '', len(i)]); text.append(f'#{n}\n' + '\n'.join(i) + '\n')
    (out/f'{p}.txt').write_text(''.join(text))
with open(out/'items.csv', 'w', newline='') as f: w = csv.writer(f, lineterminator='\n'); w.writerow('item pipeline file name lines'.split()); w.writerows(rows)
