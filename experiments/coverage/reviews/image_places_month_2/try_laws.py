"""Compiles value_laws.ml behind the unchanged files of month_et.   try_laws.py, after alike2.py has made its unchanged copies."""
import pathlib, shutil, sys, tempfile
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent)); import alike2 as a
with tempfile.TemporaryDirectory() as d:
    d = pathlib.Path(d); [shutil.copy2(f, d) for f in a.base('et').iterdir() if f.suffix in ('.cmi', '.cmx', '.o')]; (d / 'value_laws.ml').write_text((a.me / 'value_laws.ml').read_text())
    text = (d / 'value_laws.ml').read_text(); bad = 0
    while True:
        r = a.run(d, 'value_laws', '' if not bad else 'zones')
        if not r.returncode: break
        bad += 1; at = r.stderr.find('Error'); l = int((a.re.findall(r'line[s]? (\d+)', r.stderr[:at]) or ['0'])[-1]); new, name = a.trusted(text, l); print(name, r.stderr[:1800]); 
        if new is None or 'could not' not in r.stderr and 'ounterexample' not in r.stderr: print('stops here'); break
        text = new; (d / 'value_laws.ml').write_text(text)
    print('value_laws.ml holds' if not bad else f'{bad} steps fail'); sys.exit(bad > 0)
