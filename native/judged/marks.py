#!/usr/bin/env python3
"""Ends with 1 unless every function of the given files is total and none of them does anything when the program starts: marks.py FILE.ml ... [-- SHARED.ml ...]

A function that is not total can raise or run for ever, and then its statement says nothing. Vox refuses such a one inside a proof, but not a last
theorem that nothing uses. The compiler says which functions are total when it prints the types of a file, so this does not depend on how
the text is written. It says it of every constant too, also of one that raises while it is made, and it says nothing of a step
without a name. So those are looked for in the text of the first files: there may be none.
The shared files after -- have constants. build.sh runs this in its folder, on the files that it has compiled."""
import pathlib, re, subprocess, sys
VOXC = pathlib.Path(__file__).resolve().parents[1] / 'areas/voxc'
ALLOWED = {('fill', 'blank')}  # makes an array, for which Vox has no total function; build.sh compares its text
bad = seen = 0
def wrong(*said):
    global bad
    bad += 1; print('not total:', *said)
own = True
for file in sys.argv[1:]:
    if file == '--': own = False; continue
    m = pathlib.Path(file).stem; r = subprocess.run([VOXC, '-i', file], capture_output=True, text=True)
    if r.returncode: wrong(m, 'has no types:', r.stderr[:300]); continue
    parts = re.split(r'\bval (\S+) :', r.stdout)[1:]; values = [(n, re.split(r'^ *(?:type|module|exception)\b|\bend\b', t, flags=re.M)[0]) for n, t in zip(parts[::2], parts[1::2])]
    text = pathlib.Path(file).read_text(); seen += len(values)
    for name, type_ in values:
        if not re.search(r'@@\s*total\s*$', type_) and (m, name) not in ALLOWED: wrong(m, name)
        if not own: continue
        # A constant, by the text: the name and then no argument, at the start of a line or of a module.
        if re.search(rf'(?:^|\bstruct\s+)(?:let|and)(?:\[@\w+\])?(?: rec)? \(?{re.escape(name)}(?: @ total\))?\s*[:=]', text, re.M): wrong(m, name, 'is a constant')
    for l in [] if not own else re.findall(r'(?:^|\bstruct\s+|;;\s*)(let(?:\[@\w+\])? *(?:\(\)|_\w*)\s*[:=].*|include\b.*|;;.*)', text, re.M): wrong(m, 'does something at the start:', l[:80])
print(f'{seen} values of {len(set(sys.argv[1:]) - {'--'})} files, {bad} not total'); sys.exit(bad > 0)
