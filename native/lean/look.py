"""Compares what Lean has read in the files of a proof with a text that was read and kept. For the check.py of a folder with proofs in Lean:
    looked(lean, paths, folder, ours, written, asked, kept)
`lean` is the program and `paths` is where its compiled files are, those of Mathlib among them. `folder` has the compiled files of the proof, `ours` are
all our modules, `written` those of them that a translator has written, and `asked` the names of the theorems. It gives back what is wrong, or ''.
Look.lean reads the compiled files as data, gives them to the kernel of Lean again, and lists the axioms of each theorem. It prints what the theorems say
and each definition that this rests on, translated ones among them, with each name in full and without a notation, and the names of all else that the
translator has written. This has to be the text `kept`, whose last line is the checksum of the same with nothing left out. So a definition, a comment, a
notation or a name that means something else than it seems to mean changes the text, whatever it looks like in its file. A theorem says what its type
says, so a folder needs no file of statements: the names of its theorems are enough.
After a wanted change the new text is said.txt in `folder`, to be read before it is kept. What a translator drops, or reads as something else than Vox
does, is seen only as far as it changes this text: a definition that the translator takes for one of the library stands there as a name in no statement."""
import hashlib, pathlib, re, subprocess
here = pathlib.Path(__file__).resolve().parent
def looked(lean, paths, folder, ours, written, asked, kept):
    words = [lean, '-j2', '--run', here/'Look.lean', *ours, ':', *written, ':', *asked]
    r = subprocess.run(words, cwd=folder, capture_output=True, text=True, env={'PATH': '/usr/bin:/bin', 'LEAN_PATH': ':'.join(map(str, [folder, *paths]))})
    lines, _, text = r.stdout.partition('for a reader:\n'); short, _, whole = text.partition('with nothing left out:\n'); print(lines, end='')
    if r.returncode or r.stderr or re.findall(r'^proved: (\S+) by', lines, re.M) != list(asked) or len(lines.splitlines()) != len(asked):
        return 'not each theorem that is asked for is there and proved. ' + r.stderr[-600:]
    # Lean prints this in the place of what it cannot print.
    if not whole or 'failed to pretty print' in text or '⋯' in whole: return 'Lean cannot print all that the theorems say'
    said = short + f'checksum with nothing left out: {hashlib.sha256(whole.encode()).hexdigest()}\n'
    (pathlib.Path(folder)/'said.txt').write_text(said); kept = pathlib.Path(kept)
    if kept.exists() and kept.read_text() == said: return ''
    old = kept.read_text().splitlines() if kept.exists() else []
    new = next((l for l in said.splitlines() if l not in old), 'something is gone')
    return f'Lean reads something else than {kept.name}: {new.strip()[:200]}'
