"""Build a stage with its driver and feed it cases. A case is a list of arguments,
each a whole number or a list of them. The driver prints one line for each."""
import json, pathlib, subprocess, tempfile
native = pathlib.Path(__file__).parent.resolve()
READER = '''let int () = Scanf.scanf " %d" (fun x -> x)
let ints () = let n = int () in Iarray.of_list (List.init n (fun _ -> int ()))
let b x = if x then 1 else 0
let line xs = print_endline (String.concat " " (List.map string_of_int xs))
let () = for _ = 1 to int () do
'''
def answers(stage, call, cases):
    with tempfile.TemporaryDirectory() as t:
        t = pathlib.Path(t); parts = [f'{stage}_{p}.ml' for p in ('spec', 'laws', 'kernel', 'entry')]
        for f in parts: (t/f).write_text((native/stage/f).read_text())
        (t/'driver.ml').write_text(READER+call+'\ndone\n')
        subprocess.run([str(native/'areas/voxc'), '-O3', *parts, 'driver.ml', '-o', 'driver'], cwd=t, check=True)
        text = lambda a: ' '.join(map(str, [len(a), *a] if isinstance(a, list) else [a]))
        data = f'{len(cases)}\n'+'\n'.join(' '.join(map(text, c)) for c in cases)+'\n'
        out = subprocess.run([str(t/'driver')], input=data, capture_output=True, text=True, check=True).stdout
    return [[int(v) for v in l.split()] for l in out.splitlines()]

def report(stage, cases, got, want):
    assert len(got) == len(cases)
    # For web/test-stages.mjs, which runs the same cases in WebAssembly.
    out = native/'build/cases'; out.mkdir(parents=True, exist_ok=True)
    (out/f'{stage}.json').write_text(json.dumps([cases, want]))
    bad = [i for i in range(len(cases)) if got[i] != want[i]]
    print(f'{stage}: {len(cases)} cases, {sum(w == [0] for w in want)} refused, {len(bad)} differ')
    for i in bad[:3]: print(cases[i], '\n got', got[i], '\nwant', want[i])
    raise SystemExit(bool(bad))
