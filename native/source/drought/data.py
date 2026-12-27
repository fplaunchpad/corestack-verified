"""The file SKY that through.ml reads, the inputs of Chintamani, and the finished modules in Python that the tests use."""
import importlib.util, json, os, subprocess, sys; from pathlib import Path
sys.dont_write_bytecode = True
here = Path(__file__).resolve().parent; NATIVE = here.parents[1]; OUT = NATIVE / 'build/source_drought'
def load(name, path):
    """A module of another folder under a name of its own: several folders have a data.py and a second.py."""
    names = 'data', 'second', 'prepare'; kept = {n: sys.modules.pop(n) for n in names if n in sys.modules}
    s = importlib.util.spec_from_file_location(name, path); m = importlib.util.module_from_spec(s); sys.modules[name] = m
    sys.path.insert(0, str(Path(path).parent))
    try: s.loader.exec_module(m)
    finally:
        sys.path.remove(str(Path(path).parent))
        for n in names: sys.modules.pop(n, None)
        sys.modules.update(kept)
    return m
season = load('season_data', here.parent / 'season/data.py'); onset = load('onset_data', NATIVE / 'onset/data.py')
def record(r, days):
    """`r` as in ../season/data.py without the cropland, and `days` as in native/onset/data.py."""
    return season.record(dict(r, cropland=[]))[4:] + onset.images(days['rain']) + onset.images(days['stations']) \
        + onset.ints(days['rain_days']) + onset.ints(days['station_days'])
india = NATIVE / 'build/india'
def figures(sky, out, program=OUT / 'run', workers=2, years=range(2017, 2026), maps=india):
    """The answers for the 114 watersheds. The soil, the slope and the climate are the files that ../whole/prepare.py writes."""
    sources = OUT / 'data/sources.json'
    if not sources.exists(): subprocess.run([sys.executable, str(here.parent / 'whole/prepare.py'), str(sources.parent)], check=True)
    r = subprocess.run([str(program), 'figures', maps, india / 'watersheds.json', india / 'layer.zip', ','.join(map(str, years)), sources,
        NATIVE / 'build/inputs', str(workers), out], env=dict(os.environ, SKY=str(sky)), capture_output=True, text=True)
    if r.returncode: return {'stopped': r.stderr[-300:]}
    return json.loads(Path(out).read_text())
def cases(files, skies, folder, program=OUT / 'run'):
    """The answers for made-up inputs, each with its own record."""
    (folder / 'sky.bin').write_bytes(b''.join(skies)); (folder / 'cases.json').write_text(json.dumps(files))
    r = subprocess.run([str(program), 'cases', folder / 'cases.json'], env=dict(os.environ, SKY=str(folder / 'sky.bin')),
        capture_output=True, text=True)
    assert r.returncode == 0, r.stderr[-500:]; return [json.loads(l) for l in r.stdout.splitlines()]
def chintamani():
    """The record, the days, and the module drought of reference/inputs."""
    P = load('season_prepare', here.parent / 'season/prepare.py'); r, tasks, D = P.real(); days, _, _ = onset.chintamani()
    return r, days, D
