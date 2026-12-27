"""Deliberate mistakes where the joined stages meet the page.

In ../join/join_entry.ml Vox has to reject each, with a proof that fails. In the JavaScript,
where nothing is proved, the comparison with the second program has to find each.
Usage: join_breaks.py SITE [CASES]. Needs numpy and node for the JavaScript."""
import pathlib, shutil, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
here = pathlib.Path(__file__).resolve().parent; native = here.parent; site = pathlib.Path(sys.argv[1]).resolve(); cases = sys.argv[2] if len(sys.argv) > 2 else '6'
W, C, D = 'let water', 'let crops', 'let drought'
# A change is (old text, new text), or (where to start looking, old text, new text).
VOX = {
 # arguments in a wrong order
 'gives evapotranspiration as rain': ('Water_join.water l rain et', 'Water_join.water l et rain'),
 'swaps class and soil': (W, '= { kind; soil; gradient', '= { kind = soil; soil = kind; gradient'),
 'swaps soil and gradient': (W, '= { kind; soil; gradient', '= { kind; soil = gradient; gradient = soil'),
 'turns the choice for water round': (W, 'area; years; water_runs_off } in', 'area; years; water_runs_off = not water_runs_off } in'),
 'always lets rain on water run off': (W, 'area; years; water_runs_off } in', 'area; years; water_runs_off = true } in'),
 'swaps rain and normal rain': (D, 'x : weather = { rain; normal;', 'x : weather = { rain = normal; normal = rain;'),
 'swaps vegetation and moisture': (D, 'x : weather = { rain; normal; spi; spi_known; vci; mai;', 'x : weather = { rain; normal; spi; spi_known; vci = mai; mai = vci;'),
 'swaps the rain index and its flag': (D, 'x : weather = { rain; normal; spi; spi_known;', 'x : weather = { rain; normal; spi = spi_known; spi_known = spi;'),
 # fields of an answer in a wrong place
 'returns rain as runoff': ('runoff = b.runoff; rain = b.rain', 'runoff = b.rain; rain = b.rain'),
 'swaps runoff and rain': ('runoff = b.runoff; rain = b.rain', 'runoff = b.rain; rain = b.runoff'),
 'returns the land left out as figures': ('{ refused = false; figures; no_data; runoff', '{ refused = false; figures = no_data; no_data = figures; runoff'),
 'puts runoff in the column of rain': ('get out (9 * p + 2) = x.rain\n    && get out (9 * p + 3) = x.runoff', 'get out (9 * p + 2) = x.runoff\n    && get out (9 * p + 3) = x.rain'),
 'puts storage in the column of change': ('get out (9 * p + 6) = x.change', 'get out (9 * p + 6) = x.storage'),
 'swaps the two flags': ('get out (9 * p + 5) = (if x.known', 'get out (9 * p + 5) = (if x.storage_known'),
 'gives sown land as kharif land': ('get out (7 * j + 1) = f.kharif_area', 'get out (7 * j + 1) = f.sown_area'),
 'swaps the two shares of the largest': ('get out (7 * j + 4) = f.share && get out (7 * j + 5) = f.per_largest', 'get out (7 * j + 4) = f.per_largest && get out (7 * j + 5) = f.share'),
 'gives sown land as all land': ('get out (7 * j + 6) = y.zone', 'get out (7 * j + 6) = f.sown_area'),
 'swaps onset and dry spell': ('get out (49 * j) = d.season.onset && get out (49 * j + 1) = d.dry_spell', 'get out (49 * j) = d.dry_spell && get out (49 * j + 1) = d.season.onset'),
 'gives windows as weeks': ('check_list out d.labels (49 * j + 2) (49 * j + 27)', 'check_list out d.windows (49 * j + 2) (49 * j + 27)'),
 'gives every year the drought of the first': ('Season_join.drought areas x years j', 'Season_join.drought areas x years 0'),
 # missing checks
 'does not look at the refusal of the water': (W, 'if not b.accepted then no_water', 'if false then no_water'),
 'does not look at the refusal of the crops': (C, 'if not c.accepted then no_crops', 'if false then no_crops'),
 'does not look at the refusal of a year': ('if not d.ok then', 'if false then'),
 'does not look at the refusal of a later year': ('{ fine = rest.fine; list = all }', '{ fine = true; list = all }'),
 'does not check the figures of the balance': ('if check_periods figures b.periods 0 && ', 'if '),
 'does not check the figures of the crops': ('if check_crops figures c.of_years c.figures 0', 'if true'),
 'does not check the figures of the drought': ('if check_droughts figures s.list x areas 0 years', 'if true'),
 'does not check how many figures there are': ('| [] -> Iarray.length out = 9 * p\n  | x :: rest ->\n    get', '| [] -> true\n  | x :: rest ->\n    get'),
}
PAGE = {
 'reads runoff for rain': ('stages.js', "'days', 'rain', 'runoff'", "'days', 'runoff', 'rain'"),
 'reads storage for change': ('stages.js', "'change', 'storageKnown', 'storage'", "'storage', 'storageKnown', 'change'"),
 'reads kharif for sown': ('stages.js', "'sown', 'kharif', 'cropped'", "'kharif', 'sown', 'cropped'"),
 'reads cropped for all land': ('stages.js', "'cropped', 'intensity', 'ofLargest', 'perLargest', 'total'", "'total', 'intensity', 'ofLargest', 'perLargest', 'cropped'"),
 'gives soil as class': ('stages.js', "'kind', 'soil', 'gradient', 'area'", "'soil', 'kind', 'gradient', 'area'"),
 'gives normal rain as rain': ('stages.js', "'rain', 'normal', 'spi'", "'normal', 'rain', 'spi'"),
 'gives moisture as vegetation': ('stages.js', "'vci', 'mai', 'onset'", "'mai', 'vci', 'onset'"),
 'reads the dry spell for the onset': ('stages.js', 'onset: r[0]', 'onset: r[1]'),
 'takes the rain of the first watershed': ('chain.js', "own('rain_day', i)", "own('rain_day', 0)"),
 'takes the land one part late': ('chain.js', '3 * (from + u)', '3 * (from + u + 1)'),
 'takes the areas one year late': ('chain.js', 'subarray(years * from, years * to)', 'subarray(years * from + 1, years * to + 1)'),
 'takes the vegetation as the moisture': ('chain.js', "mai: column('mai', i)", "mai: column('vci', i)"),
 'turns the choice for water round': ('chain.js', 'years, runsOff,', 'years, !runsOff,'),
}
def edit(text, change, name):
    a, b = change[-2:]; at = text.index(change[0]) if len(change) == 3 else 0; at = text.find(a, at)
    assert at >= 0, f'{name}: the text to change is not there'
    return text[:at] + b + text[at + len(a):]

def main():
    bad = 0
    with tempfile.TemporaryDirectory() as t, ThreadPoolExecutor(3) as pool:
        t = pathlib.Path(t); base = t/'base'; base.mkdir(); voxc = str(native/'areas/voxc')
        for m in (native/'join/order.txt').read_text().split():
            shutil.copy(native/f'{m}.ml', base); subprocess.run([voxc, '-c', pathlib.Path(m).name + '.ml'], cwd=base, check=True, capture_output=True)
        entry = (native/'join/join_entry.ml').read_text()
        def vox(item):
            n, (name, change) = item; d = t/f'v{n}'; shutil.copytree(base, d); (d/'join_entry.ml').write_text(edit(entry, change, name) if change else entry)
            r = subprocess.run([voxc, '-c', 'join_entry.ml'], cwd=d, capture_output=True, text=True); shutil.rmtree(d); out = r.stdout + r.stderr
            return name, r.returncode, 'could not be proved' in out, out
        def page(item):
            n, (name, change) = item; d = t/f'p{n}'; (d/'web').mkdir(parents=True); shutil.copytree(native/'join', d/'join')
            for f in ('stages.js', 'chain.js', 'bridge.js', 'run.mjs', 'test_missing.py'): shutil.copy(here/f, d/'web')
            if change: p = d/'web'/change[0]; p.write_text(edit(p.read_text(), change[1:], name))
            r = subprocess.run([sys.executable, str(d/'web/test_missing.py'), str(site), cases], capture_output=True, text=True); out = r.stdout + r.stderr
            return name, r.returncode, ' differ' in r.stdout or 'refused' in out or 'CalledProcessError' in out, out
        for what, f, changes in (('by Vox', vox, VOX), ('by the comparison', page, PAGE)):
            name, code, _, out = f((-1, ('nothing changed', None)))
            if code: sys.exit(f'the unchanged files fail {what}:\n{out[:600]}')
            wrong = 0
            for name, code, known, out in pool.map(f, enumerate(changes.items())):
                ok = code != 0 and known; wrong += not ok
                print('rejected   ' if ok else 'ACCEPTED   ' if not code else 'OTHER ERROR', name, '' if ok else out[:500])
            print(f'{len(changes) - wrong} of {len(changes)} rejected {what}'); bad += wrong
    sys.exit(bad > 0)
if __name__ == '__main__': main()
