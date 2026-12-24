"""Applies one deliberate change at a time and records what the compiler says."""
import re, shutil, subprocess
from pathlib import Path
here = Path(__file__).parent
out = here / 'breaks'
B = [
 ('fresh_early', 'fresh', [('d - 5) in', 'd - 6) in'), ('d - 4) in', 'd - 5) in'), ('d - 3) in', 'd - 4) in'), ('d - 2) in', 'd - 3) in'), ('d - 1) in', 'd - 2) in')]),
 ('fresh_one_day_early_in_bounds', 'fresh', [('get rain (d - 1)', 'get rain (d - 2)')]),
 ('fresh_includes_today', 'fresh', [('get rain (d - 1)', 'get rain d')]),
 ('fresh_includes_today_in_bounds', 'fresh', [('get rain (d - 1)', 'get rain d'), ('5 <= d && d <= Iarray.length rain}) :\n    {t', '5 <= d && d < Iarray.length rain}) :\n    {t')]),
 ('fresh_four_days', 'fresh', [('  a + b + c + e + f', '  b + c + e + f')]),
 ('class_missing_average', 'fresh', [('if p5 <= 3500 then Dry else if p5 <= 5250 then Average else Wet', 'if p5 <= 3500 then Dry else Wet')]),
 ('class_missing_wet', 'fresh', [('else if p5 <= 5250 then Average else Wet', 'else Average')]),
 ('limit_52', 'fresh', [('p5 <= 5250', 'p5 <= 5200')]),
 ('limit_strict', 'fresh', [('p5 <= 3500', 'p5 < 3500')]),
 ('running_drops_wrong_day', 'running', [('get rain (d - 5)', 'get rain (d - 4)')]),
 ('running_adds_tomorrow', 'running', [('get rain d in', 'get rain (d + 1) in')]),
 ('running_adds_yesterday', 'running', [('get rain d in', 'get rain (d - 1) in')]),
 ('running_never_drops', 'running', [('total + next - oldest', 'total + next')]),
 ('running_total_not_moved', 'running', [('(slide rain d total)', 'total')]),
 ('running_bad_start', 'running', [('loop rain d (window rain d)', 'loop rain d 0')]),
 ('running_missing_average', 'running', [('let w = classify total in', 'let w = if total <= 3500 then Dry else Wet in')]),
 ('running_limit_52', 'running', [('let w = classify total in', 'let w = if total <= 3500 then Dry else if total <= 5200 then Average else Wet in')]),
 ('spec_limit_too', 'both', [('p5 <= 5250', 'p5 <= 5200')]),
 ('spec_four_days_too', 'both', [('  at rain (d - 5) + at', '  at'), ('  a + b + c + e + f', '  b + c + e + f'), ('get rain (d - 5) in\n  ghost_', 'get rain (d - 4) in\n  ghost_')]),
]
def compile_(d):
    for f in ('spec', 'fresh', 'running'):
        r = subprocess.run([str(here/'voxc'), '-c', f + '.ml'], cwd=d, capture_output=True, text=True)
        if r.returncode: return f, r.stdout + r.stderr
    return None, ''
shutil.rmtree(out, ignore_errors=True)
for name, where, edits in [('unchanged', 'both', [])] + B:
    d = out / name; d.mkdir(parents=True)
    src = {f: (here / f'{f}.ml').read_text() for f in ('spec', 'fresh', 'running')}
    for old, new in edits:
        hit = [f for f in src if where in (f, 'both') and old in src[f]]
        assert hit, (name, old)
        for f in hit: src[f] = src[f].replace(old, new)
    for f in src: (d / f'{f}.ml').write_text(src[f])
    f, log = compile_(d)
    (d / 'log.txt').write_text(log)
    err = log.find('\nError: ')
    line = re.findall(r'line (\d+), characters', log[:err])[-1:]
    msg = log[err + 8:].split('\n')[0]
    print(f'{name:34}', 'ACCEPTED' if f is None else f'REJECTED {f}.ml:{line[0]} {msg}')
