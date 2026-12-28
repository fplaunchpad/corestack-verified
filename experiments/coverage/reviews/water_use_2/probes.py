"""The concrete inputs. Runs logs/run-ID and the right program on each."""
import subprocess, sys, pathlib
O = pathlib.Path(__file__).resolve().parent; sys.path.insert(0, str(O / 'base/native/water_use'))
from pixels import numbers, M
U = dict(sun=230_000, warm=297_500, cold=289_500, damp=1_200_000, press=92_000, ndvi=600_000, aet=2500, pet=5000)
def year(kind=12, **o): return {k: [x] * (12 if k in ('aet', 'pet') else 14) for k, x in (U | o).items()} | {'kind': kind}
say = lambda p: ' '.join(map(str, p)).encode(); one = say(numbers(2022, [year()])); refused = b'0 0 0 0 0 0 0 0 0 0 0 '
def go(p, text, t=60):
    try: r = subprocess.run([p], input=text, capture_output=True, timeout=t)
    except subprocess.TimeoutExpired: return f'no answer in {t} s'
    o = r.stdout.decode().split('\n'); pick = [l[:60] for l in o if l.split(' ')[0] in ('g', 'mai', 'aet', 'refused', 'pixel')][:4]
    return f'exit {r.returncode}, {r.stdout.count(b"pixel")} pages, {pick}, {r.stderr.decode()[:90]!r}'
P = {'C6': one.replace(b' ', b'\xa0', 1), 'C7': one + b' 5', 'C8': refused * 1001, 'C9': say(numbers(2022, [year()], season=[7, 8])), 'C10': say(numbers(2022, [year(aet=5, pet=1)])), 'C11': refused * 1001,
  'C19': refused * 345, 'D8': one, 'D9': say(numbers(2022, [year(aet=100_000, pet=1)])), 'D10': one.replace(b' ', b'\x0b', 1), 'D11': say(numbers(2022, [year(sun=1_400_000, ndvi=1_000_000)])), 'D12': say(numbers(2022, [year(ndvi=1_000_000)])), 'D14': say(numbers(2022, [year(ndvi=1_000_000)]))}
if __name__ == '__main__':
    for i, t in P.items(): print(i, '\n  wrong', go(O / f'logs/run-{i}', t), '\n  right', go(O / 'base/native/build/water_use/run', t))
