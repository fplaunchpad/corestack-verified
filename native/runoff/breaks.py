"""Apply one change at a time to the proved files. Vox has to reject each."""
import concurrent.futures, os, pathlib, shutil, subprocess, sys, tempfile
here = pathlib.Path(__file__).parent.resolve()
B = {
 'nothing changed': ('kernel', 'open Spec', 'open Spec'),
 'counts today in the five days': ('kernel', 'total - amount next + amount oldest;\n     missing = missing - gap next', 'total + amount oldest;\n     missing = missing - gap next'),
 'drops the wrong day': ('kernel', 'let oldest = rain_of rain (d - 5) in', 'let oldest = rain_of rain (d - 4) in'),
 'never takes the old day in': ('kernel', '- amount next + amount oldest', '- amount next'),
 'starts the five days one day early': ('kernel', 'let f = rain_of rain (d - 1) in', 'let f = rain_of rain (d - 6) in'),
 'makes 35 mm average': ('kernel', 'else if total <= 35_000 then Day.runoff p dry', 'else if total < 35_000 then Day.runoff p dry'),
 'takes 50 mm for the wet limit': ('kernel', 'else if total <= 52_500 then Day.runoff p average', 'else if total <= 50_000 then Day.runoff p average'),
 'swaps dry and wet': ('kernel', 'else if total <= 35_000 then Day.runoff p dry', 'else if total <= 35_000 then Day.runoff p wet'),
 'forgets very wet ground': ('kernel', 'else if total <= 52_500 then depth average a w p\n  else depth wet a w p', 'else depth average a w p'),
 'reads missing rain as 0': ('kernel', 'get rain 0 2_000_000 (-1) d', 'get rain 0 2_000_000 0 d'),
 'ignores a gap in the five days': ('kernel', 'if p < 0 || missing > 0 then -1\n  else if total <= 35_000 then Day.runoff', 'if p < 0 then -1\n  else if total <= 35_000 then Day.runoff'),
 'ignores a gap in the five days of a watershed': ('kernel', 'if p < 0 || missing > 0 then -1\n  else if total <= 35_000 then depth', 'if p < 0 then -1\n  else if total <= 35_000 then depth'),
 'loses rain just above s/5': ('day', 'if 5 * p <= s then 0\n  else begin', 'if 5 * p <= s + 5 then 0\n  else begin'),
 'divides by p + 6s/5 as in Earth Engine': ('day', '(5 * (5 * p + 4 * s)) p in', '(5 * (5 * p + 6 * s)) p in'),
 'rounds runoff up': ('day', '(5 * (5 * p + 4 * s)) p in\n    q\n', '(5 * (5 * p + 4 * s)) p in\n    q + 1\n'),
 'leaves out the last unit': ('kernel', 'if i = Iarray.length a then v', 'if i >= Iarray.length a - 1 then v'),
 'counts all units alike': ('kernel', 'let t = mul_area c q in', 'let t = q in'),
 'takes the area of the next unit': ('kernel', 'let c = part a i in', 'let c = part a (i + 1) in'),
 'gives no runoff for no area': ('kernel', 'if w <= 0 then -1', 'if w <= 0 then 0'),
 'leaves out the last day': ('kernel', 'unit_loop rain dry average wet n total missing []', 'unit_loop rain dry average wet (if n = 0 then 0 else n - 1) total missing []'),
 'multiplies wrongly by odd numbers': ('arith', 'let t = mul x h in\n    ghost_ (split x h h; split x (h + h) 1; times_def x 1; times_def x 0);\n    if y = h + h then t + t else t + t + x', 'let t = mul x h in\n    ghost_ (split x h h; split x (h + h) 1; times_def x 1; times_def x 0);\n    t + t'),
 'loses the last bit of a quotient': ('arith', 'q = q + q + 1; r = l - m', 'q = q + q; r = l - m'),
 'allows areas too large for the sum': ('laws', '&& area a (Iarray.length a) <= 2_000_000_000_000}', '&& area a (Iarray.length a) <= 4_000_000_000_000}'),
 'accepts rain that is out of range': ('runoff_entry', 'if not (rain_ok rain) then { refused = 1; days = [] }\n  else if not (depth_ok', 'if not (depth_ok'),
 'does not check the areas': ('runoff_entry', 'else if not (Kernel.checked area 0 2_000_000_000_000 n) then { refused = 3; days = [] }\n', ''),
 'does not check the total area': ('runoff_entry', 'if w <= 0 || w > 2_000_000_000_000', 'if w <= 0'),
 'does not check the lengths': ('runoff_entry', '|| Iarray.length average <> n || ', '|| '),
 'refuses everything': ('runoff_entry', 'if not (rain_ok rain) then { refused = 1; days = [] }\n  else if not (depth_ok', 'if true then { refused = 1; days = [] }\n  else if not (depth_ok'),
 'refuses every watershed': ('runoff_entry', 'if n > 1_000_000 ||', 'if n >= 0 ||'),
 'refuses every lookup': ('runoff_entry', 'if cover < 0 || cover > 7', 'if cover < 9 || cover > 7'),
 'swaps soil and cover in the lookup': ('runoff_entry', '4 * cover + soil', '4 * soil + cover'),
 'takes the bin below': ('runoff_entry', 'else Int.Refined.div slope 50 in\n    let i', 'else Int.Refined.div slope 51 in\n    let i'),
 'swaps dry and wet in the lookup': ('runoff_entry', 'then { refused = 0; dry; average; wet }', 'then { refused = 0; dry = wet; average; wet = dry }'),
 'turns the choice for water round': ('runoff_entry', 'if water_runs_off then { refused = 0; dry = 0', 'if not water_runs_off then { refused = 0; dry = 0'),
 'claims that runoff is always below the rain': ('day', '{u : unit | 0 <= scs p s && scs p s <= p}', '{u : unit | 0 <= scs p s && scs p s < p}'),
}
FILES = ('arith', 'day', 'spec', 'laws', 'kernel', 'table', 'runoff_entry')
def run(item):
    name, (f, a, b) = item
    with tempfile.TemporaryDirectory() as t:
        t = pathlib.Path(t)
        for x in ('voxc', *(f'{x}.ml' for x in FILES)): shutil.copy(here/x, t)
        s = (t/f'{f}.ml').read_text(); assert s.count(a) == 1 or name == 'nothing changed', (name, s.count(a))
        (t/f'{f}.ml').write_text(s.replace(a, b, 1))
        env = dict(os.environ); env.setdefault('VOX', str(here/'../../.tools/vox/_install/bin/ocamlopt'))
        for x in FILES:
            r = subprocess.run([str(t/'voxc'), '-c', f'{x}.ml'], cwd=t, capture_output=True, text=True, env=env)
            if r.returncode: break
        return name, r.returncode, r.stdout + r.stderr
bad = 0
with concurrent.futures.ThreadPoolExecutor(4) as pool:
    for name, code, out in pool.map(run, B.items()):
        if name == 'nothing changed':
            if code: sys.exit('the unchanged files do not compile:\n' + out[:300])
            continue
        ok = code != 0 and 'could not be proved' in out; bad += not ok
        print('rejected ' if ok else 'ACCEPTED ' if not code else 'OTHER ERROR', name, '' if ok else out[:400])
print(len(B) - 1, 'changes,', bad, 'not rejected')
sys.exit(bad > 0)
