"""Deliberate mistakes. Each has to be rejected, and the output says by what: by Vox in a file of the
code, by Vox in a law, or by a worked example of `edges.ml`, which is a test and no proof.

C: in the code alone. B: the same mistake in the definition and in the code, which then agree, so
only a law or an example can find it. D: in the definition alone. Needs `build.sh` first."""
import pathlib, shutil, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
here = pathlib.Path(__file__).resolve().parent; built = here.parent/'build/villages'
OWN = 'keyed tables figures results columns bounds people carry works water whole totals people_laws works_laws again people_meaning works_meaning water_meaning status_meaning witness'.split()
LAWS = {'bounds', *OWN[OWN.index('totals'):]}
OTHER = 'vox_sequence vox_int_sequence vox_iarray borrow_iarray values rounding shares best fill'.split()
F, C = 'figures', 'carry'
CHANGES = {
 # code alone
 'C adds every line twice': [('keyed', 'let r = v + get values i in', 'let r = v + get values i + get values i in')],
 'C takes the larger name of equal scores': [('keyed', 'then get names i < get names b else', 'then get names i > get names b else')],
 'C skips the last line of a table': [('keyed', '  if i = n then a\n', '  if i >= n - 1 then a\n')],
 'C lets a missing score win': [('keyed', 'let r = if 0 <= x && (b < 0', 'let r = if (b < 0')],
 'C does not ask for a village with too many people': [('people', '    Fill.every (small_after a) t.villages 0 m\n', '    true\n')],
 'C does not add up the overlaps of a village': [('people', '\n  && Fill.every ((fits_after a) t.a.slack) t.villages 0 m\n', '\n')],
 'C forgets the slack': [('people', '\n  && Fill.every ((fits_after a) t.a.slack) t', '\n  && Fill.every ((fits_after a) 0) t')],
 'C takes a village with a gap for one without rows': [('people', 'if l = 0 || 0 < g then -1 else s', 'if l = 0 then -1 else s')],
 'C divides by the area alone': [(C, 'floor x p (if area < all then all else area)', 'floor x p area')],
 'C takes people of all watersheds for the home': [(C, 'if h = w then x else 0', 'x')],
 'C gives 0 people to a watershed without known villages': [(C, 'if j = 0 then folk (-1) (-1) (-1) (-1) else folk x0', 'if j = 0 then folk 0 0 0 0 else folk x0')],
 'C swaps open and double': [(C, 'opened = (if covered < area then area - covered else 0)', 'opened = (if area < covered then covered - area else 0)')],
 'C reads the watershed for the village of the largest overlap': [(C, 'if i < 0 then 0 else overlap_village t i in', 'if i < 0 then 0 else overlap_watershed t i in')],
 'C leaves the last year out': [('works', 'else if y < t.a.first_year || t.a.last_year < y then 1', 'else if y < t.a.first_year || t.a.last_year <= y then 1')],
 'C counts an unknown category as 7 always': [('works', '(if c = 0 && t.a.unknown = 1 then 7 else c)', '(if c = 0 then 7 else c)')],
 'C counts a work in each village always': [('works', 'if t.a.shared = 1 || two = low then two else 0', 'two')],
 'C has 7 numbers for a year': [('works', '800 * region + 8 * (work_year', '800 * region + 7 * (work_year')],
 'C has no watershed without works among the low ones': [('works', 'else if r.total < least then 1 else 0', 'else if r.total < least && r.total > 0 then 1 else 0')],
 'C gives the first body of several to a point without area': [('water', 'if a = -1 && t.a.noarea = 1 && c <> 1 then 0', 'if a = -1 && t.a.noarea = 1 && c < 1 then 0')],
 'C keeps the first point always': [('water', 'if t.a.keep = 1 then 0 else from_area', 'if t.a.keep <= 1 then 0 else from_area')],
 'C names a point from 0': [('water', '    let v = l + 1 in', '    let v = l in')],
 'C checks the overlaps before the rows': [('whole', 'else if not (People.rows_are_right t p.numbers) then refuse 4', 'else if not (People.overlaps_are_right t (People.overlapped_of t p.numbers)) then refuse 5\n  else if not (People.rows_are_right t p.numbers) then refuse 4')],
 'C accepts what the census check refuses': [('whole', 'else if not (census_right t) then refuse 8\n', '')],
 'C gives the villages for the watersheds': [('whole', 'Works.regions_of t p.numbers Figures.Watersheds p.regions (Works.slots_of t p.numbers Figures.Watersheds lows fates)', 'Works.regions_of t p.numbers Figures.Villages p.regions (Works.slots_of t p.numbers Figures.Villages lows fates)')],
 'C adds the same cell for ever': [('works', 'add_all cells n (i + 1) (s + get cells i) end', 'add_all cells n i s end')],
 # definition alone
 'D lets a refusal have any number': [('results', 'Refused s -> s = status t && s <> 0', 'Refused s -> s <> 0')],
 'D lets a refusal come for accepted tables': [('results', 'Refused s -> s = status t && s <> 0', 'Refused s -> s = status t || s = 9')],
 'D says nothing about the length of the points': [('results', 'Iarray.length r.points = Iarray.length t.points && Fill.every (is_choice t) r.points', 'Fill.every (is_choice t) r.points')],
 'D says nothing about the length of low': [('results', '  && Iarray.length r.low = Iarray.length t.watersheds\n', '')],
 'D has low without a link to the works': [('results', '| Some r -> v = (if r.total = -1 then -1 else if r.total < least then 1 else 0)', '| Some r -> v = -1 || v = (if r.total < least then 1 else 0)')],
 'D counts the first year as another year': [(F, 'if work_year t i < t.a.first_year ||', 'if work_year t i <= t.a.first_year ||')],
 'D takes the smallest overlap for the home': [(F, 'Keyed.best true (overlap_village t) (overlap_area t) (overlap_watershed t)', 'Keyed.best false (overlap_village t) (overlap_area t) (overlap_watershed t)')],
 # the same mistake in both
 'B carries the people twice where the area decides': [(F, 'then floor (100 * count t c village) area', 'then floor (200 * count t c village) area'), (C, 'floor x p (if area', 'floor (2 * x) p (if area')],
 'B divides by the area of the village alone': [(F, 'let[@def] larger (a : int) (b : int) = if a < b then b else a', 'let[@def] larger (a : int) (b : int) = a'), (C, 'if area < all then all else area', 'area')],
 'B gives a whole village to each watershed with carry 2': [(F, 'else if home t village = watershed then 100', 'else if home t village >= 0 then 100'), (C, 'if h = w then x else 0', 'if h >= 0 then x else 0')],
 'B has the rest without what was given': [(F, '100 * count t 0 village - given t village', '100 * count t 0 village'), (C, 'else 100 * x0 - g)', 'else 100 * x0)')],
 'B carries persons and not hundredths with carry 2': [(F, 'if home t village = watershed then 100 * count', 'if home t village = watershed then count'), (C, 'if h = w then x else 0', 'if h = w then count_in t r c k else 0')],
 'B adds the counted works to the outside ones': [(F, '  else if not (placed t s i) then 3\n  else 4', '  else 3'), ('works', 'then 4 else 3 in', 'then 3 else 3 in')],
 'B loses the undated works': [(F, 'if work_year t i = -1 then 0\n', 'if work_year t i = -1 then 5\n'), ('works', 'if y = -1 then 0\n', 'if y = -1 then 5\n')],
 'B counts works outside as counted': [(F, '  else if not (placed t s i) then 3\n', ''), ('works', 'then 4 else 3 in', 'then 4 else 4 in')],
 'B counts the works of all villages with shared 0': [(F, 'if t.a.shared = 1 || pair_two t.work_villages l = lowest', 'if t.a.shared <= 1 || pair_two t.work_villages l = lowest'), ('works', 'if t.a.shared = 1 || two = low then', 'if t.a.shared <= 1 || two = low then')],
 'B accepts overlaps in any order': [('tables', '  && (i = 0 || before (overlap_watershed t (i - 1)) (overlap_village t (i - 1)) o.o_watershed o.o_village)', '')],
 'B accepts any sum of the overlaps': [('tables', 'overlapped t (i + 1) <= area + t.a.slack', 'overlapped t (i + 1) <= area + t.a.slack || true'), ('people', 'item a (i + 1) <= area + slack', 'item a (i + 1) <= area + slack || true')],
 'B accepts more literate than people': [('tables', 'at_most r.r_literate r.r_people && ', '')],
 'B accepts SC and ST above the people': [('tables', '\n  && (r.r_people = -1 || r.r_sc = -1 || r.r_st = -1 || r.r_sc + r.r_st <= r.r_people)', '')],
 'B takes the last of equal overlaps': [('keyed', 'then name i < name b else', 'then name i > name b else'), ('keyed', 'then get names i < get names b else', 'then get names i > get names b else')],
 'B takes the row with the fewest people': [(F, 'Keyed.best true (row_village t)', 'Keyed.best false (row_village t)'), ('people', 'Keyed.bests_as (is_fullest t) true', 'Keyed.bests_as (is_fullest t) false'), ('people', 'Keyed.same_best true (item keys) (item scores) (item names) (row_village', 'Keyed.same_best false (item keys) (item scores) (item names) (row_village'), ('bounds', 'fullest_def t v; Keyed.best_range true', 'fullest_def t v; Keyed.best_range false')],
 'B leaves out the metres of the depth': [(F, 'floor p.capacity (unit * 1_000) p.depth', 'floor p.capacity unit p.depth', 2)],
 'B takes a share of all people with gaps as known': [(F, 'if Keyed.sum (overlap_watershed t) (joins t) watershed (Iarray.length t.overlaps) = 0 then -1', 'if 0 < gaps t watershed then -1'), (C, 'if j = 0 then folk (-1)', 'if 0 < gaps then folk (-1)')],
 'B calls a watershed with the least number low': [('results', 'else if r.total < least then 1', 'else if r.total <= least then 1'), ('works', 'else if r.total < least then 1', 'else if r.total <= least then 1')],
 'B gives a point without area to the smallest body': [(F, '<> 1 then 0\n', '= 0 then 0\n'), ('water', 'c <> 1 then 0', 'c = 0 then 0')],
 'B has one year too few': [('results', 't.a.last_year - t.a.first_year + 1\n', 't.a.last_year - t.a.first_year\n'), ('works', 'let width = 8 * (t.a.last_year - t.a.first_year + 1) in', 'let width = 8 * (t.a.last_year - t.a.first_year) in'), ('works', 'let years = t.a.last_year - t.a.first_year + 1 in', 'let years = t.a.last_year - t.a.first_year in')],
 'B takes no area for the closest one': [(F, 'then 4_000_000_000_000_000_000 else apart', 'then 0 else apart'), ('water', 'then 4_000_000_000_000_000_000 else if', 'then 0 else if')],
 'B refuses every slack': [('tables', 'within 0 1_000_000 a.slack', 'within 0 (-1) a.slack')],
 'B refuses a work without a watershed': [('tables', 'within 0 watersheds w.w_watershed', 'within 1 watersheds w.w_watershed')],
 'B refuses a village without people': [('tables', 'missing_or 0 10_000_000 r.r_people', 'missing_or 1 10_000_000 r.r_people')],
 'B gives the works the status of the bodies': [('tables', 'not (works_right t) then 6', 'not (works_right t) then 7'), ('whole', 'then refuse 6', 'then refuse 7')],
 'B calls no watershed low': [('results', 'else if r.total < least then 1', 'else if r.total < least then 0'), ('works', 'else if r.total < least then 1', 'else if r.total < least then 0')],
 'B has no gaps': [(F, 'if takes_part t (overlap_village t i) then 0 else 1', 'if takes_part t (overlap_village t i) then 0 else 0'), (C, 'if takes t r (overlap_village t i) then 0 else 1', 'if takes t r (overlap_village t i) then 0 else 0')],
 'B counts an unknown category as 7 always': [(F, 'if work_category t i = 0 && t.a.unknown = 1 then 7', 'if work_category t i = 0 then 7'), ('works', '(if c = 0 && t.a.unknown = 1 then 7 else c)', '(if c = 0 then 7 else c)')],
 'B keeps the first point always': [(F, 'if t.a.keep = 1 then 0 else difference', 'if t.a.keep <= 1 then 0 else difference'), ('water', 'if t.a.keep = 1 then 0 else from_area', 'if t.a.keep <= 1 then 0 else from_area')],
 'B gives a point the body with the largest difference': [(F, 'Keyed.best false (pair_one t.near)', 'Keyed.best true (pair_one t.near)'), ('water', 'Keyed.bests false ones differences', 'Keyed.bests true ones differences'), ('water', 'Keyed.is_best false) ones', 'Keyed.is_best true) ones'), ('water', 'Keyed.is_best_def false ones', 'Keyed.is_best_def true ones'), ('water', 'Keyed.same_best false (item ones)', 'Keyed.same_best true (item ones)')],
 'B has SC alone as SC and ST': [(F, 'else count t 2 village + count t 3 village', 'else count t 2 village'), (C, 'then -1 else x2 + x3)', 'then -1 else x2)')],
 'B has no open area': [('results', 'w.opened = above (item t.watersheds i) (covered t (i + 1))', 'w.opened = 0'), (C, 'opened = (if covered < area then area - covered else 0)', 'opened = 0')],
 'B rounds shares to the nearest': [(F, 'Shares.is_share Rounding.Down', 'Shares.is_share Rounding.Nearest'), (C, 'Shares.share_of Rounding.Down', 'Shares.share_of Rounding.Nearest')],
}

def run(args, cwd): return subprocess.run(args, cwd=cwd, capture_output=True, text=True, stdin=subprocess.DEVNULL)

def one(item):
    name, changes = item
    with tempfile.TemporaryDirectory() as t:
        t = pathlib.Path(t)
        for f in built.iterdir():
            if f.suffix in ('.cmi', '.cmx', '.o') and f.stem in OTHER + OWN: shutil.copy(f, t)
        for m in OWN + ['edges']: shutil.copy(here/f'{m}.ml', t)
        first = len(OWN)
        for part, a, b, *times in changes:
            p = t/f'{part}.ml'; s = p.read_text(); want = times[0] if times else 1
            assert s.count(a) == want, f'{name}: the text to change is there {s.count(a)} times in {part}'
            p.write_text(s.replace(a, b)); first = min(first, OWN.index(part))
        voxc = str(here.parent/'areas/voxc')
        for m in OWN[first:]:
            r = run(['perl', '-e', 'alarm 200; exec @ARGV', voxc, '-c', m + '.ml'], t); text = r.stdout + r.stderr
            if r.returncode:
                proof = 'could not be proved' in text or 'timed out' in text or r.returncode < 0
                return name, ('Vox, a law in ' if m in LAWS else 'Vox, ') + m + ('' if 'could not' in text else ' (no answer in time)') if proof else None, text
        r = run([voxc] + [m + '.cmx' for m in OTHER + OWN] + ['edges.ml', '-o', 'edges'], t)
        if r.returncode: return name, None, r.stdout + r.stderr
        r = run(['./edges'], t)
        return name, 'an example: ' + r.stdout.split('\n')[0][:90] if r.returncode else '', r.stdout + r.stderr

if __name__ == '__main__':
    wanted = {n: c for n, c in CHANGES.items() if not sys.argv[1:] or any(a in n for a in sys.argv[1:])}
    name, by, text = one(('nothing changed', []))
    if by != '': sys.exit('the unchanged files are rejected:\n' + text[:600])
    print('accepted: nothing changed'); bad = 0
    with ThreadPoolExecutor(2) as pool:
        for name, by, text in pool.map(one, wanted.items()):
            bad += not by
            print(f'{name}: {by}' if by else f'ACCEPTED {name}' if by == '' else f'OTHER ERROR {name}: {text[:500]}', flush=True)
    print(f'{len(wanted) - bad} of {len(wanted)} rejected'); sys.exit(bad > 0)
