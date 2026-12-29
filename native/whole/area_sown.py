"""The area sown in kharif and the usual area, written from the words of ../source/AREA_SOWN.md and not from the Vox code.
The tests of whole/ and of the folders of source/ use it. Run by itself it works out the examples of those words."""
import pathlib, re

KHARIF = {8, 10, 11}
CLASSES = set(range(1, 14))

def seasons(maps, area):
    """[maps] has for each year from 2017 the values of the pixels of the watershed: place to value. [area] gives the area of a
    place. For each year: the area sown and the usual area, both 8 times, the area of the common land, and that of all land."""
    known = [{p for p, v in m.items() if v in CLASSES} for m in maps]; crop = [{p for p, v in m.items() if v in KHARIF} for m in maps]
    eight = set.intersection(*known[:8]) if len(maps) >= 8 else set(); size = lambda places: sum(map(area, places)); out = []
    for m, has_data, sown in zip(maps, known, crop):
        common = eight & has_data; compared = size(common)
        out.append([8 * size(common & sown), sum(size(common & c) for c in crop[:8]), compared, size(m)] if compared else [-1, -1, 0, size(m)])
    return out

def examples(answer=seasons, path=pathlib.Path(__file__).resolve().parents[1]/'source/AREA_SOWN.md'):
    """The tables of the words: a row for each pixel with its values in 2017 to 2026, and a line with the figures of some seasons.
    [answer] works them out as [seasons] does: a built program, in the tests. Its other seasons are compared with [seasons]."""
    wrong = done = 0
    for text in re.split(r'\n### ', path.read_text())[1:]:
        rows = [[c.strip() for c in l.strip('|').split('|')] for l in text.split('\n') if re.match(r'\| [A-Z] \|', l)]
        maps = [{r[0]: int(r[2 + j]) if r[2 + j] != '-' else 0 for r in rows} for j in range(len(rows[0]) - 2)]
        size = {r[0]: int(r[1]) for r in rows}; got = answer(maps, size.get)
        if got != seasons(maps, size.get): wrong += 1; print('WRONG', text.split('\n')[0], got)
        for year, *want in re.findall(r'(?m)^\| (20\d\d) \| (\S+) \| (\S+) \| (\d+) \| (\d+) \|', text):
            sown, usual, common, land = got[int(year) - 2017]; done += 1
            mine = ['missing' if sown < 0 else f'{sown / 8:g}', 'missing' if usual < 0 else f'{usual / 8:g}', str(common), str(land)]
            if mine != list(want): wrong += 1; print('WRONG', text.split('\n')[0], year, mine, want)
    assert done > 9; print(f'{done} seasons of the examples, {wrong} differ'); return wrong

if __name__ == '__main__': raise SystemExit(examples() > 0)
