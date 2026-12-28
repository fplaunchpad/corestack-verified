"""Made-up inputs of reference/completions against the built program.

    python against_reference.py [SEED] [COUNT]

Turns COUNT made-up cases (default 300, seed 1) of each calculation into jobs for
native/build/completions/run, whose lines are described in job.ml, and compares every figure
and refusal. Prints each difference with the job and both answers, and ends with an error if
there is one. Some refused inputs cannot be written as a job; they are counted.
"""
import subprocess
import sys
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
RUN = HERE.parent / 'build/completions/run'
sys.path.insert(0, str(HERE.parent.parent / 'reference/completions'))
import completions as c                                                                # noqa: E402
import made_up                                                                         # noqa: E402

TIES = ('lowest', 'latest', 'none')


def even(rows):
    return all(len(r) == len(rows[0]) for r in rows)


def flat(rows):
    return [v for row in rows for v in row]


def sized(rows):
    return [len(rows), len(rows[0]) if rows else 0, *flat(rows)]


def listed(values):
    return [len(values), *values]


def uneven(rows, ground):
    """A job for maps with rows of any length: 106, 116, and 203 with the value 6 and width 1000."""
    job = ['uneven', *listed(ground), len(rows)] + [v for row in rows for v in listed(row)]
    parts = [made_up.answer(k, a) for k, a in ((106, (rows, ground)), (116, (rows, ground)), (203, (rows, 6, None, 1000)))]
    return job, ' | '.join(text(k, None, a) for k, a in zip((106, 116, 203), parts))


def job_of(kind, args):
    """The words of the job, or None when it cannot be written."""
    if kind in (106, 116):
        rows, ground = args
        if even(rows) and len(ground) == len(rows):
            size = sized(rows)
            return [{106: 'trees', 116: 'single'}[kind], *size[:2], *ground, *size[2:]]
    if kind == 58:
        maps, ground, season = args
        if all(map(even, maps)):
            return ['sown_of', len(maps), season, *listed(ground)] + [v for m in maps for v in sized(m)]
    if kind == 7:
        what, *rest = args
        if what == 'units':
            lands, season, soils, runs = rest
            return ['units', int(runs), season, *listed(lands), *listed(soils)]
        code, season, soil, runs = rest
        return ['label', int(runs), code, soil] if what == 'label' else ['land', int(runs), code, season, soil]
    if kind == 193:
        pixels, years, gap, ahead = args
        columns = [[p[0] for p in pixels], [p[1] for p in pixels]] + [[p[k][y] for p in pixels] for k in (2, 3) for y in range(3)]
        return ['density_of', *years, ahead, gap, len(pixels), *flat(columns)]
    if kind == 203:
        rows, value, no_data, width = args
        if even(rows):
            size = sized(rows)
            return ['target', *size[:2], value, int(no_data is not None), no_data or 0, width, *size[2:]]
    if kind == 222:
        feature, maps, ground, tie = args
        if feature == 'settlements' and all(map(even, maps)):
            return ['years', TIES.index(tie), len(maps), *listed(ground)] + [v for m in maps for v in sized(m)]
        if feature != 'settlements' and even(maps[0]) and len(ground) == len(maps[0]):
            size = sized(maps[0])
            return [feature, *size[:2], *ground, *size[2:]]
    if kind == 121:
        heights, zone, sizes, small, large, only_zone = args
        if even(heights) and even(zone):
            return ['index_of', int(only_zone), *small, *large, *listed([w for w, _ in sizes]),
                    *listed([h for _, h in sizes]), *sized(zone), *sized(heights)]
    return None


def text(kind, args, a):
    """The answer of the second program in the words of job.ml."""
    if isinstance(a, str):
        return a
    if kind in (106, 116):
        values = [a['cm2'], a['m2'], a['without data']]
    elif kind == 58:
        if 'reason' in a:
            return ' '.join(str(v) for v in a.values())
        maps, ground, season = args
        areas = [c.area_where(m, ground, lambda v: v in (8, 10, 11)) for m in maps]
        return f"percent {areas[season]} {sum(areas[:8])} {a['percent']} {a['class']}"
    elif kind == 7:
        values = a if isinstance(a, list) else [a]
    elif kind == 193:
        values = [a['threshold']] + [v for s in ('test', 'application') for m in ('fitted', 'predicted') for v in a[s][m]]
    elif kind == 121:
        values = flat(a[0]) + flat(a[1])
    else:
        values = flat(a)
    return ' '.join(map(str, values))


def short(t):
    return t if len(t) < 600 else t[:400] + f' ... ({len(t)} characters)'


def main():
    seed, count = [int(v) for v in sys.argv[1:3]] + [1, 300][len(sys.argv) - 1:]
    compared, refused, unwritten, wrong = Counter(), Counter(), Counter(), 0
    for kind in made_up.KINDS:
        jobs = []
        for _, i, args, a in made_up.cases(seed, count, (kind,)):
            job, expected = job_of(kind, args), text(kind, args, a)
            if job is None and kind in (106, 116, 203):
                rows, ground = args[:2] if kind != 203 else (args[0], [1] * len(args[0]))
                job, expected = uneven(rows, ground)
            if job is None:
                assert a == 'refused'
                unwritten[kind] += 1
                continue
            jobs.append((i, ' '.join(map(str, job)), expected))
            refused[kind] += a == 'refused'
        done = subprocess.run([RUN], input=''.join(j + '\n' for _, j, _ in jobs), capture_output=True, text=True)
        answers = done.stdout.split('\n')[:-1]
        if done.returncode or len(answers) != len(jobs):
            i, job, expected = jobs[min(len(answers), len(jobs) - 1)]
            print(f'{kind}, case {i}: the program stopped with {done.returncode}: {done.stderr.strip()}\n  job    {short(job)}\n  second {short(expected)}')
            wrong += 1
        for (i, job, expected), got in zip(jobs, answers):
            compared[kind] += 1
            if got.split() != expected.split():
                wrong += 1
                print(f'{kind}, case {i} differs\n  job     {short(job)}\n  proved  {short(got)}\n  second  {short(expected)}')
        print(f'{kind}: {compared[kind]} compared, {refused[kind]} of them refused, {unwritten[kind]} refused inputs that no job can say')
    print(f'seed {seed}: {sum(compared.values())} compared, {wrong} differences')
    sys.exit(wrong > 0)


if __name__ == '__main__':
    main()
