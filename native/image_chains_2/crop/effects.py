"""Changes each number of some questions alone, to many other values, and lists those that never lead to another answer: effects.py FOLDER
A proof cannot show that an input was forgotten in every statement; this can. A refusal is no other answer. The questions have one layout, and a number has an effect when it
has one in one of them, as each choice hides some others."""
import importlib.util, pathlib, random, sys, tempfile
here = pathlib.Path(__file__).resolve().parent; s = importlib.util.spec_from_file_location('crop_examples', here / 'examples.py'); e = importlib.util.module_from_spec(s); s.loader.exec_module(e)
def bases():
    """Questions with two sensors, three images, four images of MODIS, two centres and one class left out."""
    r = random.Random(4); pick = r.choice
    for i in range(60):
        time = lambda: (pick((0, 1, 2, 2)) * 16 + pick((0, 15))) * e.DAY + pick((0, e.DAY - 1)); line = lambda: (r.randrange(2), r.randint(1, 3), r.randint(-3, 3) if i % 3 else 0, r.randint(1, 3)); masked = lambda: e.sensor(masks=[pick((1, 2))], p=[line()], q=[line()], limits=(pick((-4, 2)), pick((40, 9)), pick((1, 2))))
        image = lambda: (time(), pick((1, 2)), (pick((0, 0, 4, 1)),), (r.randint(1, 60), pick((0, 1, 2))), (r.randint(1, 60), pick((0, 1, 2)))); far = lambda d: (pick((d * e.DAY, (d + 8) * e.DAY - 1, (d + 8) * e.DAY, (d - 8) * e.DAY)) if d else 0, r.randint(-9, 9), pick((0, 0, 1, 2, 3)))
        yield e.ask(B=pick((32, 40, 47)), cut=r.randrange(2), worst=r.randrange(2), fit=pick((0, 1, 2, 3)), below=pick((0, 1)), zero=r.randrange(2), a=e.MILLION, b=pick((1, 3)), mark=pick((0, 5, 6, 9)), reach=pick((15, 16, 31, 32)), none=r.randrange(2), least=pick((1, 2, 3)), sensors=[masked(), masked()],
            images=[image(), image(), image()] if i % 3 else [image(), image(), (time(), 1, (0,), (0, 0), (0, 0))], seen=[far(0), far(16), far(16), far(32)], centres=[(k, [(r.randint(-5, 9), pick((1, 2, 3))) for _ in range(3)]) for k in (pick((1, 2)), 2)], leave=[pick((1, 7, 8))])
# How many numbers a list has is another layout, and so is a sensor without limits.
S0 = 20; ONE = 16; IMAGES = S0 + 1 + 2 * ONE; MODIS = IMAGES + 1 + 3 * 8; CENTRES = MODIS + 1 + 4 * 3; LEAVE = CENTRES + 1 + 2 * 8
QUIET = {S0, *(S0 + 1 + ONE * i + j for i in range(2) for j in (0, 2, 7, 12)), IMAGES, *(IMAGES + 3 + 8 * i for i in range(3)), MODIS, CENTRES, CENTRES + 2, CENTRES + 10, LEAVE}
def changed(base):
    for i, v in enumerate(base):
        n = 0 if v is None else v
        for w in dict.fromkeys([n + 1, n - 1, n + 4, n - 4, *range(-1, 5), 2 * n, 9 * n, n // 2, n + 16 * e.DAY, n - 16 * e.DAY, n + 40, None]):
            if w != v: yield i, base[:i] + [w] + base[i + 1:]
def check(folder):
    other = set(); count = 0; long = set()
    with tempfile.TemporaryDirectory(prefix='chains-') as t:
        for base in bases():
            every = list(changed(base)); first, *rest = e.answers(folder, [base, *(q for _, q in every)], pathlib.Path(t)); count += 1; long.add(len(base))
            if first.split()[0] != '0': sys.exit(f'{first} for {base}')
            other |= {i for (i, _), a in zip(every, rest, strict=True) if a != first and a.split()[0] == '0'}
    if len(long) != 1: sys.exit(f'more than one layout: {long}')
    quiet = set(range(*long)) - other
    if quiet != QUIET: print(f'no effect on the answer, and not listed: {sorted(quiet - QUIET)}; listed, and with an effect: {sorted(QUIET - quiet)}')
    print(f'crop, effects: each number of {count} questions changed alone, {"as listed" if quiet == QUIET else "NOT as listed"}'); return quiet != QUIET
if __name__ == '__main__': sys.exit(check(sys.argv[1]))
