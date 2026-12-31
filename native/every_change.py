#!/usr/bin/env python3
"""Changes model.py of a folder in every small way, one at a time, and lists the changes that no answer worked out by hand finds.

    every_change.py FOLDER [FUNCTION,...]          FOLDER is below native, as shape_chains. With names only changes in these functions of model.py are made

A mistake that is made alike in all texts of a folder and in its model.py shows only in an answer by hand. So each line of the list is an answer that is missing, or a
change that alters nothing, or one that only an input finds that is too long for this. Which of the three it is has to be seen by reading.
It cannot show a mistake that ADDS a condition: that only the first 64 images count, that one known value of eleven is too few, that two images of one time are one. No change
of a sign that is there makes it. So examples.py needs more than an empty list from here: for each list that repeats an answer by hand with many in it, where the last one
decides, and for each "at least one" an answer with one known of many. The second review of image_chains found ten such mistakes that no answer by hand showed.
The changes: each comparison with its end or without it, + and -, * and +, / and //, % and //, ** and *, min and max, any and all, and with or, is with is not; an operation gives one of its sides alone; one condition of
several is left out; a not or a minus is left out; each whole number one more and one less; each of the two values of an if at all times.
Never changed: a number that stands in a text, as those of decimal.Decimal, a number with a point, a name, the order of two arguments, a list, and what is left out of the rule.
A change that raises an error counts as found. So does one that takes more than ten times the processor time of the unchanged model.py, and at least 4 s, or
more than 2 GB of memory: the last line says how many these are, as nothing is known of their answers. Each change has a process of its own, which the system ends at a limit. Files are not changed. POOL is how many run at once, 2 without it.

The answers by hand: examples.py has by_hand(), whose items end with a question and its answer, and model.py a function with the name of the folder. A folder that is made
otherwise has a line in HAND. It ends with 1 when model.py itself does not give an answer by hand, and with 0 otherwise, also when changes are listed."""
import ast, copy, math, multiprocessing, os, pathlib, resource, sys, time
native = pathlib.Path(__file__).resolve().parent

# {1 The answers by hand}  Each is the name of a function of model.py, a question and its answer.
def by_hand(examples, model, folder): return [(folder, q, a) for *_, q, a in examples.by_hand()]
def marked(functions, parts, longest):
    """For an examples.py that takes some answers from [functions] of model.py: these give a mark while [parts] make their list, and what holds the mark is left out.
    So are questions of [longest] numbers or more, and answers that model.py leaves open."""
    def hand(examples, model, folder):
        mark = object(); keep = {f: getattr(model, f) for f in functions}
        for f in functions: setattr(model, f, lambda q: [mark])
        examples.asked.clear()
        for p in parts: getattr(examples, p)()
        for f, g in keep.items(): setattr(model, f, g)
        l = [(f, q, a) for f, *_, q, a in examples.asked if mark not in a and len(q) < longest]
        return [(f, q, a) for f, q, a in l if model.OPEN not in keep[f](q)]
    return hand
HAND = {'image_chains': marked(('values', 'cells', 'dates'), ('words', 'hand_overs', 'each_step', 'ends_values', 'ends_kernel', 'ends_cells', 'ends_dates', 'refusals', 'many_and_few'), 3000),
        'image_places': lambda examples, model, folder: by_hand(examples, model, 'pet'),
        'image_places/day': lambda examples, model, folder: by_hand(examples, model, 'day'),
        'image_places/month_et': lambda examples, model, folder: by_hand(examples, model, 'et'),
        'image_chains_2': lambda examples, model, folder: by_hand(examples, model, 'month'),
        'image_chains_2/crop': lambda examples, model, folder: by_hand(examples, model, 'crop')}

# {1 The changes}
OTHER = {ast.Lt: ast.LtE, ast.LtE: ast.Lt, ast.Gt: ast.GtE, ast.GtE: ast.Gt, ast.Eq: ast.NotEq, ast.NotEq: ast.Eq, ast.Add: ast.Sub, ast.Sub: ast.Add, ast.Mult: ast.Add, ast.And: ast.Or, ast.Or: ast.And, ast.Is: ast.IsNot, ast.IsNot: ast.Is,
         ast.Div: ast.FloorDiv, ast.FloorDiv: ast.Div, ast.Mod: ast.FloorDiv, ast.Pow: ast.Mult}
NAMES = {'min': 'max', 'max': 'min', 'any': 'all', 'all': 'any'}
def changes(n):
    """What can stand in the place of the piece [n]."""
    out = []; anew = lambda: copy.deepcopy(n)
    if isinstance(n, ast.Compare):
        for i, o in enumerate(n.ops):
            if type(o) in OTHER: c = anew(); c.ops[i] = OTHER[type(o)](); out.append(c)
    if isinstance(n, (ast.BinOp, ast.BoolOp)) and type(n.op) in OTHER: c = anew(); c.op = OTHER[type(n.op)](); out.append(c)
    if isinstance(n, ast.BinOp): out += [n.left, n.right]
    if isinstance(n, ast.BoolOp):
        for i in range(len(n.values)): c = anew(); del c.values[i]; out.append(c if len(c.values) > 1 else c.values[0])
    if isinstance(n, ast.UnaryOp) and isinstance(n.op, (ast.Not, ast.USub)): out.append(n.operand)
    if isinstance(n, ast.Constant) and type(n.value) is int: out += [ast.Constant(n.value + d) for d in (1, -1)]
    if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id in NAMES: c = anew(); c.func.id = NAMES[n.func.id]; out.append(c)
    if isinstance(n, ast.IfExp): out += [n.body, n.orelse]
    return out
class Pieces(ast.NodeTransformer):
    """Goes through all pieces in one order, and puts [new] in the place of number [at]."""
    def __init__(self, at=-1, new=None): self.at, self.new, self.all = at, new, []
    def visit(self, n):
        self.all.append(n)
        return ast.copy_location(copy.deepcopy(self.new), n) if len(self.all) - 1 == self.at else self.generic_visit(n)
def tried(job):
    """1 when some answer by hand is another one with this change, 2 when it takes too much memory, 0 otherwise."""
    tree = Pieces(*job).visit(copy.deepcopy(TREE)); ast.fix_missing_locations(tree); names = {'__name__': 'model', '__file__': str(native / folder / 'model.py')}
    try: exec(compile(tree, 'model', 'exec'), names); return int(any(names[f](q) != a for f, q, a in ANSWERS))
    except MemoryError: return 2
    except Exception: return 1
def found(job):
    """As [tried], in a process of its own, and 2 when the system ends it."""
    child = os.fork()
    if child == 0:
        code = 2
        try:
            resource.setrlimit(resource.RLIMIT_CPU, (math.ceil(LIMIT), math.ceil(LIMIT) + 1))
            try: resource.setrlimit(resource.RLIMIT_AS, (2 << 30, 2 << 30))
            except (ValueError, OSError): pass  # macOS has no such limit
            code = tried(job)
        finally: os._exit(code)
    code = os.waitstatus_to_exitcode(os.waitpid(child, 0)[1]); return code if code in (0, 1) else 2
if __name__ == '__main__':
    if len(sys.argv) not in (2, 3): sys.exit(__doc__)
    folder = sys.argv[1]; only = set(sys.argv[2].split(',')) if len(sys.argv) > 2 else None; sys.dont_write_bytecode = True; sys.path.insert(0, str(native / folder)); import examples, model
    TREE = ast.parse((native / folder / 'model.py').read_text()); ANSWERS = HAND.get(folder, by_hand)(examples, model, folder); start = time.time()
    wrong = [q for f, q, a in ANSWERS if getattr(model, f)(q) != a]
    if wrong or not ANSWERS: sys.exit(f'{len(wrong)} of {len(ANSWERS)} answers by hand are not those of model.py: {str(wrong[:1])[:200]}')
    before = time.process_time(); same = tried((-1, None)); LIMIT = max(4, 10 * (time.process_time() - before))
    if same: sys.exit('the unchanged model.py does not pass')
    walk = Pieces(); walk.visit(copy.deepcopy(TREE)); functions = [f for f in ast.walk(TREE) if isinstance(f, ast.FunctionDef)]
    if only and only - {f.name for f in functions}: sys.exit(f'no such function: {only - {f.name for f in functions}}')
    jobs = [(i, c) for i, n in enumerate(walk.all) if hasattr(n, 'lineno') and (not only or any(f.name in only and f.lineno <= n.lineno <= f.end_lineno for f in functions)) for c in changes(n)]
    with multiprocessing.get_context('fork').Pool(int(os.environ.get('POOL', '2'))) as pool: seen = pool.map(found, jobs, chunksize=8)
    for (i, c), s in zip(jobs, seen):
        if not s: print(f'line {walk.all[i].lineno}: {ast.unparse(walk.all[i])[:110]}  ->  {ast.unparse(c)[:110]}')
    print(f'{len(jobs)} changes, {seen.count(0)} not found by {len(ANSWERS)} answers, {seen.count(2)} over {LIMIT:.0f} s or 2 GB, {time.time() - start:.0f} s')
