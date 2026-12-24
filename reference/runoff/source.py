"""Run CoRE Stack's own runoff formulas, taken from their source text."""
import ast, math, re, subprocess, warnings
import numpy as np

REV = 'd5cdc25d74709680d4616a6344f4fd75a90a5520'

def text(repo, path):
    return subprocess.run(['git', '-C', repo, 'show', f'{REV}:{path}'], capture_output=True, text=True, check=True).stdout

def gee_expressions(repo):
    """Every literal passed to .expression() in run_off.py, keyed by role."""
    found = []
    for node in ast.walk(ast.parse(text(repo, 'computing/mws/run_off.py'))):
        if isinstance(node, ast.Call) and getattr(node.func, 'attr', '') == 'expression' and node.args:
            parts = []
            def join(e):
                if isinstance(e, ast.BinOp): join(e.left); join(e.right)
                else: parts.append(e.value)
            join(node.args[0]); found.append(''.join(parts))
    def one(mark):
        hits = {e for e in found if mark in e}
        assert len(hits) == 1, (mark, hits)
        return hits.pop()
    return dict(soil="".join(one("b('b1') == 14")), CN2=one("b('soil') == 1"), CN3=one('0.00673'), p2=one('13.86'),
                CN2a=one('p1*p2'), CN1a=one('0.058'), CN3a=one('0.13*'), sr1=one('/CN1a)'), sr2=one('/CN2a)'),
                sr3=one('/CN3a)'), m=one('sqrt('), runoff=one('P+0.2*sr1'))

def compile_ee(e):
    """Translate an Earth Engine expression to Python. Division by zero gives 0."""
    e = re.sub(r"b\('(\w+)'\)", r'\1', e)
    def conv(s):
        depth, q = 0, -1
        for i, c in enumerate(s):
            depth += (c == '(')-(c == ')')
            if c == '?' and depth == 0: q = i; break
        if q < 0: return s
        depth = nest = 0
        for i in range(q+1, len(s)):
            c = s[i]; depth += (c == '(')-(c == ')')
            if depth == 0 and c == '?': nest += 1
            if depth == 0 and c == ':':
                if nest == 0: return f'(({conv(s[q+1:i])}) if ({s[:q]}) else ({conv(s[i+1:])}))'
                nest -= 1
        raise ValueError(s)
    tree = ast.parse(conv(e).replace(')and(', ') and (').strip(), mode='eval')
    class Div(ast.NodeTransformer):
        def visit_BinOp(self, n):
            self.generic_visit(n)
            return ast.Call(ast.Name('div', ast.Load()), [n.left, n.right], []) if isinstance(n.op, ast.Div) else n
    code = compile(ast.fix_missing_locations(Div().visit(tree)), 'ee', 'eval')
    env = {'div': lambda a, b: a/b if b else 0.0, 'sqrt': lambda v: math.sqrt(v) if v >= 0 else math.nan}
    return lambda **kw: float(eval(code, env, kw))

def gpu_function(repo):
    """calculate_runoff_cupy as written, with NumPy in place of CuPy."""
    tree = ast.parse(text(repo, 'computing/hydrology_gpu/algorithms/runoff.py'))
    fn, = [n for n in ast.walk(tree) if isinstance(n, ast.FunctionDef) and n.name == 'calculate_runoff_cupy']
    fn.decorator_list = []
    env = {'cp': np, 'warnings': warnings}
    exec(compile(ast.Module([fn], []), 'gpu', 'exec'), env)
    return env['calculate_runoff_cupy']

def gee_local(ex):
    f, m = compile_ee(ex['runoff']), compile_ee(ex['m'])
    def run(P, P5, s1, s2, s3):
        return f(P=P, P5=P5, sr1=s1, sr2=s2, sr3=s3, m1=m(sr=s1, p=P5), m2=m(sr=s2, p=P5), m3=m(sr=s3, p=P5))
    return run

def chain_local(ex):
    """Curve number and slope to the three retentions."""
    c = {k: compile_ee(v) for k, v in ex.items()}
    def run(soil, lulc, slope):
        cn2 = c['CN2'](soil=soil, lulc=lulc); cn3 = c['CN3'](CN2=cn2)
        cn2a = c['CN2a'](p1=(cn3-cn2)/3, p2=c['p2'](slope=slope), CN2=cn2)
        return (c['sr1'](CN1a=c['CN1a'](CN2a=cn2a)), c['sr2'](CN2a=cn2a), c['sr3'](CN3a=c['CN3a'](CN2a=cn2a)))
    return run
