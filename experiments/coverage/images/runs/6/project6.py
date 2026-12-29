"""The project's own code for entries 57, 62, 152 and 198, with stand-ins for what is not installed or not wanted."""
import ast, pathlib, sys, types
sys.dont_write_bytecode = True
HERE = pathlib.Path(__file__).resolve().parent
import numpy as np, scipy.linalg
CODE = HERE.parents[4] / '.tools/core-stack-backend'


class Linear:
    """LinearRegression of scikit-learn for a dense matrix: means off, then scipy.linalg.lstsq"""
    def fit(self, x, y):
        x = np.asarray(x, float); y = np.asarray(y, float); mx, my = x.mean(0), y.mean(0)
        c = scipy.linalg.lstsq(x - mx, y - my)[0]; self.coef_ = c.T; self.intercept_ = my - mx @ c; return self
    def predict(self, x): return np.asarray(x, float) @ self.coef_.T + self.intercept_


class Powers:
    def __init__(self, degree): self.degree = degree
    def fit_transform(self, x): return np.asarray(x, float)**np.arange(self.degree + 1)


def functions(path, names, where):
    """functions, also inside a function or a class, by their names, run in `where`"""
    tree = ast.parse((CODE / path).read_text()); found = {n.name: n for n in ast.walk(tree) if isinstance(n, ast.FunctionDef) and n.name in names}
    for k in names: exec(compile(ast.Module([found[k]], []), path, 'exec'), where)
    return where


def checkdams():
    for k, v in (('sklearn', {}), ('sklearn.linear_model', {'LinearRegression': Linear}), ('sklearn.preprocessing', {'PolynomialFeatures': Powers})): m = types.ModuleType(k); m.__dict__.update(v); sys.modules[k] = m
    return types.SimpleNamespace(**functions('gee_computing/utils.py', ['calculate_slopes_with_smoothing', 'classify_checkdams', 'classify_checkdams_updated'], {}))
