"""The accepted changes again on the fixed files. Where the fix changed the text, the same mistake in its new place."""
import changes, pathlib, sys
from concurrent.futures import ThreadPoolExecutor
def new(n, k, where, *p): changes.C[n] = (k, where, p)
new(16, 'code', 'end: asks for no number', ('output.ml', 'match rest (Iarray.length i.id) i.days with', 'match rest 0 i.days with'))
new(17, 'code', 'run_file turns each row round', ('output.ml', 'let v = get file (from + x) in', 'let v = get file (from + k - 1 - x) in'))
new(22, 'both', 'a file that goes on is not noticed', ('output.ml', ' && (match a with Figures _ -> (over (pixels i)) i.days None | _ -> true)', ''),
 ('output.ml', '''    match a with
    | Figures f ->
      (match rest (Iarray.length i.id) i.days with
       | None -> ghost_ (is_outcome_def gives over w (For_run (i, a))); For_run (i, a)
       | Some row -> let x = { of_input = i; row = ghost_ row } in ghost_ (is_outcome_def gives over w (Too_long x)); Too_long x)
    | _ -> ghost_ (is_outcome_def gives over w (For_run (i, a))); For_run (i, a)''', '    ghost_ (is_outcome_def gives over w (For_run (i, a))); For_run (i, a)'))
new(23, 'both', 'every accepted file is said to go on', ('output.ml', ' && Accept.accepted x.of_input && (over (pixels x.of_input)) x.of_input.days (Some x.row)', ' && Accept.accepted x.of_input'),
 ('output.ml', '| None -> ghost_ (is_outcome_def gives over w (For_run (i, a))); For_run (i, a)\n', '| None -> let x = { of_input = i; row = ghost_ none } in ghost_ (is_outcome_def gives over w (Too_long x)); Too_long x\n'))
which = [15, 16, 17, 18, 21, 22, 23, 24, 25, 26]
work = pathlib.Path('work_fixed'); work.mkdir(exist_ok=True)
with ThreadPoolExecutor(2) as pool:
    for n, e in zip(which, pool.map(lambda n: changes.make('fix/native', n, work.resolve()), which)):
        print(n, changes.C[n][1], '->', 'COMPILES' if not e else 'rejected: ' + ' '.join(e.split())[:230], flush=True)
