"""Print the table of the durability test from results.csv and cost.csv."""
import csv, pathlib
from statistics import mean, median
here = pathlib.Path(__file__).parent
R, C = (list(csv.DictReader(open(here/f))) for f in ('results.csv', 'cost.csv'))
print('| | ' + ' | '.join(KINDS := ('tests', 'reference', 'lean')) + ' |\n|---|---|---|---|')
def line(name, f): print(f'| {name} | ' + ' | '.join(f([r for r in R if r['guard'][:-1] == k], [c for c in C if c['guard'][:-1] == k]) for k in KINDS) + ' |')
def stopped(*kinds, scored=('yes',)):
    def f(r, c):
        r = [x for x in r if x['kind'] in kinds and x['scored'] in scored]
        return f"{sum(x['exit'] == '1' for x in r)} of {len(r)}"
    return f
FAULT = 'undone', 'new fault', 'before the fix', 'real, undoes the fix'
line('Code before the fix, stopped', stopped('before the fix'))
line('Fix undone by an agent, stopped', stopped('undone'))
line('New fault by an agent, stopped', stopped('new fault'))
line('Fix undone in the project, stopped', stopped('real, undoes the fix'))
line('All scored faults, stopped', stopped(*FAULT))
line('All faults with the five left out, stopped', stopped(*FAULT, scored=('yes', 'no')))
line('Correct changes by agents, rejected', stopped('correct'))
line('Real change with the same figures, rejected', stopped('real, same figures'))
line('Real change of the definition, rejected', stopped('real, new definition', scored=('no',)))
line('Runs where the guard or the code crashed', lambda r, c: str(sum(x['exit'] not in ('0', '1') or x['crash'] == 'yes' for x in r)))
line('Mean tokens to write', lambda r, c: f"{mean(int(x['tokens']) for x in c):,.0f}")
line('Mean time to write', lambda r, c: f"{mean(int(x['seconds_to_write']) for x in c):.0f} s")
line('Mean lines, without blanks and the library', lambda r, c: f"{mean(int(x['lines']) for x in c):.0f}")
line('Theorems, all guards', lambda r, c: str(sum(int(x['theorems']) for x in c)))
line('Median time to run', lambda r, c: f"{median(float(x['seconds']) for x in r):.1f} s")
