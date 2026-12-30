"""The changes once more with the five new files of laws, and false laws that have to be refused."""
import pathlib; from alike import A
NEW = ['asked_plain', 'trend_laws', 'asked_laws', 'taken_laws', 'written_laws']; here = pathlib.Path(__file__).parent / 'new'
O = ('pattern_engine/order.txt', '\nclose_laws\n', '\nclose_laws\n' + '\n'.join(NEW) + '\n')
AP = 'pattern_engine/asked_plain.ml'; TK = 'pattern_engine/taken_laws.ml'
MORE = {'n' + str(k): A[k][1] + [O] for k in (2, 5, 6, 8, 9, 10, 15, 16, 17, 18, 21, 22, 23, 24, 27, 28, 33, 34)}
MORE |= {'plain': [O], 'c1': [O, (AP, 'many <= 20Z else many = 1Z', 'many <= 21Z else many = 1Z')], 'c2': [O, (AP, '(2Z * k + 5Z) - same_values', '(2Z * k + 4Z) - same_values')], 'c3': [O, (AP, 'c.figure_ :: c.op :: c.up_', 'c.op :: c.figure_ :: c.up_')],
 'c4': [O, (TK, 'then 12Z else if not (ranges_right q) then 13Z', 'then 13Z else if not (ranges_right q) then 12Z')], 'c5': [O, (AP, 'crit * spread_of l < 18Z', 'crit * spread_of l <= 18Z')], 'c6': [O, (AP, 'long r = years && rows_as_long', 'rows_as_long')], 'c7': [O, (AP, 'then long q.names_ = 0Z else', 'then true else')]}
