"""Which two words of a question can change places in the format without an answer by hand that shows it."""
import sys, itertools; sys.path[:0] = ['.', '../image_places/day']
import examples as X; from witness import run, right
hand = X.by_hand(); B = {f'B{i+1}': i + 1 for i in range(7)} | {'T': 8}
def after(q):
    n = 4 if q[9] == 0 else 7; return 9 + n
def test(name, change):
    qs = [change(list(h[3])) for h in hand if len(h[3]) > 40 and h[4] != [2]]; want = [X.text(h[4]) for h in hand if len(h[3]) > 40 and h[4] != [2]]; got = run(right, qs); k = sum(a != b for a, b in zip(want, got)); print(name, k) if k < 3 else None
def swap(i, j):
    def f(q): q[i], q[j] = q[j], q[i]; return q
    return f
def swap2(i, j):
    def f(q): a = after(q); q[a+i], q[a+j] = q[a+j], q[a+i]; return q
    return f
for (a, i), (b, j) in itertools.combinations(B.items(), 2): test(f'{a} {b}', swap(i, j))
names = ['first_column', 'first_row', 'width', 'height', 'degree', 'code', 'leave', 'a', 'b']
for i, j in itertools.combinations(range(9), 2): test(f'{names[i]} {names[j]}', swap2(i, j))
def quantities(k, m):
    def f(q):
        a = after(q); w, h, n = q[a+2], q[a+3], q[a+9]; s = w * h if w > 0 and h > 0 else 0; p = a + 10
        for _ in range(n): p += 1; l = [q[p+i*s:p+i*s+s] for i in range(17)]; l[k], l[m] = l[m], l[k]; q[p:p+17*s] = [x for v in l for x in v]; p += 17 * s
        return q
    return f
for k, m in itertools.combinations(range(17), 2): test(f'quantities {k} {m}', quantities(k, m))
print('done')
