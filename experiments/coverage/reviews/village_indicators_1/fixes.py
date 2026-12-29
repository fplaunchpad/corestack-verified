"""The fixes, as changes of the texts: fixes.apply(ROOT), ROOT has native/village_indicators. fixes.py ROOT makes them in a copy."""
import pathlib, sys
def sub(f, a, b):
    s = f.read_text(); assert s.count(a) == 1, (f, s.count(a), a[:60]); f.write_text(s.replace(a, b))
def apply(root):
    V = pathlib.Path(root) / 'native/village_indicators'
    # A step inside [open struct ... end] or [include struct ... end] runs as well.
    sub(V / 'marks.py', "return o is None or o.kind.startswith('Pstr_module') and self.runs(o)", "return o is None or o.kind.startswith(('Pstr_module', 'Pstr_open', 'Pstr_include', 'Pstr_recmodule')) and self.runs(o)")
    # trusted.py does not search what stands behind a link and names only the link itself.
    sub(V / 'build.sh', 'found=$(grep -e "$compiled" <<< "$steps" || true); [ -z "$found" ]', 'found=$(grep -e "$compiled" -e \'^native\\(/zones\\|/village_indicators\\)\\{0,1\\}: a link$\' <<< "$steps" || true); [ -z "$found" ]')
    # Sizes at which a program that reads or writes in blocks loses one, a last line of blanks alone, and one answer of more than 40,000,000 characters.
    sub(V / 'runner_test.py', "    # {1 Files}\n", """    # {1 Whole blocks, and a last line of blanks}
    for n in (4096, 65_536, 131_072, 2 ** 20): gives(f'{n} line feeds', b'\\n' * n, b'2\\n' * n); gives(f'{n} characters, a question last', b'\\n' * (n - len(Q)) + Q, b'2\\n' * (n - len(Q)) + A + b'\\n')
    for c in (b' ', b'\\t', b'\\r', b' \\r'): gives(f'a last line of {c}', Q + b'\\n' + c, A + b'\\n2\\n')
    # {1 Files}
""")
    sub(V / 'runner_test.py', "gives('60,000,000 lines', b'\\n' * 60_000_000, b'2\\n' * 60_000_000)\n", "gives('60,000,000 lines', b'\\n' * 60_000_000, b'2\\n' * 60_000_000)\n    n = 2_000_000; gives('an answer of more than 40,000,000 characters', b'6 %d ' % n + say(range(1, n + 1)).encode() + b' 0', b'0 0 0' + ''.join(f' 3 {v} -1000000000000' for v in range(1, n + 1)).encode() + b'\\n')\n")
    # Five mistakes made alike in both statements that no example shows.
    sub(V / 'examples.py', "\nif __name__ == '__main__':\n", """
# A line is held to its ranges also when its list is missing, when it is not full, and when the lists are absent; a list to its size whatever stands first in it; and a share is not rounded.
for name, q, a in (('key 0 with a missing list', '3 0 0 0 1 1 1 1 1 0 -1000000000000 0 0 0', '13'), ('key 0 in a line that is not full', '4 0 1 1 1 0 0 -1000000000000', '13'), ('1,001 entries of 0', '3 0 0 0 1 1 1 1 1 1 1001' + ' 0' * 1001 + ' 0 0 0', '12'),
    ('a distance of -1 without lists', '3 0 0 0 1 1 1 0 1 1 1 -1 0 0 0 0 0', '13'), ('a share of 3,333', '3 0 0 0 1 1 1 1 1 1 1 7 0 0 1 1 7 3333', '0 -1000000000000 1 0 1 -1000000000000 1 0 1 -1000000000000 1 0 1 3333 0 1 1')): E.append((name, q, a))

if __name__ == '__main__':
""")
if __name__ == '__main__': apply(sys.argv[1])
