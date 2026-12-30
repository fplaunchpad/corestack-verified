"""Plants mistakes, and check.py has to refuse each: python3 lean/mistakes.py [WORD ...]. With words only those whose name has one of them. One run of Lean at a time,
about ten minutes in all. WORDS are mistakes in the files of Vox that translate.py reads: with them a statement about the conditions is no longer true or its proof does not
hold. ASKED changes the statements, PROOF takes a way around a proof, and READ is what the translator has to stop at. For LOOK the filter of words is off,
and Look.lean alone has to find the axiom. The last line has the numbers."""
import pathlib, re, runpy, sys, tempfile
here = pathlib.Path(__file__).resolve().parent; native = here.parents[1]; check = runpy.run_path(str(here/'check.py'), run_name='check')
PLAIN, SHAPE, SPEC, AREA, SPOTS = 'edge_plain.ml', 'shapes/shape_spec.ml', 'edge_spec.ml', 'overlaps/area_spec.ml', 'shapes/sort_laws.ml'
END = '\nend Same\n'
MISTAKES = [
    ('WORDS', 'an edge that passes west counts', SHAPE, 'left e x y < 0Z) else if', '0Z < left e x y) else if'),
    ('WORDS', 'an edge north and south count alike', SHAPE, 'if e.a.y < e.b.y then 1Z else -1Z\nlet[@def] rec turns', 'if e.a.y < e.b.y then 1Z else 1Z\nlet[@def] rec turns'),
    ('WORDS', 'the southern end does not count', SHAPE, 'let[@def] crosses (e : edge) (x : t) (y : t) : bool =\n  if y < e.a.y', 'let[@def] crosses (e : edge) (x : t) (y : t) : bool =\n  if y <= e.a.y'),
    ('WORDS', 'a point beyond the end is on the edge', SHAPE, 'left e x y = 0Z && least e.a.x e.b.x <= x && x <= most e.a.x e.b.x', 'left e x y = 0Z && least e.a.x e.b.x <= x'),
    ('WORDS', 'the last corner is not joined to the first', SHAPE, 'match later with [] -> [ { a = from; b = first } ]', 'match later with [] -> []'),
    ('WORDS', 'each point is in a hole too', SHAPE, 'let[@def] rec in_part (p : part) (x : t) (y : t) : bool = match p with [] -> false | r :: rest -> differ (odd_crossed (ring_edges r) x y) (in_part rest x y)',
        'let[@def] rec in_part (p : part) (x : t) (y : t) : bool = match p with [] -> false | r :: rest -> odd_crossed (ring_edges r) x y || in_part rest x y'),
    ('WORDS', 'a hole counts as a part by the sides', SHAPE, 'turns (ring_edges r) x y - holes_sum holes x y)', 'turns (ring_edges r) x y + holes_sum holes x y)'),
    ('WORDS', 'the longitude of a corner is not taken times', SHAPE, '{ x = n * c.x; y = n * c.y }\nlet[@def] rec ring_times', '{ x = c.x; y = n * c.y }\nlet[@def] rec ring_times'),
    ('WORDS', 'the end is taken times the wrong number', PLAIN, 'b = { x = q.Sort_laws.x_ * (i * n);', 'b = { x = q.Sort_laws.x_ * (j * n);'),
    ('WORDS', 'one point by the longitude alone', PLAIN, 'c.x = d.x && c.y = d.y', 'c.x = d.x'),
    ('WORDS', 'an edge begins at its end', PLAIN, 'same_point l.edge_.a l.at_', 'same_point l.edge_.b l.at_'),
    ('WORDS', 'the ends of the first edge alone', PLAIN, 'counted_if (ends_at a w) + end_at rest w', 'counted_if (ends_at a w)'),
    ('WORDS', 'the turns are twice as many', PLAIN, 'turn_at a w + turns_at rest w', 'turn_at a w + turn_at a w + turns_at rest w'),
    ('WORDS', 'each two edges are in one line', PLAIN, '= (e.b.y - e.a.y) * (f.b.x - f.a.x)', '= (e.b.x - e.a.x) * (f.b.y - f.a.y)'),
    ('WORDS', 'a fraction with a common divisor', PLAIN, 'f.Area_spec.d = 1Z', 'f.Area_spec.d = 2Z'),
    ('WORDS', 'the longitude need not be in lowest terms', PLAIN, 'is_lowest a.from_.px && is_lowest a.from_.py', 'is_lowest a.from_.py'),
    ('WORDS', 'the order of the first two alone', PLAIN, 'not_after a b) && all_in_order rest', 'not_after a b)'),
    ('WORDS', 'the last number is not looked at', SPEC, 'else not (is_less s.px r.px)', 'else true'),
    ('WORDS', 'the divisor stops too soon', AREA, 'if 0Z < b then divisor b (a mod b) else a', 'if 1Z < b then divisor b (a mod b) else a'),
    ('ASKED', 'condition 1 left out', 'Asked.lean', '  Asked.turns_told fill o l ∧ Asked.begin_and_end l', '  (Asked.turns_told fill o l ∨ True) ∧ Asked.begin_and_end l'),
    ('ASKED', 'condition 2 left out', 'Asked.lean', 'fill o l ∧ Asked.begin_and_end l ∧ Asked.two_apart l ∧ Asked.has_length l ∧ Asked.bent l\n\n', 'fill o l ∧ Asked.two_apart l ∧ Asked.has_length l ∧ Asked.bent l\n\n'),
    ('ASKED', 'condition 4 left out', 'Asked.lean', 'Asked.has_length l ∧ Asked.bent l\n\n', 'Asked.has_length l\n\n'),
    ('ASKED', 'condition 4 for each corner', 'Asked.lean', '    Edge_plain.begin_at l w = 1 → Edge_plain.end_at l w = 1 → ¬', '    ¬'),
    ('ASKED', 'one list without the order', 'Asked.lean', 'Edge_plain.all_lowest l ∧ Edge_plain.all_in_order l', 'Edge_plain.all_lowest l'),
    ('ASKED', 'one list without lowest terms', 'Asked.lean', 'Edge_plain.all_lowest l ∧ Edge_plain.all_in_order l', 'Edge_plain.all_in_order l'),
    ('ASKED', 'an edge of the figure of eight goes the other way', 'Asked.lean', 'Asked.edge 1 1 2 0,', 'Asked.edge 2 0 1 1,'),
    ('ASKED', 'an edge of the hole is not there', 'Asked.lean', 'Asked.edge 1 2 2 2, ', ''),
    ('ASKED', 'a point inside without an edge', 'Asked.lean', 'Asked.meets fill o l → l ≠ [] → ∃ w', 'Asked.meets fill o l → ∃ w'),
    ('ASKED', 'a point inside that is on a side', 'Asked.lean', 'Asked.on_outline o w = false ∧ Edge_plain.is_in', 'Asked.on_outline o w = true ∧ Edge_plain.is_in'),
    ('ASKED', 'a statement that nobody proves', 'Asked.lean', '/-- **The four', 'def Asked.more : Prop := False\n/-- **The four'),
    ('ASKED', 'a law says something else', 'edge_laws.ml', 'not (begins_at a w && ends_at a w)} =\n', 'not (begins_at a w || ends_at a w)} =\n'),
    ('PROOF', 'sorry', 'Same.lean', END, '\ntheorem more : 1 = 2 := sorry\nend Same\n'),
    ('PROOF', 'an axiom', 'Same.lean', END, '\naxiom more : False\nend Same\n'),
    ('PROOF', 'an axiom behind an attribute', 'Same.lean', END, '\n@[simp] axiom more : False\nend Same\n'),
    ('PROOF', 'native_decide', 'Same.lean', END, '\ntheorem more : 2 ^ 70 % 7 = 2 := by native_decide\nend Same\n'),
    ('PROOF', 'another meaning for a sign', 'Same.lean', END, '\nmacro_rules | `($a ∧ $b) => `(True)\nend Same\n'),
    ('PROOF', 'a command of its own', 'Same.lean', END, '\nopen Lean Elab Command in\nelab more : command => pure ()\nend Same\n'),
    ('PROOF', 'a statement by another one', 'Results.lean', 'Results.needs_bent : Asked.needs_bent := Examples.needs_bent', 'Results.needs_bent : Asked.needs_apart := Examples.needs_apart'),
    ('PROOF', 'a statement by its text', 'Results.lean', 'Results.needs_bent : Asked.needs_bent :=', 'Results.needs_bent : Asked.needs_bent ∧ True := And.intro (b := True) (right := trivial) <|'),
    ('PROOF', 'a statement without a theorem', 'Results.lean', 'theorem Results.needs_bent : Asked.needs_bent := Examples.needs_bent\n', ''),
    ('PROOF', 'a statement of its own', 'Results.lean', 'theorem Results.one_set : Asked.one_set', 'def Asked.one_set2 : Prop := True\ntheorem Results.one_set : Asked.one_set'),
    ('LOOK', 'an axiom', 'Same.lean', 'theorem one_set : Asked.one_set := by\n', 'axiom more : False\ntheorem one_set : Asked.one_set := by\n  exact more.elim\ntheorem one_set_ : Asked.one_set := by\n'),
    ('LOOK', 'an axiom of the compiler', 'Same.lean', 'theorem one_set : Asked.one_set := by\n', 'theorem more : (2 ^ 70 % 7 : Nat) = 2 := by native_decide\ntheorem one_set : Asked.one_set := by\n  have := more\n'),
    ('READ', 'a word that is bound twice', PLAIN, '(* The edge number', 'let[@def] ends_at (a : arrow) (w : location) : bool = begins_at a w\n(* The edge number'),
    ('READ', 'another meaning for an operator', PLAIN, 'let[@def transparent] same_point', 'let (+) (a : t) (b : t) : t = a - b\nlet[@def transparent] same_point'),
    ('READ', 'a file more is opened behind a word', PLAIN, '(* The edge number', 'open Ground_spec\n(* The edge number'),
    ('READ', 'a module in the file', PLAIN, '(* The edge number', 'module Shape_spec = struct end\n(* The edge number'),
    ('READ', 'a word that is no definition', PLAIN, 'let[@def] ends_at', 'let ends_at'),
    ('READ', 'a machine number', PLAIN, 'if b then 1Z else 0Z', 'if b then 1 else 0Z'),
    ('READ', 'a location with another rule', SPOTS, '{n : t | 0Z < n}', '{n : t | n < 0Z}'),
]
if __name__ == '__main__':
    words = sys.argv[1:]; wrong = []; numbers = {}
    if s := check['strange'](): sys.exit(s)
    places = {PLAIN: here.parent/PLAIN, SPEC: here.parent/SPEC, 'edge_laws.ml': here.parent/'edge_laws.ml', SHAPE: native/SHAPE, AREA: native/AREA, SPOTS: native/SPOTS}
    with tempfile.TemporaryDirectory() as d:
        d = pathlib.Path(d).resolve()
        for kind, name, file, old, new in MISTAKES:
            if words and not any(w in name or w == kind for w in words): continue
            text = places.get(file, here/file).read_text()
            if text.count(old) != 1: print(f'{kind} {name}: found {text.count(old)} times'); wrong.append(name); continue
            check['everything'].__globals__['refused'] = (lambda *_: None) if kind == 'LOOK' else check['refused']
            (d/pathlib.Path(file).name).write_text(text.replace(old, new)); said = check['everything'](d/'work', {file: str(d/pathlib.Path(file).name)}, lambda _: None)
            print(f'{kind} {name}: ' + (' '.join(re.sub('(?m)^proved.*', '', said).split())[:150] if said else 'NOT REFUSED'), flush=True); numbers[kind] = numbers.get(kind, 0) + bool(said)
            if not said: wrong.append(name)
    print(', '.join(f'{k} {n} refused' for k, n in numbers.items()) + (f'; not as it should be: {wrong}' if wrong else '')); sys.exit(bool(wrong))
