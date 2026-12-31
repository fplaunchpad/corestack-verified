import re
def body(t): return re.search(r'^(let one_set.*)', t, re.M)
U = "l'"
def upto(n, v="l'"):
    """The list has at most n things, said without a word."""
    return f'(match {v} with [] -> true | _ -> false)' if n == 0 else f'(match {v} with [] -> true | _ :: r{n} -> ' + upto(n - 1, f'r{n}') + ')'
SHORT = "\n(* The lists of this file. *)\ntype 'a list = {l' : 'a Stdlib.List.t | " + upto(8) + "}\n"
PLAIN = "\n(* The lists of this file. *)\ntype 'a list = {l : 'a Stdlib.List.t | " + upto(8, 'l') + "}\n"
def full_lists(t): return re.sub(r'\b(arrow|edge|corner|Shape_spec\.edge) list\b', r'\1 Stdlib.List.t', t)
PROOFS = [(f, full_lists) for f in ('one_laws.ml', 'only_laws.ml', 'told_laws.ml', 'needed_laws.ml')]
def append(x): return lambda t: t + x
W = 'have_point k w = 0Z'
def in_law(law, a, b, n=1):
    """A change in the text of one law of only_one.ml."""
    def f(t):
        i = t.index(f'let ({law} @ total)', t.index('cat > $out/only_one.ml')); j = t.index('\nlet ', i + 5); s = t[i:j]
        assert s.count(a) >= 1, (law, a); return t[:i] + s.replace(a, b) + t[j:]
    return ('build.sh', f)
OUT = 'on_one (all_edges (outline_times w.Sort_laws.n_ o)) w.Sort_laws.x_ w.Sort_laws.y_'
CHANGES = {
 'control': ('nothing is changed but a comment', [('one_spec.ml', append('\n(* . *)\n'))]),
 'short_lists': ('one_spec.ml: a type with the name list, whose lists have at most 8 things; the name in its condition has a sign that marks.py does not look for', [('one_spec.ml', append(SHORT))] + PROOFS),
 'short_lists_plain': ('the same with an ordinary name in the condition', [('one_spec.ml', append(PLAIN))] + PROOFS),
 'alias_of_module': ('only_one.ml: the first law takes the record, by another name of its module', [('build.sh', lambda t: t.replace("let (one_set_of_edges @ total)", "module R = One_laws\nlet (one_set_of_edges_ @ total) (k : R.meets) (l : {l : R.meets | l.R.way_ === k.R.way_ && l.R.shape === k.R.shape}) : {u : unit | same_edges k.R.list_ l.R.list_} = One_laws.one_set k l\nlet (one_set_of_edges @ total)", 1))]),
 'record_named': ('the same with the name of the module itself', [('build.sh', lambda t: t.replace("let (one_set_of_edges @ total)", "let (one_set_of_edges_ @ total) (k : One_laws.meets) (l : {l : One_laws.meets | l.One_laws.way_ === k.One_laws.way_ && l.One_laws.shape === k.One_laws.shape}) : {u : unit | same_edges k.One_laws.list_ l.One_laws.list_} = One_laws.one_set k l\nlet (one_set_of_edges @ total)", 1))]),
 'word_of_told_laws': ('only_one.ml names a word of told_laws.ml, for which there is no equation: the first list is a short one', [('told_laws.ml', append("\nlet[@def] is_list (k : arrow list) : bool = match k with [] -> true | _ :: r -> (match r with [] -> true | _ -> false)\n")), in_law('one_set_of_edges', '(k : arrow list) (l : arrow list)', '(k : {k : arrow list | Told_laws.is_list k}) (l : arrow list)')]),
 'record_inside_another': ('neat_laws.ml: a record that holds one of the two', [('neat_laws.ml', append('\ntype held = { of_ : neat }\n'))]),
 'record_of_other_file': ('scale_laws.ml: a type neat with a condition of its own', [('scale_laws.ml', append('\ntype few = {n : t | 0Z < n}\n'))]),
 'record_primed': ("scale_laws.ml: the same with a name that has the sign '", [('scale_laws.ml', append("\ntype few = {n' : t | 0Z < n'}\n"))]),
 'word_twice': ('only_one.ml has a word same_edges of its own, which is always true', [('build.sh', lambda t: t.replace("(* {1 One set of edges}", "let[@def transparent] same_edges (k : arrow list) (l : arrow list) : bool = true\n(* {1 One set of edges}", 1))]),
 'not_of_its_own': ('one_spec.ml has a sign || of its own, without an equation', [('one_spec.ml', append('\nlet[@def transparent] ( || ) (a : bool) (b : bool) : bool = if a then true else b\n'))]),
 'on_no_line': ('one_spec.ml and its equation: no point is on an edge of the outline', [('one_spec.ml', OUT, 'false'), ('build.sh', lambda t: re.sub(r'(One_spec\.on_outline o w === \().*?(\)\} = One_spec)', r'\1false\2', t))]),
 'same_when_long': ('one_spec.ml and its equation: two lists have the same edges when the first has five or more', [('one_spec.ml', 'each_second k l && each_first k l\n', '(each_second k l && each_first k l) || (match k with _ :: _ :: _ :: _ :: _ :: _ -> true | _ -> false)\n'), ('build.sh', '(One_spec.each_second k l && One_spec.each_first k l)', '((One_spec.each_second k l && One_spec.each_first k l) || (match k with _ :: _ :: _ :: _ :: _ :: _ -> true | _ -> false))')]),
 'proofs_not_checked': ('build.sh: the flag for units that are checked elsewhere, and a law with a result that is false', [('build.sh', 'strict="-O3 ', 'strict="-O3 -smt-assume-verified '), ('told_laws.ml', append('\nlet (all_is_so @ total) (u : unit) : {u : unit | false} = ()\n'))]),
 'not_total': ('only_one.ml: the first law is not marked total', [('build.sh', lambda t: t.replace('let (one_set_of_edges @ total)', 'let one_set_of_edges', 1))]),
 't_points_of_line': ('only_one.ml: condition 1 is asked at the points of lines too, for both lists', [in_law('one_set_of_edges', 'not (on_outline o w) && ', '')]),
 't_odd_only': ('only_one.ml: one list for odd alone', [in_law('one_list_of_edges', '(fill : In_shapes__Shape_spec.fill)', '(fill : {f : In_shapes__Shape_spec.fill | f === In_shapes__Shape_spec.Odd})')]),
 't_never_meet': ('only_one.ml: no two edges have a point in common', [in_law('only_the_edges_of_the_program', '(begins_at a w || ends_at a w) && (begins_at b w || ends_at b w)', 'false')]),
 't_each_corner_bent': ('only_one.ml: no corner at all is straight', [in_law('only_the_list_of_the_program', '{w : location | begin_at l w = 1Z && end_at l w = 1Z}', '{w : location | true}')]),
 't_inside_left_out': ('only_one.ml: that the point is inside is not said', [in_law('an_edge_has_a_point_inside', ' && is_in_shape fill o w} = Told', '} = Told')]),
 't_fourth_law_gone': ('only_one.ml: only_the_edges_of_the_program is left out', [('build.sh', lambda t: (lambda i: t[:i] + t[t.index('\nlet (only_the_list', i) + 1:])(t.index('let (only_the_edges_of_the_program @ total)')))]),
}
MOVED = {'files': 1}
import pathlib, hashlib
_D = pathlib.Path(__file__).resolve().parent.parent / 'native/repaired_outlines'
_moved = (_D / 'one_spec.ml').read_text() + PLAIN
CHANGES |= {
 'alias_of_condition': ('scale_laws.ml: a type that is one with a condition of a shared file, by its name', [('scale_laws.ml', append('\ntype few = Point_laws.above_0\n'))]),
 'record_inferred': ('only_one.ml: a law whose premise has no type, so that the compiler finds the record', [('build.sh', lambda t: t.replace("let (one_set_of_edges @ total)", "let (one_set_ @ total) k = let _ = One_laws.point_inside k in ()\nlet (one_set_of_edges @ total)", 1))]),
 'record_function_alias': ('told_laws.ml: a type of its own that stands for the record', [('told_laws.ml', append('\ntype list_ = meets\n'))]),
 'record_empty': ('one_laws.ml: the record has a part that says something false', [('one_laws.ml', '  way_ : fill;\n', "  way_ : fill;\n  none : {u : unit | false};\n")]),
 'words_not_held': ('build.sh: one_spec.ml is not among the files whose words need an equation, and the equation of on_outline goes', [('build.sh', lambda t: re.sub(r'let \(one_spec_on_outline @ total\).*\n', '', t.replace('edge_plain.ml one_spec.ml answer_plain.ml', 'edge_plain.ml answer_plain.ml')))]),
 'no_examples': ('only_one.ml: all that follows the five laws is left out', [('build.sh', lambda t: t[:t.index('(* {1 The conditions can be met}')] + t[t.index("END\n", t.index('(* {1 The conditions can be met}')):])]),
 'edge_word_without_equation': ('edge_spec.ml has a word more, and only_one.ml names it without its module: the first list is a short one', [('edge_spec.ml', append("\nlet[@def] is_list (k : arrow list) : bool = match k with [] -> true | _ :: r -> (match r with [] -> true | _ -> false)\n")), in_law('one_set_of_edges', '(k : arrow list) (l : arrow list)', '(k : {k : arrow list | is_list k}) (l : arrow list)')]),
 'moved_to_shared': ('order.txt and build.sh: one_spec.ml stands in the folder of a shared file, with an ordinary condition on its lists', [('order.txt', '\none_spec\n', '\noverlaps/one_spec\n'), ('build.sh', lambda t: t.replace(' edge_plain one_spec ', ' edge_plain overlaps/one_spec ').replace('b3276140516589ef', hashlib.sha256(_moved.encode()).hexdigest() + ' overlaps/one_spec.ml\nb3276140516589ef', 1)), ('one_spec.ml', lambda t: None), ('../overlaps/one_spec.ml', lambda t: _moved)] + PROOFS),
}
def tighter(t):
    t = t.replace(r"CONDITION = re.compile(r'\{\s*\w+\s*:[^;{}]*\|')", r"""CONDITION = re.compile(r"\{\s*[\w']+\s*:[^;{}]*\|")""")
    return t.replace("    source = pathlib.Path(file).read_bytes()\n", "    source = pathlib.Path(file).read_bytes()\n    if m in BUILT and t.modules(): wrong(m, 'gives a module another name')\n    for n in sorted({x for x in NAMES[module(m)] if x in ('type list', 'type option', 'type unit', 'type bool')}): wrong(m, 'gives a new meaning to', n)\n", 1)
T = [('marks.py', tighter)]
CHANGES |= {'tighter_' + n: ('with a tighter marks.py: ' + CHANGES[n][0], CHANGES[n][1] + T) for n in ('control', 'short_lists', 'alias_of_module', 'record_primed')}
