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
 'alias_of_module': ('only_one.ml: the first law takes the record, by another name of its module', [('build.sh', lambda t: t.replace("let (one_set_of_edges @ total)", "module R = One_laws\nlet (one_set_of_edges_ @ total) (k : R.meets) (l : {l : R.meets | l.R.way_ === k.R.way_ && l.R.shape === k.R.shape}) : {u : unit | One_spec.same_edges k.R.list_ l.R.list_} = One_laws.one_set k l\nlet (one_set_of_edges @ total)", 1))]),
 'record_named': ('the same with the name of the module itself', [('build.sh', lambda t: t.replace("let (one_set_of_edges @ total)", "let (one_set_of_edges_ @ total) (k : One_laws.meets) (l : {l : One_laws.meets | l.One_laws.way_ === k.One_laws.way_ && l.One_laws.shape === k.One_laws.shape}) : {u : unit | One_spec.same_edges k.One_laws.list_ l.One_laws.list_} = One_laws.one_set k l\nlet (one_set_of_edges @ total)", 1))]),
 'word_of_told_laws': ('only_one.ml names a word of told_laws.ml, for which there is no equation: the first list is a short one', [('told_laws.ml', append("\nlet[@def] is_list (k : arrow list) : bool = match k with [] -> true | _ :: r -> (match r with [] -> true | _ -> false)\n")), in_law('one_set_of_edges', '(k : Edge_spec.arrow list) (l : Edge_spec.arrow list)', '(k : {k : Edge_spec.arrow list | Told_laws.is_list k}) (l : Edge_spec.arrow list)')]),
 'record_inside_another': ('neat_laws.ml: a record that holds one of the two', [('neat_laws.ml', append('\ntype held = { of_ : neat }\n'))]),
 'record_of_other_file': ('scale_laws.ml: a type neat with a condition of its own', [('scale_laws.ml', append('\ntype few = {n : t | 0Z < n}\n'))]),
 'record_primed': ("scale_laws.ml: the same with a name that has the sign '", [('scale_laws.ml', append("\ntype few = {n' : t | 0Z < n'}\n"))]),
 'word_twice': ('only_one.ml has a word same_edges of its own, which is always true', [('build.sh', lambda t: t.replace("(* {1 One set of edges}", "let[@def transparent] same_edges (k : Edge_spec.arrow list) (l : Edge_spec.arrow list) : bool = true\n(* {1 One set of edges}", 1))]),
 'not_of_its_own': ('one_spec.ml has a sign || of its own, without an equation', [('one_spec.ml', append('\nlet[@def transparent] ( || ) (a : bool) (b : bool) : bool = if a then true else b\n'))]),
 'on_no_line': ('one_spec.ml and its equation: no point is on an edge of the outline', [('one_spec.ml', OUT, 'false'), ('build.sh', lambda t: re.sub(r'(One_spec\.on_outline o w === \().*?(\)\} = One_spec)', r'\1false\2', t))]),
 'same_when_long': ('one_spec.ml and its equation: two lists have the same edges when the first has five or more', [('one_spec.ml', 'each_second k l && each_first k l\n', '(each_second k l && each_first k l) || (match k with _ :: _ :: _ :: _ :: _ :: _ -> true | _ -> false)\n'), ('build.sh', '(One_spec.each_second k l && One_spec.each_first k l)', '((One_spec.each_second k l && One_spec.each_first k l) || (match k with _ :: _ :: _ :: _ :: _ :: _ -> true | _ -> false))')]),
 'proofs_not_checked': ('build.sh: the flag for units that are checked elsewhere, and a law with a result that is false', [('build.sh', 'strict="-O3 ', 'strict="-O3 -smt-assume-verified '), ('told_laws.ml', append('\nlet (all_is_so @ total) (u : unit) : {u : unit | false} = ()\n'))]),
 'not_total': ('only_one.ml: the first law is not marked total', [('build.sh', lambda t: t.replace('let (one_set_of_edges @ total)', 'let one_set_of_edges', 1))]),
 't_points_of_line': ('only_one.ml: condition 1 is asked at the points of lines too, for both lists', [in_law('one_set_of_edges', 'not (One_spec.on_outline o w) && ', '')]),
 't_odd_only': ('only_one.ml: one list for odd alone', [in_law('one_list_of_edges', '(fill : In_shapes__Shape_spec.fill)', '(fill : {f : In_shapes__Shape_spec.fill | f === In_shapes__Shape_spec.Odd})')]),
 't_never_meet': ('only_one.ml: no two edges have a point in common', [in_law('only_the_edges_of_the_program', '(Edge_plain.begins_at a w || Edge_plain.ends_at a w) && (Edge_plain.begins_at b w || Edge_plain.ends_at b w)', 'false')]),
 't_each_corner_bent': ('only_one.ml: no corner at all is straight', [in_law('only_the_list_of_the_program', '{w : Edge_plain.location | Edge_plain.begin_at l w = 1Z && Edge_plain.end_at l w = 1Z}', '{w : Edge_plain.location | true}')]),
 't_inside_left_out': ('only_one.ml: that the point is inside is not said', [in_law('an_edge_has_a_point_inside', ' && Edge_plain.is_in_shape fill o w} = Told', '} = Told')]),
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
 'edge_word_without_equation': ('edge_spec.ml has a word more, and only_one.ml names it without its module: the first list is a short one', [('edge_spec.ml', append("\nlet[@def] is_list (k : arrow list) : bool = match k with [] -> true | _ :: r -> (match r with [] -> true | _ -> false)\n")), in_law('one_set_of_edges', '(k : Edge_spec.arrow list) (l : Edge_spec.arrow list)', '(k : {k : Edge_spec.arrow list | Edge_spec.is_list k}) (l : Edge_spec.arrow list)')]),
 'moved_to_shared': ('order.txt and build.sh: one_spec.ml stands in the folder of a shared file, with an ordinary condition on its lists', [('order.txt', '\none_spec\n', '\noverlaps/one_spec\n'), ('build.sh', lambda t: t.replace(' edge_plain one_spec ', ' edge_plain overlaps/one_spec ').replace('b3276140516589ef', hashlib.sha256(_moved.encode()).hexdigest() + ' overlaps/one_spec.ml\nb3276140516589ef', 1)), ('one_spec.ml', lambda t: None), ('../overlaps/one_spec.ml', lambda t: _moved)] + PROOFS),
}

LK = '(k : Edge_spec.arrow list) (l : Edge_spec.arrow list)'
def before(a, x): return lambda t: (t.replace(a, x + a, 1) if t.count(a) == 1 else 1 / 0)
SHORT_ = 'match k with [] -> true | _ :: r -> (match r with [] -> true | _ -> false)'
CHANGES |= {
 'a01': ('reply_laws.ml: a sign && of its own in front of behind, whose type then says something else (here the same by its type)', [('reply_laws.ml', before('let (behind @ total)', 'let (( && ) @ total) (a : bool) (b : bool) : {r : bool | r === (if a then b else false)} = if a then b else false\n'))]),
 'a02': ('told_laws.ml: a word with an equation in words.ml that says it is itself; the first list is short', [('told_laws.ml', append('\nlet[@def] is_list (k : arrow list) : bool = ' + SHORT_ + '\n')), in_law('one_set_of_edges', LK, LK.replace('(k : Edge_spec.arrow list)', '(k : {k : Edge_spec.arrow list | Told_laws.is_list k})')), ('build.sh', before('let (one_spec_on_outline @ total)', 'let (told_laws_is_list @ total) (k : Edge_spec.arrow list) : {ok : unit | Told_laws.is_list k === (Told_laws.is_list k)} = ()\n'))]),
 'a03': ('told_laws.ml: a word that is no [@def], so nothing says what it is; the first list is short', [('told_laws.ml', append('\nlet (is_list @ total) (k : arrow list) : bool = ' + SHORT_ + '\n')), in_law('one_set_of_edges', LK, LK.replace('(k : Edge_spec.arrow list)', '(k : {k : Edge_spec.arrow list | Told_laws.is_list k})')), ]),
 'a04': ('readers.ml: the same for a law that said.py asks no equation for', [('told_laws.ml', append('\nlet (is_way @ total) (f : fill) : bool = match f with Odd -> true | _ -> false\n')), ('build.sh', lambda t: t.replace('let (as_many_begin_as_end @ total) (fill : In_shapes__Shape_spec.fill)', 'let (as_many_begin_as_end @ total) (fill : {f : In_shapes__Shape_spec.fill | Told_laws.is_way f})', 1))]),
 'a05': ('edge_spec.ml: point is said behind arrow with [and]', [('edge_spec.ml', lambda t: re.sub(r'type point = (.*)\n(\(\*.*\n)?type arrow = (.*)\n', r'type arrow = \3 and point = \1\n', t))]),
 'a06': ('build.sh: only_one.ml is not given to said.py', [('build.sh', '-- contract.ml readers.ml whole.ml only_one.ml premises.ml --', '-- contract.ml readers.ml whole.ml premises.ml --')]),
 'a07': ('build.sh: on_outline is one of the words that other laws hold, and says false', [('one_spec.ml', OUT, 'false'), ('build.sh', lambda t: re.sub(r'let \(one_spec_on_outline @ total\).*\n', '', t).replace('told="', 'told="One_spec.on_outline '))]),
 'a08': ('told_laws.ml: the same word, whose equation says less than it is', [('told_laws.ml', append('\nlet[@def] is_list (k : arrow list) : bool = ' + SHORT_ + '\n')), in_law('one_set_of_edges', LK, LK.replace('(k : Edge_spec.arrow list)', '(k : {k : Edge_spec.arrow list | Told_laws.is_list k})')), ('build.sh', before('let (one_spec_on_outline @ total)', 'let (told_laws_is_list @ total) (k : Edge_spec.arrow list) : {ok : unit | Told_laws.is_list k === (match k with [] -> true | _ -> Told_laws.is_list k)} = Told_laws.is_list_def k\n'))]),
 'a09': ('one_spec.ml: a type with a parameter that marks.py and said.py do not see as one', [('one_spec.ml', append("\ntype +'a few = {l : 'a Stdlib.List.t | match l with [] -> true | _ -> false}\n"))]),
 'a10': ('one_spec.ml: a word not of its own, which only gives back what it takes', [('one_spec.ml', lambda t: t.replace('let[@def] on_outline', 'let (not @ total) (b : bool) : {r : bool | r === (if b then false else true)} = if b then false else true\nlet[@def] on_outline'))]),
 'a11': ('only_one.ml: the first law with the marks for total left out of the premises of one list', [in_law('one_set_of_edges', ') @ total)', '))')]),
 'a12': ('edge_spec.ml: a type arrow of the same parts in another file, and the kept name is a second name of it', [('edge_spec.ml', lambda t: re.sub(r'type arrow = (.*)\n', r'type arrow_ = \1\ntype arrow = arrow_ = \1\n', t))]),
}
CHANGES |= {
 'a13': ('one_spec.ml: a record with a condition and a sign in front of its parameter', [('one_spec.ml', append("\ntype +'a few = { one : 'a; no : {n : t | 0Z < n} }\n"))]),
 'a14': ('edge_spec.ml: a part of arrow is of a type of the same file with such a sign', [('edge_spec.ml', "type arrow = { from_ : point; to_ : point }", "type +'a end_ = 'a\ntype arrow = { from_ : point; to_ : point end_ }")]),
 'a15': ('part_walk.ml: another definition of find_parts, a word with a star', [('part_walk.ml', append("\nlet[@def] nothing_more (u : unit) : bool = true\n"))]),
}
