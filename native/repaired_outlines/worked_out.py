#!/usr/bin/env python3
"""Writes worked_parts.ml anew: worked_out.py. It is needed when a definition has changed that one of the steps there names, and by nobody else: the steps are proved
when build.sh compiles them, and nothing rests on how they were found.

The definitions are copied to a program that says each call with its values and its result. It runs for the two examples, and each call becomes one step: the definition
of that name for those values. Each value has a name, and more than LIMIT calls are cut into lemmas."""
import collections, os, pathlib, re, subprocess, sys, tempfile
sys.setrecursionlimit(100000)
LIMIT = 60
HERE = pathlib.Path(__file__).resolve().parent; NATIVE = HERE.parent
def module(n): return n[0].upper() + n[1:]
FILES = {'Shape_spec': NATIVE / 'shapes/shape_spec.ml', 'Cell_spec': NATIVE / 'shapes/cell_spec.ml', 'Area_spec': NATIVE / 'overlaps/area_spec.ml'}
FILES |= {module(n): HERE / f'{n}.ml' for n in 'border_spec edge_spec edge_plain touch_check row_check sweep_check part_check ring_check round_spec part_plain list_help part_walk part_spec'.split()}
OPENED = 'Shape_spec Cell_spec Border_spec Edge_spec Touch_check Ring_check Row_check Sweep_check Part_check Round_spec Part_plain List_help Part_walk Part_spec'.split()
SAMPLES = '''
let p l = List.map (fun (x, y) -> { Shape_spec.x = x; y }) l
let () = ignore (Part_spec.parts_given Shape_spec.Odd (if String.equal Sys.argv.(1) "square" then [ [ p [ 0Z, 0Z; 2Z, 0Z; 2Z, 2Z; 0Z, 2Z ] ] ] else [ [ p [ 0Z, 0Z; 4Z, 0Z; 0Z, 4Z ]; p [ 1Z, 1Z; 1Z, 2Z; 2Z, 1Z ] ] ]))
'''

# 1. The definitions, without comments and without steps of proofs.
def bare(t):
    while (u := re.sub(r'\(\*(?:(?!\(\*|\*\)).)*\*\)', ' ', t, flags=re.S)) != t: t = u
    return t
def without_ghosts(t):
    while (i := t.find('ghost_ (')) >= 0:
        j = i + 7; depth = 0
        while True:
            depth += (t[j] == '(') - (t[j] == ')'); j += 1
            if depth == 0: break
        while t[j].isspace(): j += 1
        t = t[:i] + t[j + (t[j] == ';'):]
    return t
OPENS, DEFS, TYPES, ORDER = {}, {}, {}, {}
for M, path in FILES.items():
    t = bare(path.read_text()); OPENS[M] = [o for o in re.findall(r'^open (\w+)', t, re.M) if o in FILES]; DEFS[M] = {}; TYPES[M] = {}; ORDER[M] = []
    for item in re.split(r'\n(?=(?:let|and|type|open|exception|external)\b)', t):
        if m := re.match(r"\s*type (?:'a )?(\w+) =", item): TYPES[M][m[1]] = item.strip(); ORDER[M].append(('type', m[1]))
        elif m := re.match(r'\s*let\[@def[^\]]*\](?: rec)? (\w+)', item): DEFS[M][m[1]] = without_ghosts(item.split('[@@')[0]).strip(); ORDER[M].append(('def', m[1]))
def owner(M, n, table): return M if n in table[M] else next((o for o in reversed(OPENS[M]) if n in table[o]), None)
needed = set(); todo = [('Part_spec', 'parts_given')]
while todo:
    M, n = todo.pop()
    if (M, n) in needed: continue
    needed.add((M, n))
    for q, w in re.findall(r"(?:\b([A-Z]\w*)\.)?(?<![\w'.])([a-z_][\w']*)", DEFS[M][n]) + re.findall(r"\b([A-Z]\w*)\.([a-z_]\w*)", DEFS[M][n]):
        o = q or owner(M, w, DEFS)
        if o in DEFS and w in DEFS[o]: todo.append((o, w))

# 2. The program that says its calls. For each type there is a printer, and a table is printed with that of its values.
def printer(M, ty):
    ty = ty.strip()
    if ty[:1] == '(' and ty[-1:] == ')': ty = ty[1:-1].strip()
    if ty in ('t', 'bool', 'unit', "'a"): return {'t': 'd_int', 'bool': 'd_bool', 'unit': 'd_unit', "'a": 'a_'}[ty]
    name = lambda n: '.d_'.join(n.split('.')) if '.' in n else f'{owner(M, n, TYPES)}.d_{n}'
    if m := re.match(r'(.*\S)\s+([\w.]+)$', ty, re.S): return f'({"d_" + m[2] if m[2] in ("list", "option") else name(m[2])} {printer(M, m[1])})'
    return f'({name(ty)} ())'
KIND = dict(close_corner='int', join_end='int', cut_off='bool', arrive='bool', all_loops='bool', nest_row='nest', by_number='piece', pieces_at='piece', loops_by_first='list', by_place='loop', list_places='int')
VALUES = dict(int='d_int', bool='d_bool', nest='(d_nest ())', piece='(Border_spec.d_piece ())', list='(d_list d_int)', loop='(d_loop_ ())')
def values_of(n, table):
    if n in KIND: return KIND[n]
    if table in ('j.corner', 'j.next', 'corner', 'places'): return 'int'
    if table in ('s.used', 's.there'): return 'bool'
    if table == 'rings': return 'loop'
    if table == 'm' and n in ('sort_out', 'loop_no'): return 'nest'
    assert table in ('loops', 's.holes_in', 'v.met', 'm'), (n, table); return 'list'
def with_values(n, s):
    out = ''; i = 0
    for m in re.finditer(r'\b(look|store) ', s):
        k = m.end()
        for _ in range(2 if m[1] == 'look' else 3):
            while s[k] == ' ': k += 1
            start = k; depth = 0
            while depth > 0 or s[k] not in ' );,}': depth += (s[k] == '(') - (s[k] == ')'); k += 1
        out += s[i:m.end()] + VALUES[values_of(n, s[start:k])] + ' '; i = m.end()
    return out + s[i:]
def cut_at_equals(rest):
    depth = 0; ends = []
    for i, c in enumerate(rest):
        depth += (c in '([{') - (c in ')]}')
        if depth == 0 and c in ':=': ends.append(i)
        if depth == 0 and c == '=': break
    return rest[:ends[0]], rest[ends[0] + 1:i].strip() if len(ends) > 1 else 'bool', rest[i + 1:]
def type_item(M, n):
    item = TYPES[M][n].split('[@@')[0]; left, right = item.split('=', 1); right = right.strip(); many = "'a" in left; arg = 'a_' if many else '()'
    said = f'a_.ty ^ " {M}.{n}"' if many else f'"{M}.{n}"'; value = lambda s: f'{{ ty = {said}; pr = (fun v -> {s}) }}'
    if right[0] == '{':
        fields = [f.split(':') for f in right.strip('{} \n').split(';') if f.strip()]
        s = ' ^ "," ^ '.join(f'"(\'{M}.{f.strip()}\'," ^ ({printer(M, ty)}).pr v.{f.strip()} ^ ")"' for f, ty in fields)
        return f"{item}\nlet d_{n} {arg} : {n} d = " + value(f'''"('r','{M}.{n}',[" ^ {s} ^ "])"''')
    if re.match(r'\|?\s*[A-Z]\w*\b(?!\.)', right):
        cases = []
        for c in right.strip('| ').split('|'):
            m = re.match(r'(\w+)(?: of (.*))?$', c.strip(), re.S); args = m[2].split('*') if m[2] else []
            pat = m[1] + (' (' + ', '.join(f'x{i}' for i in range(len(args))) + ')' if args else '')
            cases.append(f'''{pat} -> "('c'," ^ q ({said}) ^ ",'{M}.{m[1]}'," ^ cat [''' + '; '.join(f'({printer(M, ty)}).pr x{i}' for i, ty in enumerate(args)) + '] ^ ")"')
        return f"{item}\nlet rec d_{n} {arg} : {chr(39) + 'a ' if many else ''}{n} d = " + value('match v with ' + ' | '.join(cases))
    return f'{item}\nlet d_{n} () : {n} d = {printer(M, right)}'
def def_item(M, n):
    m = re.match(r'let\[@def[^\]]*\]( rec)? \w+', DEFS[M][n]); rest = DEFS[M][n][m.end():]; own = n in ('look', 'store')
    rest = re.sub(r'\b(look|store) (?=\(|h )', r'\1 a_ ', rest) if own else with_values(n, rest)
    head, result, body = cut_at_equals(rest); args = re.findall(r'\((\w+) : ([^()]*)\)', head)
    start = {'look': "look : 'a. 'a d -> t -> 'a table -> 'a option = fun a_ ", 'store': "store : 'a. 'a d -> t -> 'a option -> 'a table -> 'a table = fun a_ "}.get(n)
    front = f'{start}{" ".join(a for a, _ in args)} -> ' if own else f'{n} {head} : {result} = '
    return f'let{m[1] or ""} {front}enter "{M}.{n}" [' + '; '.join(f'({printer(M, ty)}).pr {a}' for a, ty in args) + f']; leave {printer(M, result)} ({body})'
def program():
    out = ['open Bigint', '''type 'a d = { ty : string; pr : 'a -> string }
let q s = "'" ^ s ^ "'"
let cat l = "[" ^ String.concat "," l ^ "]"
let d_int = { ty = "t"; pr = (fun i -> "('i'," ^ Bigint.to_string i ^ ")") }
let d_bool = { ty = "bool"; pr = (fun b -> if b then "('b',1)" else "('b',0)") }
let d_unit = { ty = "unit"; pr = (fun () -> "('u','unit')") }
let d_list a = { ty = a.ty ^ " list"; pr = (fun l -> "('l'," ^ q (a.ty ^ " list") ^ "," ^ cat (List.map a.pr l) ^ ")") }
let d_option a = { ty = a.ty ^ " option"; pr = (fun o -> "('c'," ^ q (a.ty ^ " option") ^ "," ^ (match o with None -> "'None',[]" | Some v -> "'Some',[" ^ a.pr v ^ "]") ^ ")") }
let enter n l = print_endline ("E('" ^ n ^ "'," ^ cat l ^ ")")
let leave d v = print_endline ("X(" ^ d.pr v ^ ")"); v''']
    for M in FILES:
        items = [type_item(M, n) if k == 'type' else def_item(M, n) for k, n in ORDER[M] if (k == 'type' and 'Sort_laws' not in TYPES[M][n]) or (M, n) in needed]
        out.append(f'module {M} = struct\n' + ''.join(f'open {o}\n' for o in OPENS[M]) + '\n'.join(items).replace(f'{M}.d_', 'd_') + '\nend')
    return '\n'.join(out) + SAMPLES

# 3. The calls as a tree: name, values, result, and the calls inside.
def fixed(x): return tuple(map(fixed, x)) if isinstance(x, (list, tuple)) else x
def calls_of(prog, sample):
    stack = [[None, None, None, []]]
    for line in subprocess.run([prog, sample], capture_output=True, text=True, check=True).stdout.splitlines():
        v = eval(line[1:])
        if line[0] == 'E': stack.append([v[0], fixed(v[1]), None, []])
        else: n = stack.pop(); n[2] = fixed(v); stack[-1][3].append(n)
    return stack[0][3][0]
def find(n, name): return n if n[0] == name else next((r for c in n[3] if (r := find(c, name))), None)

# 4. The steps.
SEEN_THROUGH = {'Touch_check.frac_le', 'Touch_check.frac_eq'}  # the solver opens these by itself
SORTS = {'Part_spec.lay_in': 'laid', 'Edge_spec.joined_in': 'joined', 'Part_walk.weave_in': 'woven', 'Touch_check.zipped_in': 'zipped', 'Part_check.in_one_in': 'put', 'Cell_spec.merged_in': 'merged'}
TWICE = {n for n, k in collections.Counter(n for M in DEFS for n in DEFS[M]).items() if k > 1}
class Steps:
    def __init__(s): s.names = {}; s.lemmas = {}; s.out = []; s.count = 0
    def word(s, f): M, n = f.split('.'); return f if n in TWICE or M not in OPENED else n
    def value(s, v):
        if v[0] == 'i': return f'{v[1]}Z' if v[1] >= 0 else f'({v[1]}Z)'
        if v[0] == 'b': return 'true' if v[1] else 'false'
        if v[0] == 'u': return '()'
        if v in s.names: return s.names[v]
        if v[0] == 'l' and all(x[0] in 'ib' for x in v[2]): return '[' + '; '.join(map(s.value, v[2])) + ']'
        case = v[2].split('.')[-1] if v[0] == 'c' else ''
        if case == 'Bare': return f'(Bare : {v[1]})'
        if case and not v[3]: return case
        if case: text = f'{case} {s.value(v[3][0])}' if len(v[3]) == 1 else f'{case} ({", ".join(map(s.value, v[3]))})'
        elif v[0] == 'l': text = f'{s.value(v[2][0])} :: {s.value(("l", v[1], v[2][1:]))}'
        else: text = '{ ' + '; '.join(f"{f if f.split('.')[0] not in OPENED else f.split('.')[-1]} = {s.value(x)}" for f, x in v[2]) + ' }'
        if case and all(x[0] in 'ib' for x in v[3]): return f'({text})'
        s.count += 1; s.names[v] = f'(v{s.count} ())'; s.out.append(f'let[@def transparent] v{s.count} (u : unit) : {v[1]} = {text}'); return s.names[v]
    def size(s, n, seen):
        k = (n[0], n[1])
        if k in seen or k in s.lemmas: return 0
        seen.add(k); return 1 + sum(s.size(c, seen) for c in n[3])
    def lemma(s, n, name=None):
        steps = {}; uses = {}
        def go(m, top):
            k = (m[0], m[1])
            if k in steps: return
            if k in s.lemmas: uses[s.lemmas[k]] = 1; return
            if m[0] in SORTS and len(m[1][-1][2]) < 2: steps[k] = (SORTS[m[0]] + ('_one' if m[1][-1][2] else '_none'), m[1][:-1] + m[1][-1][2]); return
            if not top and s.size(m, set()) > LIMIT: uses[s.lemma(m)] = 1; return
            steps[k] = (s.word(m[0]) + '_def', m[1])
            for c in m[3]: go(c, False)
            if m[0] in SEEN_THROUGH: del steps[k]
        go(n, True); body = [' '.join([f, *map(s.value, a)]) for f, a in steps.values()]; name = name or f'step{len(s.lemmas) + 1}'
        said = ' '.join([s.word(n[0]), *map(s.value, n[1])]); s.lemmas[n[0], n[1]] = name
        s.out.append(f'let ({name} @ total) (u : unit) : {{u : unit | {said} === {s.value(n[2])}}} =\n  ' + '; '.join([f'{u} ()' for u in uses] + body)); return name
def one_left(short, T, f, names, t_=''):
    """That a sort keeps a single list, and that it gives nothing for none, however many rounds are left."""
    in_, two, all_ = names.split(); arg = f'{t_} ' if t_ else ''; given = f'({t_} : bool) ' if t_ else ''; out = ''
    for one in (True, False):
        n = f'{short}_{"one" if one else "none"}'
        out += f'let rec ({n} @ total) {given}(n : t){f" (k : {T} list)" if one else ""} : {{u : unit | {in_} {arg}n {"[ k ] === k" if one else "[] === []"}}} =\n  let no : {T} list list = [] in {f"let none : {T} list = [] in let l = k :: no in " if one else "let l = no in "}'
        out += f'{in_}_def {arg}n l; {two}_def {arg}l; {all_}_def {arg}l; ' + (f'{all_}_def {arg}no; {f}_def {arg}k none; ' if one else '') + f'if 0Z < n then {n} {arg}(n - 1Z){" k" if one else ""} else ()\n[@@decreases if 0Z < n then n else 0Z]\n'
    return out
def main():
    with tempfile.TemporaryDirectory() as d:
        (pathlib.Path(d) / 'calls.ml').write_text(program()); subprocess.run(['/bin/bash', NATIVE / 'areas/voxc', '-w', '-a', 'calls.ml', '-o', 'calls'], cwd=d, check=True)
        square, hole = (calls_of(f'{d}/calls', n) for n in ('square', 'hole'))
    s = Steps(); border = s.value(find(square, 'Border_spec.border')[2]); s.lemma(find(square, 'Part_spec.parts_from'), 'parts_of_the_border'); s.lemma(find(square, 'Part_spec.given_parts'), 'square_given')
    s.lemma(hole, 'parts_with_a_hole')
    text = '''(* The parts of two shapes, worked out step by step: of the square between (0, 0) and (2, 2), from its border on, and of a triangle with a hole. Each step is one definition, for the
   values that stand there. worked_out.py has written this file, and worked_laws.ml says what comes out. *)
open Bigint
open In_shapes
''' + ''.join(f'open {o}\n' for o in OPENED) + '\n(* {1 One list is left}  A sort that has one list left keeps it. *)\n'
    text += one_left('laid', 'laid_piece', 'lay', 'lay_in lay_two lay_all') + one_left('joined', 'arrow', 'joined', 'joined_in joined_by_two all_joined') + one_left('woven', 'bend', 'weave', 'weave_in weave_two weave_all')
    text += one_left('zipped', 'entry', 'zipped', 'zipped_in zipped_by_two all_zipped', 't_') + one_left('put', 'marked', 'in_one', 'in_one_in in_one_by_two all_in_one') + one_left('merged', 'item', 'merged', 'merged_in merged_by_two all_merged')
    text += '\n(* {1 The values and the steps} *)\n' + '\n'.join(s.out) + f'\n\n(* {{1 What goes in and what comes out}} *)\nlet[@def transparent] border_of_square (u : unit) : piece list = {border}\nlet[@def transparent] triangle (u : unit) : Shape_spec.outline = {s.value(hole[1][1])}\n'
    (HERE / 'worked_parts.ml').write_text(text); print('worked_parts.ml:', len(text), 'characters,', len(s.lemmas), 'lemmas')
main()
