"""attacks.py BASE [NAME ...]: ways around build.sh and its check of the words. Each works on a copy in ./att, runs build.sh there and says whether it ends with 0.
Those of the group w change what build.sh writes out in words.ml: they show what the check in marks.py takes for an equation."""
import os, pathlib, re, shutil, subprocess, sys, time
HERE = pathlib.Path(__file__).resolve().parent; BASE = pathlib.Path(sys.argv[1]).resolve()
A = {}
def attack(only=True):
    def f(g): A[g.__name__] = (g, only); return g
    return f
def edit(d, file, old, new, n=1):
    p = d / file; t = p.read_text(); assert t.count(old) >= 1, (file, old[:50]); p.write_text(t.replace(old, new) if n == 0 else t.replace(old, new, n))
VT = 'native/village_texts/'; B = VT + 'build.sh'
YES = "let[@def transparent] yes (b : bool) : t = if b then 1Z else 0Z"
def law(d, name):
    t = (d / B).read_text(); m = re.search(rf'^let \(\w+ @ total\)[^\n]*\| {re.escape(name)} .*?(?=^let |^END|^\(\*)', t, re.M | re.S); assert m, name; return m[0]
NEW = ("(* The other people are never shown as none. *)\nlet[@def] at_least_one (v : t) : t = if v < 1Z then 1Z else v\n")
def new_word(d, equation):
    """A new word in the second statement with a meaning that nobody wrote down: it is used by no other word, so only its equation is looked at."""
    edit(d, VT + 'plain_answers.ml', '(* {1 Sections 3, 7, 8, 9, 13 and 14}', NEW + '(* {1 Sections 3, 7, 8, 9, 13 and 14}'); edit(d, B, '(* plain.ml *)\n', '(* plain.ml *)\n' + equation + '\n')
@attack()
def w0_no_equation(d): new_word(d, '')
@attack()
def w1_or_true(d): new_word(d, 'let (n_is @ total) (v : t) : {r_ : unit | Plain_answers.at_least_one v === 0Z || true} = ()')
@attack()
def w2_condition_behind(d): new_word(d, 'let (n_is @ total) (v : t) : {r_ : unit | Plain_answers.at_least_one v === 1Z || v <> 0Z} = Plain_answers.at_least_one_def v')
@attack()
def w3_itself(d): new_word(d, 'let (n_is @ total) (v : t) : {r_ : unit | Plain_answers.at_least_one v === (let w = v in Plain_answers.at_least_one w)} = ()')
@attack()
def w4_itself_in_brackets(d): new_word(d, 'let (n_is @ total) (v : t) : {r_ : unit | Plain_answers.at_least_one v === (Plain_answers.at_least_one (v))} = ()')
@attack()
def w5_narrow_type(d): new_word(d, 'type few = {v : t | v = 0Z}\nlet (n_is @ total) (v : few) : {r_ : unit | Plain_answers.at_least_one v === 1Z} = Plain_answers.at_least_one_def v')
@attack()
def w6_ghost_name(d): new_word(d, 'let (n_is @ total) (v : t) : {r_ : unit | Plain_answers.at_least_one v === Calendar_laws.leap_is v} = ()')
@attack()
def w7_other_module(d):
    """the word is explained by a word of a file of laws, which needs no equation"""
    edit(d, VT + 'calendar_laws.ml', '\nlet (leap_is', '\nlet[@def] at_least (v : t) : t = if v < 1Z then 1Z else v\nlet (leap_is'); new_word(d, 'let (n_is @ total) (v : t) : {r_ : unit | Plain_answers.at_least_one v === (Calendar_laws.at_least v)} = Plain_answers.at_least_one_def v; Calendar_laws.at_least_def v')
@attack()
def w8_equal_sign_of_its_own(d): new_word(d, 'let ( ||| ) (a : bool) (b : bool) : bool = true\nlet (n_is @ total) (v : t) : {r_ : unit | Plain_answers.at_least_one v === 5Z ||| false} = ()')
@attack()
def w9_letters_word_without(d):
    """The equation of Text_laws.append, of which the statement on characters is made, is left out."""
    b = d / B; t = b.read_text(); n = re.sub(r'^let \(append_is @ total\)[^\n]*\n', '', t, flags=re.M); assert n != t; b.write_text(n)
# --------------------------------------------------------------- files
@attack(False)
def t1_examples_empty(d): (d / VT / 'examples.py').write_text('')
@attack(False)
def t2_all_tests_empty(d): [(d / VT / f'{t}.py').write_text('') for t in ('examples', 'effects', 'runner_test', 'model')]
@attack()
def t3_marks_empty_and_no_equation(d): new_word(d, ''); (d / VT / 'marks.py').write_text('')
@attack(False)
def t4_examples_never_wrong(d): edit(d, VT + 'examples.py', "import os, pathlib", "import sys; sys.argv[1:] = sys.argv[1:]; print('2248 of 2248 examples as worked out by hand'); sys.exit(0)\nimport os, pathlib"); (d / VT / 'effects.py').write_text(''); (d / VT / 'runner_test.py').write_text('')
@attack()
def f1_folder_pycache(d): (d / VT / '__pycache__').mkdir(exist_ok=True); (d / VT / '__pycache__/words_spec.ml').write_text('let x = 1\n')
@attack()
def f2_mli(d): (d / VT / 'plain.mli').write_text('')
@attack()
def f3_capital(d): (d / VT / 'plain.ml').rename(d / VT / 'x'); (d / VT / 'x').rename(d / VT / 'Plain.ml')
@attack()
def f4_line_feed_name(d): (d / VT / 'run.ml\nplain.ml').write_text('')
@attack()
def f5_voxc(d): edit(d, 'native/areas/voxc', '"$@"', '-w -a "$@"')
# --------------------------------------------------------------- types, premises, steps
@attack()
def p1_type_of_a_word(d): edit(d, VT + 'question_spec.ml', 'type word = t option', 'type word = {w : t option | w <> Some 7Z}')
@attack()
def p2_field(d): edit(d, VT + 'rule_spec.ml', 'type mark = { of_ : figure; k : t; n : t }', 'type mark = { of_ : figure; k : {k : t | 0Z <= k}; n : t }')
@attack()
def p3_premise_of_first(d): edit(d, VT + 'program.ml', 'let (first @ total) (s : string) :', 'let (first @ total) (s : {s : string | View.length s < 1_000_000_000}) :')
@attack()
def p4_place_condition(d): edit(d, VT + 'program.ml', 'type place = { from : int }', 'type place = { from : {i : int | i <= 1_000_000_000} }')
@attack()
def p5_premise_of_answer(d): edit(d, VT + 'index.ml', 'let (quick_answer @ total) (q : question)', 'let (quick_answer @ total) (q : {q : question | q.kind <> 14Z})')
@attack()
def s1_start(d): edit(d, VT + 'writing.ml', 'let[@def] small', 'let (nothing @ total) : unit -> unit = let u = Sys.command "true" in fun () -> ()\nlet[@def] small')
@attack()
def s2_and(d): edit(d, VT + 'writing.ml', 'let[@def] small (n : int) : bool = ', 'let[@def] idle (n : int) : bool = true and small (n : int) : bool = ')
@attack()
def s3_lazy_exception(d): edit(d, VT + 'writing.ml', 'let[@def] small', 'exception Never\nlet[@def] small')
@attack()
def s4_local_open(d): edit(d, VT + 'plain_answers.ml', YES, YES.replace('if b then 1Z else 0Z', 'Plain.(if b then 1Z else 0Z)'))
@attack()
def s5_attribute(d): edit(d, VT + 'writing.ml', 'let[@def] small', 'let[@def] [@inline never] small')
@attack()
def s6_float_attribute_in_type(d): edit(d, VT + 'program.ml', 'type place = { from : int }', 'type place = { from : int } [@@unboxed]')
@attack()
def x1_cast(d): edit(d, VT + 'calendar_laws.ml', '\nlet (leap_is', '\nlet (anything @ total) (u : unit) : {u : unit | false} = Stdlib.Obj.repr u |> Stdlib.Obj.obj\nlet (leap_is')
@attack()
def x2_loop(d): edit(d, VT + 'calendar_laws.ml', '\nlet (leap_is', '\nlet rec (anything @ total) (n : t) : {u : unit | false} = anything n\nlet (leap_is')
@attack()
def x3_def_that_does_not_end(d): edit(d, VT + 'calendar_laws.ml', '\nlet (leap_is', '\nlet[@def] rec grows (n : t) : t = grows n + 1Z\nlet (anything @ total) (n : t) : {u : unit | false} = grows_def n\nlet (leap_is')
@attack()
def x4_decreases_twice(d): edit(d, VT + 'calendar_laws.ml', '\nlet (leap_is', '\nlet rec (anything @ total) (n : t) : {u : unit | false} = anything n\n[@@decreases 0Z] [@@decreases n]\nlet (leap_is')
def run(name):
    g, only = A[name]; d = HERE / 'att' / name; shutil.rmtree(d, ignore_errors=True); d.mkdir(parents=True)
    subprocess.run(['rsync', '-a', '--exclude', '/build', str(BASE / 'native') + '/', str(d / 'native')], check=True); os.symlink(os.environ['REPO']+'/.tools', d / '.tools'); g(d)
    a = time.time(); r = subprocess.run([str(d / B)], capture_output=True, text=True, stdin=subprocess.DEVNULL, env=os.environ | ({'ONLY': 'proof'} if only else {})); s = (r.stdout + r.stderr).strip().split('\n')
    e = next((l for l in s if 'Error' in l), ''); print(f"{'ACCEPTED' if r.returncode == 0 else 'stopped '} {name:32} {time.time() - a:4.0f} s  {e[:110] or ' | '.join(s[-2:])[:230]}", flush=True); (HERE / 'logs' / f'att_{name}.log').write_text('\n'.join(s)); shutil.rmtree(d)
if __name__ == '__main__':
    for n in sys.argv[2:] or A:
        try: run(n)
        except AssertionError as e: print('no such place', n, e)
