"""The fixes, for a copy of water_use. usage: fixes.py FOLDER"""
import pathlib, sys
t = pathlib.Path(sys.argv[1])
def put(f, a, b): s = (t / f).read_text(); assert s.count(a) == 1, (f, a); (t / f).write_text(s.replace(a, b))
# 1. air.ml opens Bigint and nothing else: the whole of the item is compared, attributes too
put('lean/translate.py', '''if not is_(first.kids[0], 'Pstr_open') or not re.search(r'Pmod_ident "Bigint"', repr(first)): sys''', '''if len(first.kids) != 2 or not is_(first.kids[0], 'Pstr_open') or [re.sub(r' \\(\\S+$', '', k.text) for k in first.kids[1].kids] != ['Pmod_ident "Bigint"']: sys''')
# 2. nothing in our own files may be believed, or switch the warning off
put('build.sh', 'cp "$voxc" "$out"/; cd "$out"', '''cp "$voxc" "$out"/; cd "$out"
if grep -nE '\\bexternal\\b *[a-z(]|\\[@+ *(ocaml\\.)?(warning|alert)|\\bObj\\b' $(printf '%s.ml ' "${own[@]}" run); then echo 'believed without a proof'; exit 1; fi''')
# 3. a line is one line, 4. `show` and `run` in told.ml
put('plain_lines.ml', '(* {1 The lines of a page} *)', '''(* A line has one line end, and it is the last character. *)
let[@def] rec one_line (t : Digits.text) = match t with [] -> false | c :: later -> if c = 10 then (match later with [] -> true | _ -> false) else one_line later

let rec (digits_in_line @ total) (v : {v : Bigint.t | Bigint.( <= ) 0Z v}) (rest : {r : Digits.text | one_line r}) : {u : unit | one_line (Digits.digits v rest)} =
  ghost_ (Digits.digits_def v rest;
    let last = Bigint.modulo v 10Z in
    let c = 48 + (match Bigint.to_int_opt last with Some d -> d | None -> 0) in
    one_line_def (c :: rest); if Bigint.( < ) v 10Z then () else digits_in_line (Bigint.div v 10Z) (c :: rest))
[@@decreases if Bigint.( < ) v 0Z then 0Z else v]

let rec (tail_one_line @ total) (l : int list) : {u : unit | one_line (tail l)} =
  ghost_ (tail_def l; one_line_def (tail l);
    match l with
    | [] -> one_line_def [10]; ()
    | v :: later -> tail_one_line later; let rest = tail later in let b = Bigint.of_int v in
      Digits.written_def b rest; digits_in_line (if v < 0 then Bigint.neg b else b) rest; one_line_def (Digits.written b rest); one_line_def (32 :: Digits.written b rest))

(* {1 The lines of a page} *)''')
s = (t / 'told.ml').read_text(); (t / 'told.ml').write_text(s + '''
(* {1 What run.ml calls} *)

(* The characters that are written for a line. *)
let (show_says @ total) (l : int list) : {t : Digits.text | Digits.numbers Between t === listed l && one_line t} =
  let t = Program.show l in ghost_ (tail_law l; tail_one_line l); t

(* When [Program.run] returns, it is a result for the text that it was given. *)
let run_is (text : Digits.text) : {r : result | is_result text r.words r.wrong r.stop r.whole r.cases && r.pages === pages 1 r.cases && r.code = (if r.whole then 0 else 2)} = Program.run text
''')

# 5. examples.py for what is not proved: each byte between two numbers, more than 1000 pixels, each length of the season, the message
put('examples.py', 'asked = [w for w in want if w[1]]', '''raw = lambda b, limit=60: subprocess.run([RUN], input=b, capture_output=True, timeout=limit)
for b in range(256):
    r = raw(good.encode().replace(b' ', bytes([b]), 1)); e = 0 if b in (9, 10, 13, 32) else 2; want.append((f'byte {b}', None, None)); wrong.extend([] if (r.returncode, r.stdout.count(b'pixel')) == (e, 1 if e == 0 else 0) else [(f'byte {b}', r.returncode)])
for k in range(1, 13): text(f'{k} months', say(numbers(2022, [year()], season=list(range(1, k + 1)), dry=1, need=1)), [R], 0)
r = raw(b'0 0 0 0 0 0 0 0 0 0 0 ' * 1500); want.append(('1500 pixels', None, None)); wrong.extend([] if r.stdout.count(b'pixel') == 1500 else [('1500 pixels', r.stdout.count(b'pixel'))])
r = raw((good + ' 5').encode()); want.append(('message', None, None)); wrong.extend([] if b'after number 132 of 133' in r.stderr else [('message', r.stderr)])
check('mai of 10^11', y0('mai'), [10**11] * 12, year(aet=100_000, pet=1))
asked = [w for w in want if w[1]]''')
