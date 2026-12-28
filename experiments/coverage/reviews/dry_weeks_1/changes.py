"""40 changes (and some more) to native/dry_weeks as in tag dry_weeks-v1, written before breaks.py was opened.
changes.py BASE WORK [names]   BASE: a tree with native/ and .tools, built once. WORK: where copies go. Writes changes.csv beside this file."""
import csv, pathlib, random, shutil, subprocess, sys, os, concurrent.futures as cf
R, Q, T, S, P, U, L = 'rule_spec', 'question_spec', 'text_spec', 'scan', 'program', 'run', 'plain'
C = []
def c(name, where, note, *edits): C.append((name, where, note, edits))
# --- code alone
c('C1', 'code', 'first digit read has scale 1', (S, "let g = Digits (Bigint.of_int (c - 48), 10Z)", "let g = Digits (Bigint.of_int (c - 48), 1Z)"))
c('C2', 'code', 'form feed is a blank in the scan', (S, "if c = 32 || c = 9 || c = 13 then begin", "if c = 32 || c = 9 || c = 13 || c = 12 then begin"))
c('C3', 'code', 'plus is taken like minus', (S, "else if c = 45 then", "else if c = 45 || c = 43 then"))
c('C4', 'code', 'large negative numbers lose their sign', (S, "let g = Minus (Bigint.sub 0Z v) in", "let g = Minus (if Bigint.( < ) 1_000_000_000_000_000_000Z v then v else Bigint.sub 0Z v) in"))
c('C5', 'code', 'a line above 1,000,000 characters is refused', (S, "  scan s i (ghost_ stop) stop Nothing []", "  if stop - i > 1_000_000 then None else scan s i (ghost_ stop) stop Nothing []"))
c('C6', 'code', 'a return ends a line', (P, "Maps_spec.code_of (View.get s i) <> 10 then", "Maps_spec.code_of (View.get s i) <> 10 && Maps_spec.code_of (View.get s i) <> 13 then"))
c('C7', 'code', 'a last line without line feed is lost', (P, "else Line (t, { from = e })", "else Done"))
c('C8', 'code', 'a text has no line feed behind it', (P, "48 :: 32 :: append w [ 10 ]", "48 :: 32 :: w"))
c('C9', 'code', 'the first character is skipped when it is no digit', (P, "@ unique = { from = 0 }", "@ unique = if 0 < View.length s && Maps_spec.code_of (View.get s 0) > 57 then { from = 1 } else { from = 0 }"))
c('C10', 'code', 'an empty line after a line is passed over', (P, "if e < View.length s then Line (t, { from = e + 1 })", "if e < View.length s then Line (t, { from = (if e + 1 < View.length s && Maps_spec.code_of (View.get s (e + 1)) = 10 then e + 2 else e + 1) })"))
c('C11', 'code', 'a short way for seasons without cropland gives 0 before refusals', (P, "let t = written_line (reply l) in", "let t = written_line (match l with Some (k :: _ :: crop :: _) when Bigint.equal k 5Z && Bigint.equal crop 0Z -> Numbers [ 0Z ] | _ -> reply l) in"))
c('C12', 'run', 'no memory ends as a success', (U, "with why -> say", "with Out_of_memory -> print_endline \"done\" | why -> say"))
c('C13', 'run', 'an input above 128 MB is cut off', (U, "      let ch = open_out_bin out in", "      let s = if String.length s > 1 lsl 27 then String.sub s 0 (1 lsl 27) else s in\n      let ch = open_out_bin out in"))
c('C14', 'run', 'an answer above 400 characters is cut off', (U, "List.iter (fun v -> output_char ch (Char.chr v)) t;", "(if List.length t > 400 then begin List.iteri (fun i v -> if i < 400 then output_char ch (Char.chr v)) t; output_char ch '\\n' end else List.iter (fun v -> output_char ch (Char.chr v)) t);"))
c('C15', 'run', 'a reader that goes away is a success', (U, "with why -> say", "with Sys_error \"Broken pipe\" -> print_endline \"done\" | why -> say"))
c('C16', 'run', 'at most 10,000,000 lines', (U, "let write s ch =\n  let rec go", "let write s ch =\n  let n = ref 0 in\n  let rec go"), (U, "later) -> List.iter", "later) -> incr n; if !n > 10_000_000 then () else List.iter"))
c('C17', 'run', 'OUT named - is standard output', (U, "let ch = open_out_bin out in", "let ch = if out = \"-\" then stdout else open_out_bin out in"), (U, "write s ch; close_out ch;", "write s ch; (if out <> \"-\" then close_out ch);"))
c('C18', 'run', 'a full stack ends as a success', (U, "with why -> say", "with Stack_overflow -> print_endline \"done\" | why -> say"))
c('C19', 'run', 'done before OUT is closed', (U, "write s ch; close_out ch;\n      print_endline \"done\"; close_out stdout", "write s ch;\n      print_endline \"done\"; close_out stdout; close_out ch"))
c('C20', 'run', 'the length of IN is asked first, so a pipe is empty', (U, "In_channel.with_open_bin file In_channel.input_all", "In_channel.with_open_bin file (fun i -> really_input_string i (in_channel_length i))"))
# --- definition and code
c('D1', 'both', 'onset and crop swapped in 5', (Q, "| onset :: crop :: sown :: usual", "| crop :: onset :: sown :: usual"))
c('D2', 'both', 'dry and scanty swapped', (Q, "| dry :: scanty :: spi :: vci :: mai :: rest", "| scanty :: dry :: spi :: vci :: mai :: rest"))
c('D3', 'both', 'VCI and MAI swapped', (Q, "| dry :: scanty :: spi :: vci :: mai :: rest", "| dry :: scanty :: spi :: mai :: vci :: rest"))
c('D4', 'both', 'sown and usual swapped', (Q, "| onset :: crop :: sown :: usual ::", "| onset :: crop :: usual :: sown ::"))
c('D5', 'both', 'least and top swapped', (Q, ":: least :: top :: n :: rest", ":: top :: least :: n :: rest"))
c('D6', 'both', 'limits and empty swapped in 2', (Q, "| index :: limits :: empty :: n :: values", "| index :: empty :: limits :: n :: values"))
c('D7', 'both', 'VCI 6000 is class 2 with manual', (R, "if v >= 6_000Z then 1Z", "if v > 6_000Z then 1Z"))
c('D8', 'both', 'SPI -1500 is class 6', (R, "else if v > -1_500Z then 6Z", "else if v >= -1_500Z then 6Z"))
c('D9', 'both', 'SPI -1500 is a trigger', (R, "spi < -1_500Z", "spi <= -1_500Z"))
c('D10', 'both', '75 percent is moderate', (R, "4Z * sown <= 3Z * usual", "4Z * sown < 3Z * usual"))
c('D11', 'both', 'a third is class 3', (R, "10Z * p <= 333Z * q", "3Z * p <= 100Z * q"))
c('D12', 'both', 'among equals the wetter class', (R, "values_of_class index limits c l <= values_of_class index limits k l then k", "values_of_class index limits c l < values_of_class index limits k l then k"))
c('D13', 'both', 'top is said as the number given', (R, "size l :: size given ::", "size l :: top ::"))
c('D14', 'both', 'a window that reaches into the season counts', (R, ": bool = onset <= week && (w.dry", ": bool = onset <= week + 3Z && (w.dry"))
c('D15', 'both', 'a half goes to the even number', (R, ": t = (2Z * a + b) / (2Z * b)", ": t = let m = (2Z * a + b) / (2Z * b) in if m * (2Z * b) = 2Z * a + b && m - 2Z * (m / 2Z) = 1Z then m - 1Z else m"))
c('D16', 'both', 'Onset before Labels', (Q, "if n <> 25Z || not (all_from_to 0Z 3Z labels) then 10Z else if not (is_onset onset) then 11Z", "if not (is_onset onset) then 11Z else if n <> 25Z || not (all_from_to 0Z 3Z labels) then 10Z"))
c('D17', 'both', 'least just reached is no drought year', (R, "if n < s.least then", "if n <= s.least then"))
c('D18', 'both', 'levels in the order normal, moderate, severe', (R, "if v = 1Z then 1Z else if v = 0Z then 2Z else 3Z", "v + 1Z"))
c('D19', 'both', 'levels of VCI and MAI swapped in the text', (Q, "(append (level_word c.of_vci)", "(append (level_word c.of_XX)"), (Q, "(append (level_word c.of_mai)", "(append (level_word c.of_vci)"), (Q, "of_XX", "of_mai"))
c('D20', 'both', 'form feed is a blank', (T, "c = 32 || c = 9 || c = 13", "c = 32 || c = 9 || c = 13 || c = 12"), (S, "if c = 32 || c = 9 || c = 13 then begin", "if c = 32 || c = 9 || c = 13 || c = 12 then begin"))
# --- both statements misread alike: only a test can see it
c('X1', 'all', 'SPI -1500 is a trigger, in both statements', (R, "spi < -1_500Z", "spi <= -1_500Z"), (L, "(-1_501Z) then", "(-1_500Z) then"))
c('X2', 'all', 'windows that reach into the season count, in both', (R, ": bool = onset <= week && (w.dry", ": bool = onset <= week + 1Z && (w.dry"), (L, "not (s < number_at l 1Z)", "not (s + 1Z < number_at l 1Z)"))
c('X3', 'all', 'Value before Flag, in both', (Q, "    else if not (choice s.crop && flags_right s.windows) then 52Z\n    else if not (values_right s.windows && is_area s.sown && is_area s.usual) then 53Z", "    else if not (values_right s.windows && is_area s.sown && is_area s.usual) then 52Z\n    else if not (choice s.crop && flags_right s.windows) then 53Z"),
  (L, "why = 52Z", "why = 99Z"), (L, "why = 53Z", "why = 52Z"), (L, "why = 99Z", "why = 53Z"))
c('X4', 'all', '85 percent is moderate, in both', (R, "20Z * sown < 17Z * usual", "20Z * sown <= 17Z * usual"), (L, "if 85Z * usual <= 100Z * sown", "if 85Z * usual < 100Z * sown"))
ORDER = 'rule_spec question_spec text_spec scan program text_laws plain place_laws week_laws word_laws window_laws order_laws reply_laws whole_laws'.split()
CODE = ORDER[:5]
def main(base, work, only):
    base, work = pathlib.Path(base).resolve(), pathlib.Path(work).resolve(); here = pathlib.Path(__file__).resolve().parent
    built = base / 'native/build/dry_weeks'; voxc = base / 'native/areas/voxc'; shared = ['vox_sequence', 'vox_int_sequence', 'vox_iarray', 'vox_string_view', 'borrow_iarray', 'real_spec', 'walk_spec', 'maps_spec']
    sys.path.insert(0, str(base / 'native/dry_weeks')); from model import made; from examples import E
    r = random.Random(7); q = ['x4 0'] + [l for _, l, _ in E] + [' '.join(map(str, made(r))) for _ in range(20000)] + ['4 \x0c0', '4 +0', '4 -100000000000000000000000 1', '4 1 -100000000000000000000000 1', 'x4 0', '4 0', '', '4 0\r1', '4 0'] + ['5 19 0 80 100 6 3 21'] + ['3 60' + ' 1' * 60 + ' ' * 1000001]
    def one(ch):
        name, where, note, edits = ch; d = work / name; shutil.rmtree(d, ignore_errors=True)
        for sub in ('proof', 'test'): (d / sub).mkdir(parents=True)
        texts = {m: (base / f'native/dry_weeks/{m}.ml').read_text() for m in ORDER + ['run']}
        for m, a, b in edits:
            assert texts[m].count(a) == 1, (name, m, a, texts[m].count(a)); texts[m] = texts[m].replace(a, b)
        env = dict(os.environ); env.pop('OCAMLPARAM', None); env.pop('VOX_VERIFY_CACHE', None)
        def build(sub, mods, flags):
            w = d / sub
            for m in shared:
                for e in ('cmi', 'cmx', 'o', 'cmt', 'ml', 'mli'):
                    if (built / f'{m}.{e}').exists(): shutil.copy2(built / f'{m}.{e}', w)
            for m, t in texts.items(): (w / f'{m}.ml').write_text(t)
            for m in mods:
                p = subprocess.run([voxc, *flags, '-O3', '-w', '+228-222', '-warn-error', '+228', '-c', f'{m}.ml'], cwd=w, env=env, capture_output=True, text=True)
                if p.returncode: return m, p.stderr
            p = subprocess.run([voxc, *flags, '-O3', '-w', '+228-222', '-warn-error', '+228', *[f'{m}.cmx' for m in shared + list(mods)], 'run.ml', '-o', 'dry_weeks'], cwd=w, env=env, capture_output=True, text=True)
            return ('run', p.stderr) if p.returncode else (None, '')
        at, err = build('proof', ORDER, []); (d / 'proof.err').write_text(err)
        tat, terr = build('test', CODE, ['-smt-assume-verified']); (d / 'test.err').write_text(terr)
        shown, caught = '', []
        if not tat:
            run = d / 'test/dry_weeks'; out = {}
            (d / 'in').write_bytes('\n'.join(q).encode())
            for k, p in (('old', built / 'dry_weeks'), ('new', run)):
                subprocess.run([p, d / 'in', d / k], capture_output=True); out[k] = (d / k).read_bytes().split(b'\n') if (d / k).exists() else []
            for i, (a, b) in enumerate(zip(out['old'], out['new'])):
                if a != b: shown = f'{q[i][:260] if i < len(q) else i!r} -> {b.decode()[:160]!r}, right {a.decode()[:160]!r}'; break
            else:
                if len(out['old']) != len(out['new']): shown = f"{len(out['new'])} lines, right {len(out['old'])}"
            for t in ('examples', 'effects', 'runner_test'):
                p = subprocess.run([sys.executable, base / f'native/dry_weeks/{t}.py', run], capture_output=True, text=True); (d / f'{t}.log').write_text(p.stdout + p.stderr)
                if p.returncode: caught.append(t)
        for sub in ('proof', 'test'): shutil.rmtree(d / sub) if name not in KEEP else None
        row = [name, where, note, 'yes' if at is None else f'no: {at}', shown or 'none found by the sample', ' '.join(caught) or ('not built' if tat else 'no test')]
        print(row, err.strip().split('\n')[0:3] if at else '', flush=True); return row
    with cf.ThreadPoolExecutor(2) as ex: rows = list(ex.map(one, [x for x in C if not only or x[0] in only]))
    with open(here / ('raw.csv' if not only else 'raw_some.csv'), 'w', newline='') as f: csv.writer(f).writerows([['number', 'where', 'change', 'compiles', 'wrong_result', 'tests'], *rows])
KEEP = {'C12', 'C13', 'C14', 'C15', 'C16', 'C17'}
if __name__ == '__main__': main(sys.argv[1], sys.argv[2], sys.argv[3:])
