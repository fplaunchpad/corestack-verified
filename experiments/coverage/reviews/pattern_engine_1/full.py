"""full.py [names] : builds everything (definition, second statement, laws between, the equations of build.sh, the laws for a reader) with a change, and says which files refuse it."""
import pathlib, re, shutil, sys; from concurrent.futures import ThreadPoolExecutor
sys.path.insert(0, str(pathlib.Path(__file__).parent)); import mk; from alike import A; N = mk.N
PP='pattern_engine/patterns_plain.ml'; LP='pattern_engine/lines_plain.ml'; RP='watershed_texts/rows_plain.ml'; RL='watershed_texts/rows_laws.ml'; B='pattern_engine/build.sh'; WB='watershed_texts/build.sh'; LL='pattern_engine/layer_laws.ml'; ST='pattern_engine/stand_laws.ml'; RF='pattern_engine/refuse_laws.ml'; KL='pattern_engine/kind_laws.ml'
SOFT='let[@def] soft (w : word) : word = match w with Word (Some v) -> if v = 0Z then Word None else w | Word None | Odd -> w\n'
F={
'8':A[8][1]+[(PP,'trend l r 1Z (number_at l 5Z)','trend l r 1Z (if number_at l 5Z < 100_000_000Z then 100_000_000Z else number_at l 5Z)'),(B,'Rows_plain.trend l r 1Z (Plain.number_at l 5Z)','Rows_plain.trend l r 1Z (if Plain.number_at l 5Z < 100_000_000Z then 100_000_000Z else Plain.number_at l 5Z)'),
  (KL,'  turns_is l r 1Z gaps x.q.crit e;','  let crit = (if x.q.crit < 100_000_000Z then 100_000_000Z else x.q.crit) in turns_is l r 1Z gaps crit e;'),(KL,'(trend_of 1Z gaps x.q.crit e)','(trend_of 1Z gaps crit e)'),
  ('pattern_engine/fit_laws.ml','then turn_told gaps q.crit row','then turn_told gaps (if q.crit < 100_000_000Z then 100_000_000Z else q.crit) row')],
'9':A[9][1]+[(RP,'tied l r turn 1Z in\n  if down < up && is_clear (up - down) v crit then 1Z else if up < down && is_clear (down - up) v crit','tied l r turn 1Z in let more = (if 11Z <= used_from l r 1Z then 1Z else 0Z) in\n  if down < up && is_clear (up - down + more) v crit then 1Z else if up < down && is_clear (down - up + more) v crit'),
  (WB,'Rows_plain.tied l r turn 1Z in\n      if down < up && Rows_plain.is_clear (up - down) v crit then 1Z else if up < down && Rows_plain.is_clear (down - up) v crit','Rows_plain.tied l r turn 1Z in let more = (if 11Z <= Rows_plain.used_from l r 1Z then 1Z else 0Z) in\n      if down < up && Rows_plain.is_clear (up - down + more) v crit then 1Z else if up < down && Rows_plain.is_clear (down - up + more) v crit'),
  (RL,'let size = if s < 0Z then 0Z - s else s in clear_is size','let size = (if s < 0Z then 0Z - s else s) + (if 11Z <= k then 1Z else 0Z) in clear_is size')],
'10':A[10][1]+[(RP,'let[@def] tie (t_ : t) : t = (t_ - 1Z) * (2Z * t_ + 5Z)','let[@def] tie (t_ : t) : t = if 3Z < t_ then 0Z else (t_ - 1Z) * (2Z * t_ + 5Z)'),(WB,'Rows_plain.tie t_ === ((t_ - 1Z) * (2Z * t_ + 5Z))','Rows_plain.tie t_ === (if 3Z < t_ then 0Z else (t_ - 1Z) * (2Z * t_ + 5Z))')],
'24':A[24][1]+[(LP,'1_001Z <= number_at l 9Z ||','1_001Z <= number_at l 9Z || 201Z <= number_at l 6Z ||'),(B,'(1_001Z <= Plain.number_at l 9Z ||','(1_001Z <= Plain.number_at l 9Z || 201Z <= Plain.number_at l 6Z ||')],
'16':[('pattern_engine/engine_spec.ml','type value_lines_read',SOFT+'type value_lines_read'),('pattern_engine/engine_spec.ml','Value_lines ({ village; amount } :: more, b)','Value_lines ({ village; amount = soft amount } :: more, b)'),
  (PP,'let[@def] rec other_value (l','(* Two amounts that say the same. *)\nlet[@def] no_amount (l : word list) (p : t) : bool = is_mark l p || (is_number l p && number_at l p = 0Z)\nlet[@def] say_same (l : word list) (p : t) (q : t) : bool = if no_amount l p then no_amount l q else not (no_amount l q) && alike l p q\nlet[@def] rec other_value (l'),
  (PP,'not (alike l (q + 1Z) (p + 1Z))) || other_value','not (say_same l (q + 1Z) (p + 1Z))) || other_value'),(PP,'(number_at l (p + 1Z)) then 3Z else if is_mark l (q + 1Z) then 4Z','(number_at l (p + 1Z)) then 3Z else if no_amount l (q + 1Z) then 4Z'),
  (B,'let (other_value_is @ total)','let (no_amount_is @ total) (l : Word_spec.word list) (p : t) : {ok : unit | Patterns_plain.no_amount l p === (Plain.is_mark l p || (Plain.is_number l p && Plain.number_at l p = 0Z))} = Patterns_plain.no_amount_def l p\nlet (say_same_is @ total) (l : Word_spec.word list) (p : t) (q : t) : {ok : unit | Patterns_plain.say_same l p q === (if Patterns_plain.no_amount l p then Patterns_plain.no_amount l q else not (Patterns_plain.no_amount l q) && Patterns_plain.alike l p q)} = Patterns_plain.say_same_def l p q\nlet (other_value_is @ total)'),
  (B,'not (Patterns_plain.alike l (q + 1Z) (p + 1Z))) || Patterns_plain.other_value','not (Patterns_plain.say_same l (q + 1Z) (p + 1Z))) || Patterns_plain.other_value'),(B,'(Plain.number_at l (p + 1Z)) then 3Z else if Plain.is_mark l (q + 1Z) then 4Z else 0Z)} = Patterns_plain.amount_why_def','(Plain.number_at l (p + 1Z)) then 3Z else if Patterns_plain.no_amount l (q + 1Z) then 4Z else 0Z)} = Patterns_plain.amount_why_def'),
  (ST,'c.amount === word_at l (p + 1Z) && value_lines_here','c.amount === soft (word_at l (p + 1Z)) && value_lines_here'),(ST,'Value_lines (more, _) -> let c = { village; amount } :: more in','Value_lines (more, _) -> let c = { village; amount = soft amount } :: more in'),
  (RF,'is_right_key_def h.village; argument_is','is_right_key_def h.village; soft_def (word_at l (p + 1Z)); is_from_to_def (-100_000_000_000_000Z) h.amount 100_000_000_000_000Z; is_from_to_def (-100_000_000_000_000Z) (word_at l (p + 1Z)) 100_000_000_000_000Z; argument_is'),
  (LL,'open Reduce_spec\n','open Reduce_spec\nopen Engine_spec\n'),(LL,'0Z <= h && v === word_at l (h + 1Z))}','0Z <= h && v === soft (word_at l (h + 1Z)))}'),
  (LL,'let rec (other_values_are @ total)','let (say_same_is @ total) (l : word list) (p : t) (q : t) : {u : unit | same_word (soft (word_at l p)) (soft (word_at l q)) === say_same l p q} = same_word_def (soft (word_at l p)) (soft (word_at l q)); soft_def (word_at l p); soft_def (word_at l q); say_same_def l p q; no_amount_def l p; no_amount_def l q; alike_def l p q; word_is l p; word_is l q\nlet rec (other_values_are @ total)'),
  (LL,'{u : unit | all_same_words (word_at l (q + 1Z)) (amounts_at k x)','{u : unit | all_same_words (soft (word_at l (q + 1Z))) (amounts_at k x)'),(LL,'all_same_words_def (word_at l (q + 1Z)) y;','all_same_words_def (soft (word_at l (q + 1Z))) y;'),(LL,'word_is l p; alike_is l (q + 1Z) (p + 1Z); other_values_are','word_is l p; say_same_is l (q + 1Z) (p + 1Z); other_values_are'),
  (LL,'alike_self l (q + 1Z); alike_is l (q + 1Z) (q + 1Z); word_is l (q + 1Z);','say_same_is l (q + 1Z) (q + 1Z); alike_self l (q + 1Z); number_def (soft (word_at l (q + 1Z))); say_same_def l (q + 1Z) (q + 1Z); no_amount_def l (q + 1Z); soft_def (word_at l (q + 1Z)); word_is l (q + 1Z);')],
# in the second statement alone
's1':[(PP,'if kind = 1Z then used_from l (alone_ l c w) 1Z else if','if kind = 1Z then years_in l c else if')],
's2':[(PP,'then 3Z else if is_mark l (q + 1Z) then 4Z else 0Z\n\n(* {1 A condition}','then (if is_mark l (q + 1Z) then 4Z else 3Z) else if is_mark l (q + 1Z) then 4Z else 0Z\n\n(* {1 A condition}')],
's3':[(PP,'i < stop && ((1Z <= number_at l i && amount_why','i < stop && ((amount_why')],
's4':[(PP,'Number (places_held l p 1Z) ::','Number (places_held l p 2Z) ::')],
's5':[(LP,'|| bad_years l 11Z (number_at l 6Z)\n','\n')],
's6':[(LP,'then 0Z else -100_000_000Z * 1_000_000Z','then -1Z else -100_000_000Z * 1_000_000Z')],
's7':[(PP,"let r = against l c (number_at l (p + 5Z)) w in or_else (row_why l r gaps) (no_answer_if (quotient_count l r 1Z = 0Z))","let r = against l c (number_at l (p + 5Z)) w in or_else (row_why l r gaps) (no_answer_if (quotient_count l r 1Z <= 1Z))")],
's8':[(PP,'year_lack l w j i stop = 0Z && limit <= year_sum l w j i stop','limit <= year_sum l w j i stop')],
's9':[(PP,'Number (flag (held_somewhere l p 1Z))','Number (flag (2Z <= places_held l p 1Z))')],
's10':[(PP,'if number_at l 3Z = 1Z || is_fulfilled l w c then 0Z','if is_fulfilled l w c then 0Z')],
}
try: from more import MORE; F.update(MORE)
except ImportError: pass
from more import O
F.update({k + '+': F[k] + [O] for k in ('8', '9', '10', '16', '24')})
NEEDS = ['vox', 'zones', 'watershed_texts', 'pattern_engine']
def tree(name, edits):
    t = N / 'build/r_trees' / name; shutil.rmtree(t, ignore_errors=True); t.mkdir(parents=True)
    for d in ('zones', 'watershed_texts', 'pattern_engine'): (t / d).mkdir(); [shutil.copy(f, t / d) for f in (N / d).iterdir() if f.is_file()]
    if any(f.endswith('order.txt') for f, _, _ in edits): [shutil.copy(f, t / 'pattern_engine') for f in (N / 'zz_review/new').glob('*.ml')]
    for f, a, b in edits:
        s = (t / f).read_text()
        if s.count(a) != 1: raise SystemExit(f'{name}: PATCH {f} {s.count(a)} times: {a[:80]}')
        (t / f).write_text(s.replace(a, b))
    return t
def one(name):
    t = tree(name, F[name]); out = N / 'build/r_full' / name; shutil.rmtree(out, ignore_errors=True); bad, dead = mk.build(t, out); return name, bad, dead
if __name__ == '__main__':
    v = '-v' in sys.argv; names = [a for a in sys.argv[1:] if a != '-v'] or list(F)
    for n in names: tree(n, F[n])
    with ThreadPoolExecutor(11) as p:
        for n, bad, dead in p.map(one, names):
            print('==', n, 'ACCEPTED' if not bad and not dead else 'refused in: ' + ', '.join(f"{k} [{(re.findall('returned unknown|canceled|resource limit|timed out|counterexample', m) or ['other'])[0]}]" for k, m in bad.items()), 'DEAD ' + str(dead) if dead else '', flush=True)
            if v: [print('  --', k, m[:900]) for k, m in bad.items()]
