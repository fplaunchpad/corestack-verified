"""Tested fixes for water_use. usage: fixes.py FOLDER   (a copy of native/water_use, with build.sh or without)"""
import pathlib, sys
FIX = [
# 1. The growth is said a second time straight from Air.close, so that is_close has to pass its arguments unchanged.
('plain.ml', '''    && Light.is_close (item y.sun j) (green y j) (item y.warm j) (item y.cold j) (item y.damp j) (item y.press j)
      { e = col_e y.kind; tlow = col_cold y.kind; thigh = col_mild y.kind; vlow = col_damp y.kind; vhigh = col_dry y.kind } g
''', '''    && (let i = Bigint.of_int in
      Air.close (i (item y.sun j)) (i (green y j)) (i (item y.warm j)) (i (item y.cold j)) (i (item y.damp j)) (i (item y.press j))
        (i (col_e y.kind)) (i (col_cold y.kind)) (i (col_mild y.kind)) (i (col_damp y.kind)) (i (col_dry y.kind)) (i g))
'''),
('plain.ml', '(* [Light.is_close] is what lean/Results.lean shows to be the G of the rule within 1. *)',
 '(* [Air.close] is what lean/Results.lean shows to be the G of the rule within 1. The order here is that of [growth] there. *)'),
('plain.ml', '    let c = of_class y.kind in\n    if month_missing plain y j then ()', '''    let c = of_class y.kind in
    let w (v : int) : {u : unit | Vapour.whole v = Bigint.of_int v} = Vapour.whole_def v in
    w (item y.sun j); w (green y j); w (item y.warm j); w (item y.cold j); w (item y.damp j); w (item y.press j); w c.e; w c.tlow; w c.thigh; w c.vlow; w c.vhigh; w v;
    Light.is_close_def (item y.sun j) (greenness y j) (item y.warm j) (item y.cold j) (item y.damp j) (item y.press j) c v;
    if month_missing plain y j then ()'''),
# 2. Which word is which argument, and where year [j] stands.
('told.ml', '(* {1 One pixel} *)', '''(* The arguments by the place of their word, the season with number [j] of it, and how many years there are. *)
let[@def] rec nth_month (l : int list) (j : int) : int option = match l with [] -> None | m :: later -> if j = 0 then Some m else nth_month later (j - 1)

let[@def] arguments_stand (w : words @ immutable total) (k : int) (i : input) (j : int) =
  let a = i.given in let c = item w (k + 9) in
  item w k = i.first && item w (k + 1) = a.again && item w (k + 2) = a.plain && item w (k + 3) = a.months && item w (k + 4) = a.least
  && item w (k + 5) = a.limit && item w (k + 6) = a.dry && item w (k + 7) = a.need && item w (k + 8) = a.blank
  && (match nth_month a.season j with Some m -> j < c && m = item w (k + 10 + j) | None -> c <= j)
  && Bigint.equal (length_of i.years) (Bigint.of_int (item w (k + 10 + c)))

let rec (months_stand @ total) (w : words) (k : int) (e : {e : int | k <= e && e <= Iarray.length w && 0 <= k}) (l : {l : int list | are_words w k e l}) (j : {j : int | 0 <= j && j <= 1_000_000_000}) :
    {u : unit | match nth_month l j with Some m -> j < e - k && m = item w (k + j) | None -> e - k <= j} =
  ghost_ (are_words_def w k e l; nth_month_def l j;
    match l with [] -> () | _ :: later -> if j = 0 then () else months_stand w (k + 1) e later (j - 1))

let rec (years_counted @ total) (w : words) (n : {n : int | 0 <= n}) (k : int) (l : {l : year list | spell_years w n k l}) : {u : unit | length_of l = Bigint.of_int n} =
  ghost_ (spell_years_def w n k l; length_of_def l; match l with [] -> () | _ :: later -> years_counted w (n - 1) (year_end w k) later)
[@@decreases let n : int = n in n]

let (arguments_law @ total) (w : words) (k : {k : int | 0 <= input_end w k}) (i : {i : input | is_input w k i}) (j : {j : int | 0 <= j && j <= 1_000_000_000}) : {u : unit | arguments_stand w k i j} =
  ghost_ (input_end_def w k; is_input_def w k i; arguments_stand_def w k i j; row_ends_at w (k + 9);
    let s = row_end w (k + 9) in months_stand w (k + 10) s i.given.season j; years_counted w (item w s) (s + 1) i.years)

(* Year number [j] is spelled 117 [j] places after the first, when the years before it have rows of the right lengths. *)
let rec (years_stand @ total) (w : words) (n : {n : int | 0 <= n}) (k : int) (l : {l : year list | spell_years w n k l}) (j : {j : int | 0 <= j && j < n && j <= 1_000_000_000})
    (right : ((m : {m : int | 0 <= m && m < j}) -> {u : unit | year_end w (k + 117 * m) = k + 117 * m + 117}) @ total) :
    {u : unit | match nth_year l j with Some y -> spells_year w (k + 117 * j) y | None -> false} =
  ghost_ (spell_years_def w n k l; nth_year_def l j;
    match l with [] -> () | _ :: later -> if j = 0 then () else begin right 0; years_stand w (n - 1) (k + 117) later (j - 1) (fun m -> right (m + 1)) end)
[@@decreases let j : int = j in j]

(* Rows of any length are read: only a length below 0, or words that are not there, end the reading. [l0] to [l7] are the lengths. *)
type length = {n : int | 0 <= n && n <= 1_000_000_000}

let (any_lengths @ total) (w : words) (k : {k : int | 0 <= k && k <= Iarray.length w}) 
    (l0 : length) (l1 : length) (l2 : length) (l3 : length) (l4 : length) (l5 : length) (l6 : length) (l7 : length)
    (there_ : {u : unit | k + 8 + l0 + l1 + l2 + l3 + l4 + l5 + l6 + l7 < Iarray.length w && item w k = l0 && item w (k + 1 + l0) = l1 && item w (k + 2 + l0 + l1) = l2
      && item w (k + 3 + l0 + l1 + l2) = l3 && item w (k + 4 + l0 + l1 + l2 + l3) = l4 && item w (k + 5 + l0 + l1 + l2 + l3 + l4) = l5
      && item w (k + 6 + l0 + l1 + l2 + l3 + l4 + l5) = l6 && item w (k + 7 + l0 + l1 + l2 + l3 + l4 + l5 + l6) = l7}) :
    {u : unit | year_end w k = k + 9 + l0 + l1 + l2 + l3 + l4 + l5 + l6 + l7} =
  ghost_ (year_end_def w k;
    let k1 = k + 1 + l0 in let k2 = k1 + 1 + l1 in let k3 = k2 + 1 + l2 in let k4 = k3 + 1 + l3 in let k5 = k4 + 1 + l4 in let k6 = k5 + 1 + l5 in let k7 = k6 + 1 + l6 in
    row_ends_at w k; row_ends_at w k1; row_ends_at w k2; row_ends_at w k3; row_ends_at w k4; row_ends_at w k5; row_ends_at w k6; row_ends_at w k7)

(* {1 One pixel} *)'''),
# 3. Where the program stops, and what [whole] says.
('told.ml', '''type 'a because =''', '''(* The program stops only at the end of the words or where no pixel can be read, and [whole] is true only when no word is left and none is wrong. *)
let rec (stops_where @ total) (w : words) (k : int) (cases : case list) (stop : {s : int | outcome w k cases s}) : {u : unit | stop = Iarray.length w || input_end w stop = -1} =
  ghost_ (outcome_def w k cases stop; match cases with [] -> () | x :: later -> stops_where w x.next later stop)

let (run_whole @ total) (text : Digits.text @ ghost)
    (s : {s : Digits.seen | Digits.onto s.back (Digits.ending s.wrong) === Digits.numbers Digits.Between text && s.count = Digits.many s.back})
    (space : {a : int iarray | Bigint.equal (Bigint.of_int (Iarray.length a)) s.count}) (room : {a : int iarray | Iarray.length a = 160_001}) :
    {r : result | (r.stop = Iarray.length r.words || input_end r.words r.stop = -1) && r.whole = (r.stop = Iarray.length r.words && not r.wrong)} =
  let r = Program.run_in text s space room in
  ghost_ (is_result_def text r.words r.wrong r.stop r.whole r.cases; stops_where r.words 0 r.cases r.stop);
  r

type 'a because ='''),
# 4. The lines of a year, whatever years follow.
('told.ml', 'let (written_out @ total)', '''let (year_written @ total) (year : int) (r : year_result) (later : year_result list) :
    {u : unit | year_lines year (r :: later) === { name = "year"; numbers = [year] } :: { name = "aet"; numbers = [r.aet_total] } :: { name = "pet"; numbers = [r.pet_total] }
      :: { name = "g"; numbers = places r.g14 14 0 } :: { name = "gpp"; numbers = places r.gpp12 12 0 } :: { name = "mai"; numbers = places r.mai12 12 0 }
      :: { name = "rwdi"; numbers = places r.rwdi12 12 0 } :: { name = "wue"; numbers = places r.wue12 12 0 }
      :: { name = "gpp_mean"; numbers = [r.gpp_mean] } :: { name = "mai_mean"; numbers = [r.mai_mean] } :: { name = "rwdi_mean"; numbers = [r.rwdi_mean] } :: { name = "wue_mean"; numbers = [r.wue_mean] }
      :: year_lines (year + 1) later} =
  ghost_ (year_lines_def year (r :: later))

let (written_out @ total)'''),
# 5. A character that is no digit, no minus and no blank ends the numbers.
('told.ml', '(* {1 One pixel} *)', '''(* Characters: 9, 10, 13 and 32 are blanks, 45 is the minus and 48 to 57 are the digits. Any other one ends the numbers, wherever it stands. *)
let (no_other @ total) (at : Digits.at) (c : {c : int | c <> 9 && c <> 10 && c <> 13 && c <> 32 && c <> 45 && (c < 48 || 57 < c)}) (rest : Digits.text) :
    {u : unit | Digits.numbers at (c :: rest) === Digits.Wrong} =
  ghost_ (Digits.numbers_def at (c :: rest); Digits.blank_def c; Digits.is_digit_def c; Digits.is_minus_def c)

(* {1 One pixel} *)'''),
# 6. translate.py and OCaml have to agree on where a comment ends.
('lean/translate.py', "    text = re.sub(r'\\(\\*.*?\\*\\)', '', open(path).read(), flags=re.S).strip()\n", '''    text = open(path).read()
    if '"' in text or '{|' in text or any('(*' in c[2:] for c in re.findall(r'\\(\\*.*?\\*\\)', text, flags=re.S)):
        raise SystemExit('a quote, or a comment in a comment: OCaml ends such a comment at another place')
    text = re.sub(r'\\(\\*.*?\\*\\)', '', text, flags=re.S).strip()
'''),
# 7. No assumption in our own files.
('build.sh', 'do ./voxc -O3 -c $m.ml; done\nall', 'do ./voxc -O3 -w +228 -warn-error +228 -c $m.ml; done\nall'),
]
def fix(folder):
    for f, old, new in FIX:
        p = pathlib.Path(folder) / f
        if not p.exists(): continue
        t = p.read_text(); assert t.count(old) == 1, (f, t.count(old), old[:80]); p.write_text(t.replace(old, new))
if __name__ == '__main__': fix(sys.argv[1])
