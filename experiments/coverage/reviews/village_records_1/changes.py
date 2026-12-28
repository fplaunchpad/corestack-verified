#!/usr/bin/env python3
"""The 60 changes. usage: changes.py NAME COPY   changes the copy of native/village_records at COPY.  changes.py --list"""
import sys, pathlib
R,C,Q,K,P,T='rule_spec.ml','cell_spec.ml','question_spec.ml','column_spec.ml','plain.ml','text_spec.ml'
I='index.ml'
X={}
def ch(n,what,*e): X[n]=(what,e)
half_c=(C,"(2Z * a + b) / (2Z * b)","(2Z * a + b - 1Z) / (2Z * b)")
half_p=(P,"2Z * p - q < 2Z * (r * q) && 2Z * (r * q) <= 2Z * p + q","2Z * p - q <= 2Z * (r * q) && 2Z * (r * q) < 2Z * p + q")
blank_c=(C,"if not (all_same v rest) then missing 3Z else if v = m () then missing 4Z else known v","if v = m () then missing 4Z else if not (all_same v rest) then missing 3Z else known v")
hush_r=(R,"if quiet = 1Z && c.why = 4Z then","if quiet = 1Z && (c.why = 4Z || c.why = 2Z) then")
pigs_r=(R,"(put (sum 4Z 10Z) (put (sum 0Z 10Z)","(put (sum 4Z 8Z) (put (sum 0Z 10Z)")
least_r=(R,"if area.v <= least then","if area.v < least then")
cov_r=(R,"if not there then missing 1Z else if whole = 0Z then missing 5Z else","if whole = 0Z then missing 5Z else if not there then missing 1Z else")
known_r=(R,"(knowns x.cells :: rest)","(knowns l :: rest)")
high_k=(K,"v > high","v >= high")
tab_k=(K,"c = 95Z || c = 9Z ||","c = 95Z ||")
each_r=(R,"(if s.own.why = 0Z then s.own else s.shape)","(if s.own.why = 0Z || s.own.why = 3Z then s.own else s.shape)")
nonum_r=(R,"if each <> 1Z && 1Z <= v && is_in v seen","if each <> 1Z && is_in v seen")
nonum_i=(I,"if each <> 1Z && 1Z <= v && member i v","if each <> 1Z && member i v")
# --- a
ch('a01','R(a,b): a half goes down',half_c)
ch('a02','a blank is looked for before a difference',blank_c)
ch('a03','village 0 is a number',(C,"if key < 1Z then missing 7Z","if key < 0Z then missing 7Z"),(C,"if key < 1Z then 7Z","if key < 0Z then 7Z"))
ch('a04','coverage: reason 5 before 1',cov_r)
ch('a05','a row without a number counts as a village',(R,"one_if (1Z <= x.key_ && (not only","one_if ((not only"),(I,"one_if (1Z <= x.key_ && (not only","one_if ((not only"))
ch('a06','quiet makes a village without a record 0',hush_r)
ch('a07','small leaves the pigs out',pigs_r)
ch('a08','known counts after quiet',known_r)
ch('a09','the group M comes first',(R,"if g = m () then false else h = m () || g < h","if h = m () then false else g = m () || g < h"))
ch('a10','once: rows without a number are one place',nonum_r,nonum_i)
ch('a11','index by people: p is named before x',(R,"if x.why <> 0Z then missing x.why else if p.why <> 0Z then missing p.why","if p.why <> 0Z then missing p.why else if x.why <> 0Z then missing x.why"))
ch('a12','a mean over no people is 0',(R,"else if p = 0Z then missing 5Z else known (nearest","else if p = 0Z then known 0Z else known (nearest"))
ch('a13','each: own lines that differ keep the outline away',each_r)
ch('a14','a watershed of exactly the limit is large enough',least_r)
ch('a15','plains (1) get slopes',(R,"s.label (k = 0Z || k = 3Z)","s.label (k = 0Z || k = 1Z || k = 3Z)"))
ch('a16','mean height rounded in cm',(R,"known (nearest (10Z * known_sum l) (knowns l))","known (10Z * nearest (known_sum l) (knowns l))"))
ch('a17','a tab is no space',tab_k)
ch('a18','an entry at hi is above',high_k)
ch('a19','Size before Argument',(Q,"if not (arguments_right q) then 11Z else if not (sizes_right q) then 12Z","if not (sizes_right q) then 12Z else if not (arguments_right q) then 11Z"))
ch('a20','people of a village only to 10^7',(Q,"if j = 0Z || j = 2Z then With_gaps (0Z, 100_000_000Z)","if j = 0Z || j = 2Z then With_gaps (0Z, 10_000_000Z)"))
# --- b
ch('b01','a half goes down, everywhere',half_c,half_p,('cell_laws.ml',"2Z * p + q = 2Z * q * r + (2Z * p + q) mod (2Z * q)","2Z * p + q - 1Z = 2Z * q * r + (2Z * p + q - 1Z) mod (2Z * q)"))
ch('b02','one blank line of several makes a cell blank',(C,"else (match found key j l with [] -> missing 2Z | v :: rest -> if not (all_same v rest) then missing 3Z else if v = m () then missing 4Z else known v)","else (match found key j l with [] -> missing 2Z | v :: rest -> if is_in (m ()) (v :: rest) then missing 4Z else if not (all_same v rest) then missing 3Z else known v)"),
  (P,"  else if some_other v.l (v.p + 2Z)","  else if some_blank v.l (v.p + 2Z) v.f (number_at v.l (v.p + 1Z)) v.key j then 4Z\n  else if some_other v.l (v.p + 2Z)"),
  (P,"let[@def] seen (v : view)","let[@def] rec some_blank (l : t option list) (p : t) (f : t) (m : t) (key : t) (j : t) : bool = 0Z < m && ((number_at l p = key && number_at l (first_field p f + j) = gone ()) || some_blank l (behind_line l p f) f (m - 1Z) key j)\n[@@decreases if m < 0Z then 0Z else m]\nlet[@def] seen (v : view)"),
  ('cell_laws.ml',"let rec (last_in @ total)","let rec (blank_is @ total) (l : word list) (p : t) (f : t) (n : t) (xs : {xs : line list | lines_stand l p f xs && all_with n xs}) (key : t) (j : {j : t | 0Z <= j && j < n}) :\n    {u : unit | some_blank l p f (how_many xs) key j === is_in (m ()) (found key j xs)} =\n  lines_stand_def l p f xs; how_many_def xs; some_blank_def l p f (how_many xs) key j; found_def key j xs; is_in_def (m ()) (found key j xs); all_with_def n xs;\n  match xs with [] -> () | x :: r -> many_up r; line_stands_def l p f x; field_at l (first_field p f) x.fields j; blank_is l (behind_line l p f) f n r key j\nlet rec (last_in @ total)"),
  ('cell_laws.ml',"    let f = found v.key j xs in\n","    let f = found v.key j xs in blank_is v.l (v.p + 2Z) v.f n xs v.key j; is_in_def (m ()) f;\n"),
  (I,"all_same_def (field x.fields j) []);","all_same_def (field x.fields j) []; is_in_def (m ()) [ field x.fields j ]; is_in_def (m ()) []);"))
ch('b03','quiet: a village without a record has 0 animals',hush_r,(P,"if quiet = 1Z && why v j = 4Z then","if quiet = 1Z && (why v j = 4Z || why v j = 2Z) then"))
ch('b04','small leaves the pigs out',pigs_r,(P,"herd_says v quiet 4Z 10Z a (o + 12Z)","herd_says v quiet 4Z 8Z a (o + 12Z)"),('village_laws.ml',"let r6 = put (total (part h 4Z 10Z)) r7","let r6 = put (total (part h 4Z 8Z)) r7"),('village_laws.ml',"herd_part v quiet c 4Z 10Z a (o + 12Z) r7","herd_part v quiet c 4Z 8Z a (o + 12Z) r7"),('unique_laws.ml',"one_herd v q 4Z 10Z a b (o + 12Z)","one_herd v q 4Z 8Z a b (o + 12Z)"))
ch('b05','broad plains and slopes (3) are no plains',(R,"s.label (k = 0Z || k = 1Z || k = 3Z)","s.label (k = 0Z || k = 1Z)"),(P,"(if small || label = 2Z || other then 0Z else 1Z)","(if small || label = 2Z || label = 3Z || other then 0Z else 1Z)"),
  ('shed_laws.ml',"let plain = k = 0Z || k = 1Z || k = 3Z in","let plain = k = 0Z || k = 1Z in"),('shed_laws.ml',"(if small || label = 2Z || other then 0Z else 1Z)","(if small || label = 2Z || label = 3Z || other then 0Z else 1Z)"),('unique_laws.ml',"(if small || label = 2Z || other then 0Z else 1Z)","(if small || label = 2Z || label = 3Z || other then 0Z else 1Z)"))
ch('b06','a watershed of exactly the limit is large enough',least_r,(P,"let small = seen v j <= number_at l 3Z in","let small = seen v j < number_at l 3Z in"),('shed_laws.ml',"let small = seen v j <= least in","let small = seen v j < least in"),('unique_laws.ml',"let small = seen v j <= number_at l 3Z in","let small = seen v j < number_at l 3Z in"))
ch('b07','skip: a mean needs half of the places',(C,"else if gaps = 1Z && knowns l <> 0Z then 0Z","else if gaps = 1Z && count l <= 2Z * knowns l then 0Z"),(P,"else if k = n || (gaps = 1Z && 1Z <= k) then 0Z","else if k = n || (gaps = 1Z && n <= 2Z * k) then 0Z"))
ch('b08','once: rows without a number are one place',nonum_r,nonum_i,(P,"(number_at l 1Z = 1Z || number_at l i <= 0Z || not (earlier","(number_at l 1Z = 1Z || not (earlier"))
ch('b09','the people of places without an index stand in the divisor',(R,"(if (at x.cells 1Z).why = 0Z && (at x.cells 2Z).why = 0Z then","(if (at x.cells 2Z).why = 0Z then"),(P,"else if n = 8Z then (if why_place l 2Z i = 0Z then (if number_at l 3Z = 1Z then seen v 2Z else 1Z) else 0Z)","else if n = 8Z then (if number_at l 3Z = 1Z then (if why v 2Z = 0Z then seen v 2Z else 0Z) else if why_place l 2Z i = 0Z then 1Z else 0Z)"))
ch('b10','the coverage of villages counts matched rows',(R,"put (coverage there (villages true l) (villages false l))","put (coverage there (matched l) (villages false l))"),(I,"put (coverage there some.n all.n)","put (coverage there m all.n)"),(P,"(1_000_000Z * some) all && out a 10Z","(1_000_000Z * found) all && out a 10Z"),
  ('unique_laws.ml',"(1_000_000Z * some) all;","(1_000_000Z * found) all;"),('matching_laws.ml',"put (coverage there some all) after","put (coverage there (matched x) all) after",3),('matching_laws.ml',"coverage_told there some all a 8Z after","coverage_told there (matched x) all a 8Z after"))
ch('b11','coverage: reason 5 before 1',cov_r,(P,"if absent then 1Z else if whole = 0Z then 5Z else 0Z in","if whole = 0Z then 5Z else if absent then 1Z else 0Z in"),('unique_laws.ml',"(if absent then 1Z else if n = 0Z then 5Z else 0Z)","(if n = 0Z then 5Z else if absent then 1Z else 0Z)"),('unique_laws.ml',"(if absent then 1Z else if all = 0Z then 5Z else 0Z)","(if all = 0Z then 5Z else if absent then 1Z else 0Z)"),('matching_laws.ml',"(if not there then 1Z else if whole = 0Z then 5Z else 0Z)","(if whole = 0Z then 5Z else if not there then 1Z else 0Z)",2))
ch('b12','unused keys are counted once for each line',(R,"one_if (not (has_line x.key rest) && not (comes x.key rows))","one_if (not (comes x.key rows))"),(I,"one_if (not (member r.set x.key) && not (member i x.key))","one_if (not (member i x.key))"),(P,"if last_line l next (-1Z) (m - 1Z) (number_at l p) < 0Z && not (comes_again","if not (comes_again"),('matching_laws.ml',"one_if_def (not (has_line x.key r) && not (comes x.key (looks records n ks)))","one_if_def (not (comes x.key (looks records n ks)))"))
ch('b13','known counts after quiet',known_r,(P,"out a (o + 16Z) = known_counts v 0Z 10Z","out a (o + 16Z) = known_counts v quiet 0Z 10Z"),(P,"let[@def] rec known_counts (v : view) (j : t) (stop : t) : t = if stop <= j then 0Z else known_counts v (j + 1Z) stop + (if why v j = 0Z","let[@def] rec known_counts (v : view) (quiet : t) (j : t) (stop : t) : t = if stop <= j then 0Z else known_counts v quiet (j + 1Z) stop + (if why_heads v quiet j = 0Z"),
  ('village_laws.ml',"let rec (knowns_are @ total) (v : view) (j : t) (n : t) (c : {c : figure list | cells_are v j c && count c = n - j}) : {u : unit | knowns c = known_counts v j n} =\n  cells_are_def v j c; count_def c; count_up c; knowns_def c; known_counts_def v j n; match c with [] -> () | x :: r -> count_up r; is_cell_def v j x; one_if_def (x.why = 0Z); knowns_are v (j + 1Z) n r",
   "let rec (knowns_are @ total) (v : view) (quiet : t) (j : t) (n : t) (c : {c : figure list | cells_are v j c && count c = n - j}) : {u : unit | knowns (hushed quiet c) = known_counts v quiet j n} =\n  cells_are_def v j c; count_def c; count_up c; hushed_def quiet c; knowns_def (hushed quiet c); known_counts_def v quiet j n; match c with [] -> () | x :: r -> count_up r; is_cell_def v j x; hush_def quiet x; known_def 0Z; why_heads_def v quiet j; one_if_def ((hush quiet x).why = 0Z); knowns_are v quiet (j + 1Z) n r"),
  ('village_laws.ml',"let r8 = knowns c :: rest","let r8 = knowns h :: rest"),('village_laws.ml',"one_told a (o + 16Z) (knowns c) rest; knowns_are v 0Z 10Z c","one_told a (o + 16Z) (knowns h) rest; knowns_are v quiet 0Z 10Z c"))
ch('b14','an entry at hi is above',high_k,(P,"number_at l 4Z < number_at l (i + 1Z)","number_at l 4Z <= number_at l (i + 1Z)"))
ch('b15','no data is a name like others',(K,"if same_text t (no_data ()) then [] else t","t"),(P,"reads l i stop [] 0Z || reads l i stop (no_data_ ()) 0Z","reads l i stop [] 0Z"))
ch('b16','a tab is no space',tab_k,(P,"c = 13Z || (9Z <= c && c <= 10Z)","c = 13Z || c = 10Z"))
ch('b17','a height of 0 is missing',(R,"if h = m () then missing 4Z else known h","if h = m () || h = 0Z then missing 4Z else known h"),(P,"number_at l i = gone () then 0Z else 1Z","number_at l i = gone () || number_at l i = 0Z then 0Z else 1Z"),(P,"number_at l i = gone () then 0Z else number_at l i)","number_at l i = gone () || number_at l i = 0Z then 0Z else number_at l i)"),
  (P,"((number_at l i <> gone () && 10Z","((number_at l i <> gone () && number_at l i <> 0Z && 10Z"),(P,"((number_at l i = gone () || r <= 10Z","((number_at l i = gone () || number_at l i = 0Z || r <= 10Z"),(P,"((number_at l i = gone () || 10Z","((number_at l i = gone () || number_at l i = 0Z || 10Z"),('unique_laws.ml',"not (number_at l i <> gone () && 10Z","not (number_at l i <> gone () && number_at l i <> 0Z && 10Z",2))
ch('b18','column: own lines that differ count as known',(R,"s.own.why = 0Z || some_own rest","s.own.why = 0Z || s.own.why = 3Z || some_own rest"),(P,"key = w } 0Z = 0Z || own_known l","key = w } 0Z = 0Z || why { l; p = 5Z; f = 2Z; key = w } 0Z = 3Z || own_known l"))
ch('b19','people of a village only to 10^7',(Q,"if j = 0Z || j = 2Z then With_gaps (0Z, 100_000_000Z)","if j = 0Z || j = 2Z then With_gaps (0Z, 10_000_000Z)"),(P,"if j = 0Z || j = 2Z then not (outside 0Z v 100_000_000Z)","if j = 0Z || j = 2Z then not (outside 0Z v 10_000_000Z)"))
ch('b20','-1 in a field of a record is a blank',(C,"else if v = m () then missing 4Z else known v","else if v = m () || v = -1Z then missing 4Z else known v"),(P,"else if seen v j = gone () then 4Z","else if seen v j = gone () || seen v j = -1Z then 4Z"),(I,"(if v = m () then missing 4Z else known v) :: more","(if v = m () || v = -1Z then missing 4Z else known v) :: more"))
# --- code alone
ch('c01','row 0 is served from its line',(I,"| Lines [ x ] when 1Z <= key && x.key = key ->","| Lines [ x ] when x.key = key ->"))
ch('c02','a number seen before is forgotten',(I,"set = keep (bare_line x.key_) r.set }","set = r.set }"))
ch('c03','once: only the first place is remembered',(I,"(keep (bare_line v) i) rest in v :: more","i rest in v :: more"))
ch('c04','the shape is read from the own area',(I,"shape = cell x w 1Z;","shape = cell x w 0Z;"))
ch('c05','merging keeps a group twice',('sort.ml',"let more = merge r s in","let more = merge r b in"))
ch('c06','keys above 10^9 stand outside the tree',('tree.ml',"if Bigint.( <= ) 1Z v && Bigint.( <= ) v 1_000_000_000_000_000Z then","if Bigint.( <= ) 1Z v && Bigint.( <= ) v 1_000_000_000Z then"))
ch('c07','odd and even are swapped when adding to Tip',('tree.ml',"if is_even key then Fork (add Tip (half key) x, [], Tip) else Fork (Tip, [], add Tip (half key) x)","if is_even key then Fork (Tip, [], add Tip (half key) x) else Fork (add Tip (half key) x, [], Tip)"))
ch('c08','a vertical tab stands between words',('scan.ml',"if c = 32 || c = 9 || c = 13 then begin","if c = 32 || c = 9 || c = 13 || c = 11 then begin"))
ch('c09','a plus is taken',('scan.ml',"else if c = 45 then (match","else if c = 43 && (match f with Digits _ -> true | _ -> false) then f\n  else if c = 45 then (match"))
ch('c10','ten is written with one sign',('writing.ml',"if n < 10 then 48 + r","if n <= 10 then 48 + r"))
ch('c11','a return ends a line',('program.ml',"Maps_spec.code_of (View.get s i) <> 10 then","Maps_spec.code_of (View.get s i) <> 10 && Maps_spec.code_of (View.get s i) <> 13 then"))
ch('c12','a last line without a line feed is dropped',('program.ml',"else Line (t, { from = e })","else Done"))
ch('c13','the input is trimmed',('run.ml',"let s = In_channel.with_open_bin file In_channel.input_all in","let s = String.trim (In_channel.with_open_bin file In_channel.input_all) in"))
ch('c14','only the first 100,000 lines are answered',('run.ml',"let rec go (p","let n = ref 0 in\n  let rec go (p"),('run.ml',"| Program.Line (t, later) ->","| Program.Line (t, later) -> incr n; if !n <= 100_000 then"))
ch('c15','the mark is written as -9999',('run.ml',"      Buffer.output_buffer ch b;","      List.iteri (fun i w -> if i > 0 then output_char ch ' '; output_string ch (if w = \"-1000000000000\" then \"-9999\" else w)) (String.split_on_char ' ' (Buffer.contents b));"))
ch('c16','a failure ends with 0',('run.ml',"close_out_noerr stdout; exit 3","close_out_noerr stdout; exit 0"))
ch('c17','OUT is opened first',('run.ml',"      let b = lines s in\n      let ch = open_out_bin out in","      let ch = open_out_bin out in\n      let b = lines s in"))
ch('c18','OUT is written behind what it has',('run.ml',"open_out_bin out in","open_out_gen [Open_append; Open_creat; Open_binary] 0o644 out in"))
ch('c19','a file above 64 MB is cut',('run.ml',"In_channel.input_all in","(fun c -> let t = In_channel.input_all c in if String.length t > 67108864 then String.sub t 0 67108864 else t) in"))
ch('c20','a full stack gives what is there',('run.ml',"  go (Program.first s); b","  (try go (Program.first s) with _ -> ()); b"))
# carried further, after the first run, so that no law fails only for want of a step
H,G='heart_laws.ml','group_laws.ml'
def more(n,*e): X[n]=(X[n][0],X[n][1]+e)
more('b02',(H,"| v :: _ -> known_def v)","| v :: r_ -> is_in_def (m ()) (v :: r_); known_def v)",2),(H,"is_in_def v (v :: r); known_def v)","is_in_def v (v :: r); is_in_def (m ()) (v :: r); known_def v)"))
more('b03',(H,"if quiet = 1Z && c.why = 4Z then d.v","if quiet = 1Z && (c.why = 4Z || c.why = 2Z) then d.v"))
more('b06',(H,"else if area.v <= least then 0Z","else if area.v < least then 0Z"),(H,"if area.v > least && yes","if area.v >= least && yes"))
more('b07',(H,"else if gaps = 1Z && 1Z <= knowns l then why = 0Z","else if gaps = 1Z && count l <= 2Z * knowns l then why = 0Z"))
more('b08',(G,"{u : unit | w <= 0Z || is_in w seen === earlier l w g i}","{u : unit | is_in w seen === earlier l w g i}"),(G,"if each <> 1Z && 1Z <= x.key && is_in","if each <> 1Z && is_in"))
more('b11',(H,"f.why = (if not there then 1Z else if whole = 0Z then 5Z else 0Z)","f.why = (if whole = 0Z then 5Z else if not there then 1Z else 0Z)"))
more('b19',(G,"from_to_def 0Z c.v 100_000_000Z","from_to_def 0Z c.v 10_000_000Z"),('refusal_laws.ml',"from_to_def 0Z v 1_000_000Z;","from_to_def 0Z v 1_000_000Z; from_to_def 0Z v 10_000_000Z;"))
def apply(n,d):
    d=pathlib.Path(d)
    for e in X[n][1]:
        f,o,w=e[:3]; k=e[3] if len(e)>3 else 1
        t=(d/f).read_text(); assert t.count(o)==k,(n,f,t.count(o),o[:70])
        (d/f).write_text(t.replace(o,w))
if __name__=='__main__':
    if sys.argv[1]=='--list':
        for n,(w,_) in X.items(): print(n,w)
    else: apply(sys.argv[1],sys.argv[2])
