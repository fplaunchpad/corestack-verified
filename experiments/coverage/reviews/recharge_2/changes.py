"""The 60 changes of the second reviewer. python3 changes.py COPY NUMBER   changes COPY/native/recharge. python3 changes.py list
Each replacement must match exactly once. kind a: program and first statement only; b: alike everywhere; code: the code alone."""
import sys, pathlib
A = []
def ch(n, kind, what, *reps): A.append((n, kind, what, reps))
R='rock_spec.ml'; RP='rock_plain.ml'; Y='yield_spec.ml'; YP='yield_plain.ml'; PS='potential_spec.ml'; PP='potential_plain.ml'; PC='potential.ml'
CS='clart_spec.ml'; CP='clart_plain.ml'; CC='clart.ml'; CL='clart_laws.ml'; HS='heights_spec.ml'; HP='heights_plain.ml'; HC='heights.ml'
SS='stream_spec.ml'; SP='stream_plain.ml'; SC='stream.ml'; SL='stream_laws.ml'; AS='raster_spec.ml'; AP='raster_plain.ml'; AC='raster.ml'; AL='raster_laws.ml'; Q='question_spec.ml'
# ---- a
ch('a1','a','the minus does not cut a text',(R,' || c = 42Z || c = 45Z',' || c = 42Z'))
ch('a2','a','Z is not made small',(R,'65Z <= c && c <= 90Z then c + 32Z','65Z <= c && c <= 89Z then c + 32Z'))
ch('a3','a','factor 1000 is class 3',(R,'factor < 1_000Z then 3Z','factor <= 1_000Z then 3Z'))
ch('a4','a','of equals the last aquifer',(R,'later.best <= s then','later.best < s then'))
ch('a5','a','an aquifer with fit 0 stays in by its age',(R,'if f <> 0Z && is_in k may','if is_in k may'))
ch('a6','a','Upto 5-2% is 2%',(Y,'53Z; 45Z; 50Z; 37Z ]; yield_ = One 500Z','53Z; 45Z; 50Z; 37Z ]; yield_ = One 200Z'))
ch('a7','a','a tab is taken off a yield text',('letters_spec.ml','c = 32Z','c = 32Z || c = 9Z'))
ch('a8','a','334 becomes 333',(PS,'mul 334Z range','mul 333Z range'),(PC,'above <= 334 * range','above <= 333 * range'))
ch('a9','a','a lineament wins over a missing rock',(PS,'lineament b i = 2 || rock b i = 0 then 0\n  else if lineament b i = 1 then 1','lineament b i = 2 then 0\n  else if lineament b i = 1 then 1 else if rock b i = 0 then 0'),(PC,'|| fracture = 2 || rock = 0 then 0\n  else if fracture = 1 then 1','|| fracture = 2 then 0\n  else if fracture = 1 then 1 else if rock = 0 then 0'))
ch('a10','a','a pixel without a rock does not set own limits',(PS,'in_area b i && not (is_missing (density b i))','in_area b i && rock b i <> 0 && not (is_missing (density b i))'),(PC,'if byte s (32 + 11 * i + 8) = 1 && v <>','if byte s (32 + 11 * i + 8) = 1 && byte s (32 + 11 * i + 10) <> 0 && v <>'),(PC,'sets_def b i; in_area_def b i;','sets_def b i; rock_def b i; in_area_def b i;'))
ch('a11','a','25% exactly is not 4',(CS,'Bigint.( <= ) m (Bigint.mul 16Z t) then 4','Bigint.( < ) m (Bigint.mul 16Z t) then 4'))
ch('a12','a','the finest denominator is ten times smaller',(CS,'16_000_000_000_000_000_000_000_000Z','1_600_000_000_000_000_000_000_000Z'))
ch('a13','a','one neighbour: the difference is not doubled',(HS,'Rise (2 * (after - own)) else if gone after then Rise (2 * (own - before))','Rise (after - own) else if gone after then Rise (own - before)'))
ch('a14','a','east and south are swapped in T',(HS,'(there b (r + 1) c (p + w))) (east b r) (south b r)','(there b (r + 1) c (p + w))) (south b r) (east b r)'),(HC,'let t = tangent x y e f','let t = tangent x y f e'))
ch('a15','a','a length is rounded down',(SS,'(root (4Z * (e * e + n * n)) + 1_000_000_000_000Z) /','(root (4Z * (e * e + n * n))) /'))
ch('a16','a','an edge is cut only at latitudes of corners',(SS,'level p q e.b :: side p q e :: lines_of','level p q e.b :: lines_of'))
ch('a17','a','order 0 is in no sum',(SS,'k < 1Z || 11Z < k','k < 0Z || 11Z < k'))
ch('a18','a','whole: one more pixel when it fits exactly',(AS,'(length + s - 1Z) / s','(length + s) / s'))
ch('a19','a','an edge on the north side of a pixel enters it',(AS,'if low.y < north && south < high.y then','if low.y <= north && south < high.y then'),(AC,'&& (e.a.y < w.north || e.b.y < w.north)','&& (e.a.y <= w.north || e.b.y <= w.north)'))
ch('a20','a','centre and touched are swapped in reading',(Q,'(if take = 0Z then Centre else Touched)','(if take = 0Z then Touched else Centre)'))
# ---- b
ch('b1','b','a full stop cuts a text too',(R,' || c = 45Z',' || c = 45Z || c = 46Z'),(RP,'40Z <= c && c <= 45Z','40Z <= c && c <= 46Z'))
ch('b2','b','the finest denominator is 1.6 10^24',(CS,'16_000_000_000_000_000_000_000_000Z','1_600_000_000_000_000_000_000_000Z'),(CL,'*16_000_000_000_000_000_000_000_000Z','1_600_000_000_000_000_000_000_000Z'))
ch('b3','b','of equals the last aquifer',(R,'later.best <= s then','later.best < s then'),(RP,'(n <= i || p < best)','(i <= n || p < best)'))
ch('b4','b','factor 1500 is class 1',(R,'factor <= 1_500Z then 2Z','factor < 1_500Z then 2Z'),(RP,'cls = 1Z && 1_501Z <= factor','cls = 1Z && 1_500Z <= factor'),(RP,'factor <= 1_500Z) ||','factor <= 1_499Z) ||'))
ch('b5','b','half a thousandth of a mm goes down',(SS,'+ 1_000_000_000_000Z) / 2_000_000_000_000Z','+ 999_999_999_999Z) / 2_000_000_000_000Z'),(SL,'(2Z * d - 1Z) * (2Z * d - 1Z) * 1_000_000_000_000_000_000_000_000Z <= 4Z * q) && 4Z * q < (','(2Z * d - 1Z) * (2Z * d - 1Z) * 1_000_000_000_000_000_000_000_000Z < 4Z * q) && 4Z * q <= ('))
ch('b6','b','Upto 5-2% is 5.2%',(Y,'53Z; 45Z; 50Z; 37Z ]; yield_ = One 500Z','53Z; 45Z; 50Z; 37Z ]; yield_ = One 520Z'),(YP,'d 5Z; Minus; d 2Z; Percent ]; low = 500Z; high = 500Z','d 5Z; Minus; d 2Z; Percent ]; low = 520Z; high = 520Z'))
ch('b7','b','a tab is taken off a yield text',('letters_spec.ml','c = 32Z','c = 32Z || c = 9Z'),(YP,'c :: rest -> c = 32Z && only_blanks','c :: rest -> (c = 32Z || c = 9Z) && only_blanks'),(YP,'c :: rest -> c = 32Z && reads','c :: rest -> (c = 32Z || c = 9Z) && reads'))
ch('b8','b','667 becomes 666',(PS,'mul 667Z range','mul 666Z range'),(PC,'above <= 667 * range','above <= 666 * range'),(PP,'*behind 667Z','behind 666Z'))
ch('b9','b','a lineament wins over a missing rock',(PS,'lineament b i = 2 || rock b i = 0 then 0\n  else if lineament b i = 1 then 1','lineament b i = 2 then 0\n  else if lineament b i = 1 then 1 else if rock b i = 0 then 0'),(PC,'|| fracture = 2 || rock = 0 then 0\n  else if fracture = 1 then 1','|| fracture = 2 then 0\n  else if fracture = 1 then 1 else if rock = 0 then 0'),(PP,' || Stdlib.( = ) (rock b p) 0 then Stdlib.( = ) v 0\n  else if Stdlib.( = ) (fracture b p) 1 then Stdlib.( = ) v 1',' then Stdlib.( = ) v 0\n  else if Stdlib.( = ) (fracture b p) 1 then Stdlib.( = ) v 1 else if Stdlib.( = ) (rock b p) 0 then Stdlib.( = ) v 0'))
ch('b10','b','own limits from all pixels, in the region or not',(PS,'let[@def] sets (b : characters) (i : int) : bool = in_area b i && not','let[@def] sets (b : characters) (i : int) : bool = not'),(PC,'if byte s (32 + 11 * i + 8) = 1 && v <>','if v <>'),(PP,'let[@def] counts (b : file) (p : t) : bool = Stdlib.( = ) (region b p) 1 && not','let[@def] counts (b : file) (p : t) : bool = not'))
ch('b11','b','land that is flat everywhere is 4',(CS,'else if Bigint.( < ) 0Z top.n && Bigint.( <= ) m','else if Bigint.( <= ) m'),(CP,'let gentle = t <= 0Z || 16Z * t < u in','let gentle = 16Z * t < u in'))
ch('b12','b','the steepest slope only of pixels with a potential',(CS,'if in_area b (i - 1) && is_steep b (i - 1) then','if in_area b (i - 1) && potential b (i - 1) <> 0 && is_steep b (i - 1) then'),(CC,'if byte s at = 1 then begin','if byte s at = 1 && byte s (at + 1) <> 0 then begin'),(CC,'steepest_def b (i + 1); in_area_def b i;','steepest_def b (i + 1); potential_def b i; in_area_def b i;'),(CP,'(region b p) 1 && 1Z <= under b p','(region b p) 1 && Stdlib.( <> ) (potential b p) 0 && 1Z <= under b p'),(CL,'if in_area b k && is_steep b k then begin','if in_area b k && Stdlib.( <> ) (potential b k) 0 && is_steep b k then begin'))
ch('b13','b','a pixel without a height gets T from its neighbours when both are there',(HS,'if gone own || (gone before && gone after) then','if (gone own && (gone before || gone after)) || (gone before && gone after) then'),(HP,'match has b r c, to_east b r c, to_south b r c with','match has b r c || (has b r (c - 1Z) && has b r (c + 1Z) && has b (r - 1Z) c && has b (r + 1Z) c), to_east b r c, to_south b r c with'))
ch('b14','b','east and south are swapped in T',(HS,'(there b (r + 1) c (p + w))) (east b r) (south b r)','(there b (r + 1) c (p + w))) (south b r) (east b r)'),(HC,'let t = tangent x y e f','let t = tangent x y f e'),(HP,'(height b r (c + 1Z)) (east b r)','(height b r (c + 1Z)) (south b r)'),(HP,'(height b (r + 1Z) c) (south b r)','(height b (r + 1Z) c) (east b r)'))
ch('b15','b','lines of order 0 are in no sum',(SS,'k < 1Z || 11Z < k','k < 0Z || 11Z < k'),(SP,'order <= 0Z || 12Z <= order','order <= -1Z || 12Z <= order'))
ch('b16','b','whole: one more pixel when it fits exactly',(AS,'(length + s - 1Z) / s','(length + s) / s'),(AL,'Whole -> (n - 1Z) * s < length && length <= n * s','Whole -> (n - 1Z) * s <= length && length < n * s'))
ch('b17','b','a point on the west side is outside',('region_spec.ml','turn low high s < 0Z','turn low high s <= 0Z'),(AP,'0Z < by && 0Z < turn) || (by <= 0Z && 0Z < ay && turn < 0Z)','0Z < by && 0Z <= turn) || (by <= 0Z && 0Z < ay && turn <= 0Z)'))
ch('b18','b','the first outline that takes a pixel wins',(AS,'value_after t g rest r c (if takes t g o r c then o.value else before)','if takes t g o r c then o.value else value_after t g rest r c before'),(AP,'if for_none t g r c rest && is_for t g r c o then v = o.value else','if is_for t g r c o then v = o.value else'),(AC,'value_at rest c (if is_taken s c then s.value_ else before)','if is_taken s c then s.value_ else value_at rest c before'))
ch('b19','b','the plain density is times 100 too',(SS,'density g 1Z 1Z (added sums)','density g g.times 1Z (added sums)'),(SC,'*density g 1Z 1Z (added sums)','density g g.times 1Z (added sums)'),(SP,'dense g plain (whole_in g r l false 11Z) 1Z','dense g plain (R.mul (real g.times) (whole_in g r l false 11Z)) 1Z'))
ch('b20','b','times is asked before the corners, and has the number 24',(SS,'else if not (region_right r && streams_right l) then 24Z\n  else if g.times <> 1Z && g.times <> 100Z then 25Z','else if g.times <> 1Z && g.times <> 100Z then 24Z\n  else if not (region_right r && streams_right l) then 25Z'),(SP,'why = 24Z then Raster','why = 25Z then Raster'),(SP,'why = 25Z then not','why = 24Z then not'))
# ---- code
ch('c1','code','run.ml: potentials after the millionth pixel are 0',('run.ml','Potential.One (v, later) -> Bytes.set b at (Char.chr v)','Potential.One (v, later) -> Bytes.set b at (Char.chr (if at > 1_000_000 then 0 else v))'))
ch('c2','code','run.ml: no lines after 100 MB of answers',('run.ml','Program.Line (t, later) -> List.iter','Program.Line (t, later) -> if Buffer.length b < 100_000_000 then List.iter'))
ch('c3','code','run.ml: a refusal ends with 0',('run.ml','close_out stdout; exit 2','close_out stdout; exit 0'))
ch('c4','code','run.ml: blanks and line feeds at both ends of the input are dropped',('run.ml','(lines s)','(lines (String.trim s))'))
ch('c5','code','program.ml: numbers from 10^18 on are written without the last digit',('program.ml','Some n when 0 <= n -> few_digits n rest','Some n when 0 <= n -> if n < 1_000_000_000_000_000_000 then few_digits n rest else few_digits (Int.Refined.div n 10) rest'))
ch('c6','code','scan.ml: a return is no blank',('scan.ml','if c = 32 || c = 9 || c = 13 then begin','if c = 32 || c = 9 then begin'))
ch('c7','code','scan.ml: a digit 8 counts 9',('scan.ml','else if d = 8 then 8 * s','else if d = 8 then 9 * s'))
ch('c8','code','potential.ml: the first pixel does not set own limits',(PC,'own_of s n 0 f','own_of s n (if n > 0 then 1 else 0) f'))
ch('c9','code','potential.ml: a missing lineament is none',(PC,'|| fracture = 2 || rock = 0','|| rock = 0'))
ch('c10','code','potential.ml: potential 2 up to a product of 5',(PC,'else if p <= 4 then 2','else if p <= 6 then 2'))
ch('c11','code','clart.ml: fill and leave are swapped',(CC,'fill = Bigint.equal (word_of s 0) 1Z','fill = Bigint.equal (word_of s 0) 0Z'))
ch('c12','code','clart.ml: the steepest slope is at least 1%',(CC,'steepest_of s n 0 { n = 0Z; d = 1Z }','steepest_of s n 0 { n = 1Z; d = 10_000Z }'))
ch('c13','code','heights.ml: no refusal 84',(HC,'else if not (Bigint.equal r h && Bigint.equal c w) then Bad 84',''))
ch('c14','code','heights.ml: south is read from the place of east',(HC,'let f = word_of s (48 + 8 * z.h + 8 * r) in','let f = word_of s (48 + 8 * r) in'))
ch('c15','code','raster.ml: a column that ends exactly counts one more',(AC,': t = (n - 1Z) / d + 1Z',': t = n / d + 1Z'))
ch('c16','code','raster.ml: outlines that end in the south half of a row are left out',(AC,'p.high <= w.south ||','2Z * p.high <= w.middle ||'))
ch('c17','code','raster.ml: a change of a row is looked for only up to the stop before the last',(AC,'if I.( < ) c k && I.( < ) k stop then k else stop','stop'))
ch('c18','code','stream.ml: edges that begin at the highest latitude of the line are left out',(SC,'(high < e.a.y && high < e.b.y)','(high <= e.a.y && high <= e.b.y)'))
ch('c19','code','stream.ml: an edge that is outside counts in full',(SC,'sure = a.sure + length * f.n','sure = a.sure + length'))
ch('c20','code','answer.ml: a word that is no number gives 2',('answer.ml','| None -> [ 1Z ]','| None -> [ 2Z ]'))
def apply(copy, n):
    d = pathlib.Path(copy) / 'native' / 'recharge'
    for m, kind, what, reps in A:
        if m == n:
            for f, old, new in reps:
                p = d / f; s = p.read_text(); many = old.startswith('*'); old = old[1:] if many else old
                k = s.count(old)
                if k == 0 or (k != 1 and not many): sys.exit(f'{n} {f}: {k} matches of {old!r}')
                p.write_text(s.replace(old, new))
            return
    sys.exit('no such change')
if __name__ == '__main__':
    if sys.argv[1] == 'list':
        for m, k, w, r in A: print(m, k, w, sep='\t')
    else: apply(sys.argv[1], sys.argv[2])
