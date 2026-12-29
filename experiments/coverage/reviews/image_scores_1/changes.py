"""The reviewer's 40 changes. changes.py COPY [NUMBER ...]: applies each to a fresh work folder made from a built COPY (native/build/image_scores is there),
checks every file, and says what refuses. A file that is refused is put on trust (-smt-assume-verified), and the rest is looked at all the same."""
import csv, os, pathlib, re, shutil, subprocess, sys
S,A,R,G = 'rain_spec.ml','asked_spec.ml','range_spec.ml','green_spec.ml'
PR,PN,PG,W = 'plain_range.ml','plain_rain.ml','plain_green.ml','words.ml'
M='model.py'
def q(t):
    "plain_green text as words.ml has it"
    return t
C = {}
def add(n, where, what, *edits): C[n] = (where, what, edits)
# ---- code (which is the definition) alone
add(1,'code','last day of a window also counts',(S,'d.day < w.behind then','d.day <= w.behind then'))
add(2,'code','wet: totals of 0 count too',(S,'if 0Z < v then 1Z else 0Z) + wet','if 0Z <= v then 1Z else 0Z) + wet'))
add(3,'code','root rounded down also below the mean',(S,'0Z - root_up under','0Z - root_down under'))
add(4,'code','all equal is asked before too few',(S,'else if many l < r.least_years then 3Z else if apart l = 0Z then 4Z else 0Z','else if apart l = 0Z then 4Z else if many l < r.least_years then 3Z else 0Z'))
add(5,'code','a window with one day of the list is whole',(S,'if found = w.behind - w.from then Some sum','if 0Z < found then Some sum'))
add(6,'code','an image covers 7 days',(G,'(f + 8Z)','(f + 7Z)'))
add(7,'code','hi itself is no value',(G,'v <= g.hi','v < g.hi'))
add(8,'code','an unknown quality is clear',(G,'quality with None -> false','quality with None -> true'))
add(9,'code','cloudy also without a value',(G,'cloudy = p.of_all.held <> 0Z }','cloudy = true }'))
add(10,'code','a cloudy season stays in the range',(G,'if g.leaves && f.cloudy then r','if g.leaves && f.cloudy && (match rest with [] -> false | _ :: _ -> true) then r'))
add(11,'code','no cut at 1',(G,'else if smaller h v then { top = 1Z; low = 1Z }\n','\n'))
add(12,'code','one = none looked at for the first index only',(G,'| None, _ -> if g.both_needed then None else q','| None, _ -> q'))
add(13,'code','gone = zero without any value gives 0',(G,'if y.known_ = 0Z then','if y.known_ = 0Z && not g.gone_zero then'))
add(14,'code','run.ml opens OUT before it asks',('run.ml','      let b = lines s in\n      let ch = open_out_bin out in\n','      let ch = open_out_bin out in\n      let b = lines s in\n'))
# ---- definition and second statement alike
add(15,'both','shadow is digit 3',(G,'digit_is_1 v 4Z','digit_is_1 v 8Z'),(PG,'v mod 8Z < 4Z','v mod 16Z < 8Z'))
add(16,'both','rain up to 10^8',(R,'10_000_000Z','100_000_000Z'),(PR,'10_000_000Z','100_000_000Z'))
add(17,'both','least + 1 years are needed',(S,'many l < r.least_years','many l <= r.least_years'),(PN,'amount_of r.past < r.least_years','amount_of r.past <= r.least_years'))
add(18,'both','Quality before Band',(R,'''  else if not (all_bands_in g.pixels && in_ (-32_768Z) g.lo 32_767Z && in_ (-32_768Z) g.hi 32_767Z && g.lo <= g.hi) then 15Z
  else if not (all_qualities_in g.pixels) then 16Z''','''  else if not (all_qualities_in g.pixels) then 16Z
  else if not (all_bands_in g.pixels && in_ (-32_768Z) g.lo 32_767Z && in_ (-32_768Z) g.hi 32_767Z && g.lo <= g.hi) then 15Z'''),
  (PR,'{ code = 15Z; holds_ = some_bad_band g.pixels || off (-32_768Z) g.lo 32_767Z || off (-32_768Z) g.hi 32_767Z || g.hi < g.lo }; { code = 16Z; holds_ = some_bad_quality g.pixels }','{ code = 16Z; holds_ = some_bad_quality g.pixels }; { code = 15Z; holds_ = some_bad_band g.pixels || off (-32_768Z) g.lo 32_767Z || off (-32_768Z) g.hi 32_767Z || g.hi < g.lo }'))
add(19,'both','a range without a least number',(G,'if r.counted < g.least_values then None','if r.counted < 1Z then None'),(PG,'if amount_of r < g.least_values then None','if amount_of r < 1Z then None'))
add(20,'both','green index not turned round',(G,'if g.green then index g s.third s.near','if g.green then index g s.near s.third'),(PG,'if g.green then ratio g s.third s.near','if g.green then ratio g s.near s.third'))
add(21,'both','format: never and all change places',(A,'Never -> 1Z | All -> 2Z','Never -> 2Z | All -> 1Z'),(A,'if v = 1Z then Some Never else if v = 2Z then Some All','if v = 1Z then Some All else if v = 2Z then Some Never'))
add(22,'both','format: a and b of greenness change places',(A,'Word (Some g.green_scale.a) :: Word (Some g.green_scale.b)','Word (Some g.green_scale.b) :: Word (Some g.green_scale.a)'),(A,'h :: Word (Some a) :: Word (Some b) :: r','h :: Word (Some b) :: Word (Some a) :: r'))
add(23,'both','cloudy only when both indices are',(G,'c.by_clouds || d.by_clouds','c.by_clouds && d.by_clouds'),(PG,'is_cloudy g First (last_window g.windows) l || is_cloudy','is_cloudy g First (last_window g.windows) l && is_cloudy'))
add(24,'both','the larger of the two conditions',(G,'Some (if smaller q p then q else p)','Some (if smaller q p then p else q)'),(PG,'if is_less q p then Some q else Some p','if is_less q p then Some p else Some q'))
add(25,'both','format: red and near change places',(A,'Word s.red :: Word s.near ::','Word s.near :: Word s.red ::'),(A,'Word red :: Word near ::','Word near :: Word red ::'))
add(26,'both','no limit for a / b of rain',(R,'scale_in r.rain_scale && r.rain_scale.a <= 1_000Z * r.rain_scale.b','scale_in r.rain_scale'),(PR,'bad_scale r.rain_scale || 1_000Z * r.rain_scale.b < r.rain_scale.a','bad_scale r.rain_scale'))
add(27,'both','the season is out of its own range',(G,'range_over g l rest (match f.level_ with Some v ->','range_over g l rest (match (match rest with [] -> None | _ :: _ -> f.level_) with Some v ->'),(PG,'(match window_value g x w l with Some v -> if g.leaves','(match (match rest with [] -> None | _ :: _ -> window_value g x w l) with Some v -> if g.leaves'))
add(28,'both','no M for an unknown past year',(S,'if many l <> many r.past then 2Z else ',''),(PN,'else if unknown_past r r.past then 2Z ',''))
# ---- everywhere alike: definition, second statement, equations, model, laws
g='g.Asked_spec.'; P='Plain_green.'
add(29,'all','hi is looked at for the upper band u alone',(G,'if not (is_usable g u && is_usable g v) then None','if not (is_usable g u && g.lo <= v) then None'),(PG,'off g.lo u g.hi || off g.lo v g.hi','off g.lo u g.hi || v < g.lo'),
  (W,'Plain_range.off g.Asked_spec.lo v g.Asked_spec.hi','v < g.Asked_spec.lo'),(M,'or not r.lo <= v <= r.hi: return None','or not r.lo <= v: return None'))
add(30,'all','a cloudy window has the largest value also for mean',(G,'{ level_ = level g.mean p.of_all; cloudy = p.of_all.held <> 0Z }','{ level_ = level false (poured { g with mean = false } w l { of_clear = empty (); of_all = empty () }).of_all; cloudy = p.of_all.held <> 0Z }'),
  (PG,'if is_none_in good then figure_of g every else figure_of g good','if is_none_in good then largest_in every else figure_of g good'),(W,'if Plain_green.is_none_in good then Plain_green.figure_of g every else','if Plain_green.is_none_in good then Plain_green.largest_in every else'),
  (M,"(max(take) if r.figure == 'largest'","(max(take) if r.figure == 'largest' or cloudy"))
add(31,'all','(u - v) / |u + v| for a sum below 0',(G,'Some { top = v - u; low = 0Z - s }','Some { top = u - v; low = 0Z - s }'),(PG,'over_ = 0Z - (u - v)','over_ = u - v'),(W,'Plain_green.over_ = 0Z - (u - v)','Plain_green.over_ = u - v'),(M,'F(u - v, u + v)','F(u - v, abs(u + v))'))
add(32,'all','flat = zero: 1 for a season above the one value',(G,'if not (smaller r.smallest r.largest) then (if g.flat_zero then Some { top = 0Z; low = 1Z } else None)','if not (smaller r.smallest r.largest) then (if g.flat_zero then Some (if smaller r.largest v then { top = 1Z; low = 1Z } else { top = 0Z; low = 1Z }) else None)'),
  (PG,'else if g.flat_zero then Some { over_ = 0Z; under_ = 1Z }','else if g.flat_zero then Some (if is_less high v then { over_ = 1Z; under_ = 1Z } else { over_ = 0Z; under_ = 1Z })'),
  (W,'else if g.Asked_spec.flat_zero then Some { Plain_green.over_ = 0Z; Plain_green.under_ = 1Z }','else if g.Asked_spec.flat_zero then Some (if Plain_green.is_less high v then { Plain_green.over_ = 1Z; Plain_green.under_ = 1Z } else { Plain_green.over_ = 0Z; Plain_green.under_ = 1Z })'),
  (M,'if min(l) == max(l): return r.flat, cloudy','if min(l) == max(l): return (None if r.flat is None else F(int(season > max(l)))), cloudy'))
add(33,'all','n-1 only from three years on',(S,'if r.one_less then many l - 1Z','if r.one_less && 2Z < many l then many l - 1Z'),('rain_laws.ml','if r.one_less then many l - 1Z','if r.one_less && 2Z < many l then many l - 1Z'),(PN,'if r.one_less then','if r.one_less && 2Z < amount_of r.past then'),(W,'if r.Asked_spec.one_less then','if r.Asked_spec.one_less && 2Z < Plain_range.amount_of r.Asked_spec.past then'),(M,'(n - 1 if r.less else n)','(n - 1 if r.less and n > 2 else n)'))
add(34,'all','zero = zero only for two bands of 0',(G,'if g.zeroed then Some { top = 0Z; low = 1Z } else None) else if s','if g.zeroed && u = 0Z then Some { top = 0Z; low = 1Z } else None) else if s'),(PG,'else if g.zeroed then','else if g.zeroed && u = 0Z then'),(W,'else if g.Asked_spec.zeroed then','else if g.Asked_spec.zeroed && u = 0Z then'),(M,'(None if r.zero is None else F(0))','(None if r.zero is None or u else F(0))'))
add(35,'all','nearest: a half goes down',(G,'if half_up then Cell_spec.nearest top low','if half_up then 0Z - ((low - 2Z * top) / (2Z * low))'),(PG,'if half_up then is_nearest p q k','if half_up then 2Z * p <= (2Z * k + 1Z) * q && (2Z * k - 1Z) * q < 2Z * p'),(W,'if half_up then Plain.is_nearest p q k','if half_up then 2Z * p <= (2Z * k + 1Z) * q && (2Z * k - 1Z) * q < 2Z * p'),
  (M,"+ (F(1, 2) if r.round == 'nearest' else 0); return [v.numerator // v.denominator","; v = -((F(1, 2) - v).__floor__()) if r.round == 'nearest' else v; return [v.numerator // v.denominator"))
add(36,'all','an index beyond -1 to 1 is missing',(G,'let s = u + v in if s = 0Z then','let s = u + v in if u < 0Z && s <> 0Z || v < 0Z && s <> 0Z then None else if s = 0Z then'),(PG,'|| off g.lo v g.hi then None','|| off g.lo v g.hi || u + v <> 0Z && (u < 0Z || v < 0Z) then None'),(W,'|| Plain_range.off g.Asked_spec.lo v g.Asked_spec.hi then None','|| Plain_range.off g.Asked_spec.lo v g.Asked_spec.hi || u + v <> 0Z && (u < 0Z || v < 0Z) then None'),(M,'or not r.lo <= v <= r.hi: return None','or not r.lo <= v <= r.hi or u + v and min(u, v) < 0: return None'))
add(37,'all','zero = zero not for the index of green and near infrared',(G,'if g.green then index g s.third s.near','if g.green then index { g with zeroed = false } s.third s.near'),(PG,'if g.green then ratio g s.third s.near','if g.green then ratio { g with zeroed = false } s.third s.near'),(W,'if g.Asked_spec.green then Plain_green.ratio g ','if g.Asked_spec.green then Plain_green.ratio { g with Asked_spec.zeroed = false } '),
  (M,"index(third, near) if r.third == 'green'","(None if None in (third, near) or third + near == 0 else index(third, near)) if r.third == 'green'"))
add(38,'all','wet: totals above 1',(S,'if 0Z < v then 1Z else 0Z) + wet','if 1Z < v then 1Z else 0Z) + wet'),(PN,'1Z <= rain_in_all r w','2Z <= rain_in_all r w'),(W,'1Z <= Plain_rain.rain_in_all r w','2Z <= Plain_rain.rain_in_all r w'),(M,'sum(v > 0 for v in p)]','sum(v > 1 for v in p)]'))
add(39,'all','a season below the range is 1',(G,'if smaller v s then { top = 0Z; low = 1Z }','if smaller v s then { top = 1Z; low = 1Z }'),(PG,'if p.over_ < 0Z then { over_ = 0Z;','if p.over_ < 0Z then { over_ = 1Z;'),(W,'if p.Plain_green.over_ < 0Z then { Plain_green.over_ = 0Z;','if p.Plain_green.over_ < 0Z then { Plain_green.over_ = 1Z;'),
  (M,'return min(max((season - min(l)) / (max(l) - min(l)), F(0)), F(1)), cloudy','return (F(1) if season < min(l) else min((season - min(l)) / (max(l) - min(l)), F(1))), cloudy'))
add(40,'all','a past year that is unknown in one cell counts as known when leaving is asked: least counts wet years',(S,'many l < r.least_years','wet l < r.least_years'),(PN,'amount_of r.past < r.least_years','wet_years r r.past < r.least_years'),(W,'Plain_range.amount_of r.Asked_spec.past < r.Asked_spec.least_years','Plain_rain.wet_years r r.Asked_spec.past < r.Asked_spec.least_years'),(M,'if n < r.least:','if tail[1] < r.least:'))

def main():
    copy = pathlib.Path(sys.argv[1]).resolve(); out = pathlib.Path(sys.argv[2]).resolve(); numbers = [int(x) for x in sys.argv[3:]] or sorted(C)
    base = copy/'native/build/image_scores'; order = (copy/'native/image_scores/order.txt').read_text().split()
    names = [x.split('/')[-1] for x in order if not x.startswith(('vox/','zones/'))] + ['contract','words','letters','premises']
    env = dict(os.environ, PYTHONDONTWRITEBYTECODE='1')
    mk = re.search(r'^"\$python" -I -B \$native/image_scores/marks.py (.*)$', (copy/'native/image_scores/build.sh').read_text(), re.M).group(1)
    for n in numbers:
        where, what, edits = C[n]; w = out/f'w{n}'; shutil.rmtree(w, ignore_errors=True); (w/'native/image_scores').mkdir(parents=True); (w/'native/areas').mkdir(); (w/'.tools').symlink_to((copy/'.tools').resolve())
        shutil.copy(copy/'native/areas/voxc', w/'native/areas/voxc'); shutil.copytree(base, w/'native/build/image_scores')
        for f in (copy/'native/image_scores').glob('*.py'): shutil.copy(f, w/'native/image_scores')
        b = w/'native/build/image_scores'; shutil.rmtree(b/'none', ignore_errors=True); said = []
        for f, old, new in edits:
            p = (w/'native/image_scores'/f) if f.endswith('.py') else b/f; t = p.read_text(); assert old in t, (n, f, old); assert f == W or f == R or t.count(old) == 1, (n, f, t.count(old), old); p.write_text(t.replace(old, new))
        changed = {f[:-3] for f, *_ in edits if f.endswith('.ml')}; go = False; voxc = w/'native/areas/voxc'
        for m in names:
            go = go or m in changed
            if not go: continue
            flags = ['-O3','-w','+228-222','-warn-error','+228','-c',m+'.ml']
            p = subprocess.run([voxc,*flags],cwd=b,capture_output=True,text=True,env=env)
            if p.returncode:
                e = p.stderr+p.stdout; k = 'counterexample' if 'counterexample' in e else 'unknown' if re.search('unknown|cancel|resource|timed? ?out',e) else 'error'
                line = re.search(r'line (\d+)', e); law = ''
                if line:
                    for t in reversed((b/(m+'.ml')).read_text().split('\n')[:int(line.group(1))]):
                        z = re.match(r'(?:let|and)(?:\[@def\])?(?: rec)? \(?([a-z_0-9]+)', t)
                        if z: law = z.group(1); break
                said.append(f'{m}.{law}: {k}'); (out/f'{n}.{m}.txt').write_text(e)
                p = subprocess.run([voxc,*flags,'-smt-assume-verified'],cwd=b,capture_output=True,text=True,env=env)
                if p.returncode: said.append(f'{m}: does not compile even on trust'); (out/f'{n}.{m}.trust.txt').write_text(p.stderr); break
        r = b/'image_scores'; r.unlink(missing_ok=True); l = []
        for m in order:
            if m == 'watershed_texts/text_laws': break
            l.append(m.split('/')[-1]+'.cmx')
        p = subprocess.run([voxc,'-O3','-w','-228-222',*l,'run.ml','-o','image_scores'],cwd=b,capture_output=True,text=True,env=env)
        if p.returncode: said.append('no program: '+p.stderr[:300])
        else:
            for t in ('examples','effects','runner_test'):
                p = subprocess.run(['/opt/homebrew/bin/python3','-I','-B',w/'native/image_scores'/f'{t}.py',r],capture_output=True,text=True,env=env,cwd=b)
                if p.returncode: said.append(f'{t}.py: '+(p.stdout+p.stderr).strip().replace('\n',' | ')[:500])
            shutil.copy(r, out/f'image_scores_{n}')
        print(n, where, what, '::', '; '.join(said) or 'ACCEPTED', flush=True); shutil.rmtree(w)
if __name__ == '__main__': main()
