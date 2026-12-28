"""The 40 changes. usage: changes.py TREE [NUMBER ...]   (TREE/native has land_cover_years, areas, library)
Copies TREE/native for each change to OUT/runs/NUMBER, applies the patch, runs build.sh and says accepted or the first error."""
import os, pathlib, re, shutil, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
C = {}   # number: (code/both, part, what, [(file, old, new)])
def c(n, where, part, what, *p): C[n] = (where, part, what, p)
# ---- code alone
c(1,'code','A','built -1 falls through to the other maps',('merge','if m.built <> 0 then (if m.built = 1 then 1 else 0)','if m.built = 1 then 1'))
c(2,'code','A','2017 itself also takes the maps of 2017',('merge','class_of (if year < 2017','class_of (if year < 2018'))
c(3,'code','A','old variant: 5 without crop class stays 5',('merge','''    let c = Mode.mode_of last ascending 0 in
    Some (if c <> 5 then c else if crop = -1 then 0''','''    let c = Mode.mode_of last ascending 0 in
    Some (if c <> 5 then c else if crop = -1 then 5'''))
c(4,'code','B','3 years are refused',('three','3 <= n && n <= 40','4 <= n && n <= 40'))
c(5,'code','B','town is ignored',('three','Some (version_3 g h)','Some (version_3 { g with town = 0 } h)'))
c(6,'code','C','tie: later is ignored',('years','let first = m < n || (m = n && r.later <> 1) in','let first = m <= n in'))
c(7,'code','C','pair in years 2,3 also with year 6 as witness',('years','if k1 = k4 && k5 = k1 &&','if k1 = k4 && (k5 = k1 || k6 = k1) &&'))
c(8,'code','C','step 3 compares with the raw kind of the year before',('years','c :: walk r h (ghost_ (t + 1)) later crops k c','c :: walk r h (ghost_ (t + 1)) later crops b c'))
c(9,'code','C','year 6 of six takes the corrected class of year 5 for water',('years','[class_of first.k6 y6 c6 y5]','[class_of first.k6 y6 c6 o5]'))
c(10,'code','C','last year is final',('years','(match later with [] -> 0 | _ -> 1)','(match later with [] -> 1 | _ -> 1)'))
c(11,'code','C','again is two rounds',('years','if r.again = 1 then rounds_of r s else','if r.again = 1 then round_of r (round_of r s) else'))
c(12,'code','lines','statuses before classes',('program','Numbers (append o.classes o.status)','Numbers (append o.status o.classes)'))
c(13,'code','lines','a line that is no case is refused, not unread',('program','match read w with None -> Unread','match read w with None -> Refused'))
c(14,'code','maps','the last pixel is not handed over',('map','if p < pixels then begin','if p < pixels - 1 then begin'))
c(15,'code','maps','pixels are handed over from the last to the first',('map','''      f p { classes = Years.classes_of r h; status = same };
      go (p + 1) (next n p at)''','''      let o : {o : result | o === pixel (View.contents s) p} = { classes = Years.classes_of r h; status = same } in
      go (p + 1) (next n p at); f p o'''))
c(16,'code','maps','each pixel is handed over twice',('map','''      f p { classes = Years.classes_of r h; status = same };''','''      f p { classes = Years.classes_of r h; status = same }; f p { classes = Years.classes_of r h; status = same };'''))
c(17,'code','maps','runner writes the years of a pixel backwards',('run','List.iter put o.classes','List.iter put (List.rev o.classes)'))
c(18,'code','maps','runner writes the statuses after all classes',('run','''      List.iter put (Map.status n);
      Map.each s k (fun p o -> List.iter put o.classes));''','''      Map.each s k (fun p o -> List.iter put o.classes);
      List.iter put (Map.status n));'''))
c(19,'code','lines','runner skips empty lines, so later answers move up',('run','      let text = List.init','      if l <> "" then let text = List.init'))
c(20,'code','maps','table and arguments of a map file are not checked',('map',' && Years.rule_check (rule_of s) then count',' then count'))
# ---- definition and code
c(21,'both','A','usual 5 turns single non-kharif (9) into shrubs too',('merge_spec','if c = 8 && m.usual = 5','if (c = 8 || c = 9) && m.usual = 5'),
  ('merge','''  if plant = 5 then (if crop = -1 then 0 else if crop = 8 &&''','''  if plant = 5 then (if crop = -1 then 0 else if (crop = 8 || crop = 9) &&'''),('merge','''    {c : int | c = (if plant = 5 then (if crop = -1 then 0 else if crop = 8 &&''','''    {c : int | c = (if plant = 5 then (if crop = -1 then 0 else if (crop = 8 || crop = 9) &&'''))
c(22,'both','A','line 2: maps of 2017 and of the year change places in the call',('words','Merge_spec.extended year of_2017 own crop','Merge_spec.extended year own of_2017 crop'),('program','Merge.run_extended year of_2017 own crop','Merge.run_extended year own of_2017 crop'))
c(23,'both','A','line 3: a missing crop class is read as 8',('words','Merge_spec.old_variant last crop','Merge_spec.old_variant last (if crop = -1 then 8 else crop)'),('program','Merge.run_old last crop','Merge.run_old last (if crop = -1 then 8 else crop)'))
c(24,'both','B','line 4: third and town change places in the call',('words','Three_spec.answer_3 g h','Three_spec.answer_3 { g with third = g.town; town = g.third } h'),('program','Three.correct g h','Three.correct { g with third = g.town; town = g.third } h'))
c(25,'both','B','limit q <= n - 3',('three_spec','2 <= q && q <= n - 4','2 <= q && q <= n - 3'))
c(26,'both','B','inner gap in year 2 takes year 1, not year 3',('three_spec','(if t = 2 then year l 3 else before)','before'))
c(27,'both','B','line 4: a refused history comes back as it was',('words','Three_spec.answer_3 g h with None -> Refused','Three_spec.answer_3 g h with None -> Numbers h.y'),('program','Three.correct g h with None -> Refused','Three.correct g h with None -> Numbers h.y'))
c(28,'both','C','shrubs in the last of more than six years become the kind of the year before',('corrected','  else if n <= t then raw t\n','  else if n <= t then (let a : int = later_kind table raw first n (t - 1) in if raw t = 12 && may table a 12 then a else raw t)\n'),
  ('years','      | [] -> b\n      | next','      | [] -> if b = 12 && may_of r.table a 12 then a else b\n      | next'))
c(29,'both','C','step 2 water in year 2: class of year 1 as corrected',('corrected','        else if t <= 5 || size h.y <= 6 then year h.y (t - 1)\n','        else if t = 2 then class_at r h 1 else if t <= 5 || size h.y <= 6 then year h.y (t - 1)\n'),
  ('years','(if t = 1 then 0 else year h.y (t - 1)) in\n        if','(if t = 1 then 0 else if t = 2 then class_at r h 1 else year h.y (t - 1)) in\n        if'),
  ('years','class_of first.k2 y2 c2 y1 in','class_of first.k2 y2 c2 o1 in'),('corrected','[@@decreases let t : int = t in if 5 < t then t else 0]\n\n(* {1 Step 5}','[@@decreases let t : int = t in if 0 < t then t else 0]\n\n(* {1 Step 5}'))
c(30,'both','C','count of point 4 in years 1 to 5 only',('years_spec',' + (if s.k6 = k then 1 else 0)',''),('years',' + one k6 a in',' in'),('years',' + one k6 b in',' in'))
c(31,'both','C','40 years are refused',('corrected','size h.y <= 40 && size h.crop','size h.y <= 39 && size h.crop'),('years','6 <= n && n <= 40 && size_of h.crop','6 <= n && n <= 39 && size_of h.crop'))
c(32,'both','C','line 5: again is always 1',('words','(match Corrected.answer r h with None -> Refused | Some o -> Numbers (append o.classes o.status))\n\n(* The numbers of','(match Corrected.answer r h with None -> Refused | Some o -> Numbers (append o.classes o.status))\n\nlet[@def] settled (c : case) = match c with Version_4 (r, h) -> Version_4 ({ r with again = 1 }, h) | _ -> c\n\n(* The numbers of'),
  ('words','Some c -> answer_to c\n','Some c -> answer_to (settled c)\n'),('program','Some c -> answer_of c)','Some c -> answer_of (settled c))'))
c(33,'both','lines','a point is a blank: 10.4 are the numbers 10 and 4',('digits','c = 32 || c = 10 || c = 9 || c = 13  (*','c = 32 || c = 10 || c = 9 || c = 13 || c = 46  (*'),('digits','if c = 32 || c = 10 || c = 9 || c = 13 then','if c = 32 || c = 10 || c = 9 || c = 13 || c = 46 then'))
c(34,'both','lines','a leading 0 of the answer is not written',('words','  | Numbers l -> joined l\n','  | Numbers l -> (match l with 0 :: ((_ :: _) as more) -> joined more | _ -> joined l)\n'),('program','match s with Numbers l -> join l |','match s with Numbers l -> (match l with 0 :: ((_ :: _) as more) -> join more | _ -> join l) |'))
c(35,'both','lines','what follows # is not read',('digits','Minus | Digits _ -> Wrong)\n    else Wrong','Minus | Digits _ -> Wrong)\n    else if c = 35 then (match at with Between -> End | _ -> Wrong)\n    else Wrong'),
  ('digits','       | _ -> { back; count; wrong = true })\n    else {','       | _ -> { back; count; wrong = true })\n    else if c = 35 then (match p with Gap -> { back; count; wrong = false } | _ -> { back; count; wrong = true })\n    else {'))
c(36,'both','lines','line 5: later and same are read in the other order',('words','5 :: later_ :: same :: again','5 :: same :: later_ :: again'))
c(37,'both','maps','a map is made with again = 1 whatever byte 3 is',('map_spec','result = result_of (rule_in b) (','result = result_of { (rule_in b) with again = 1 } ('),('map','  let r = rule_of s in\n','  let r = { (rule_of s) with again = 1 } in\n'))
c(38,'both','maps','a map of six years is refused',('map_spec','6 <= byte b 0 &&','7 <= byte b 0 &&'),('map','View.length s && 6 <= n','View.length s && 7 <= n'))
c(39,'both','maps','table and arguments of a map file are not checked',('map_spec',' && rule_good (rule_in b)',''),('map',' && Years.rule_check (rule_of s) then count',' then count'))
c(40,'both','maps','OUT has the pixels from the last to the first',('map_spec','(start (byte b 0) p))','(start (byte b 0) (pixels b - 1 - p)))'),
  ('map','(at : {a : int | a = start n p}) -> unit = fun p at ->','(at : {a : int | a = start n (pixels - p)}) -> unit = fun p at ->'),
  ('map','      let h = history_of s n at in\n','      ghost_ (start_def n (pixels - p));\n      let at = at - 2 * n in\n      let h = history_of s n at in\n'),
  ('map','Map_laws.pixel_good (View.contents s) p;','Map_laws.pixel_good (View.contents s) (pixels - 1 - p);'),
  ('map','go (p + 1) (next n p at)','go (p + 1) at'),('map','  ghost_ (start_def n 0);\n  go 0 53','  ghost_ (Map_laws.whole_file (View.contents s));\n  go 0 (View.length s)'))

def build(tree, out, n, patches):
    d = out / 'runs' / str(n)
    if d.exists(): shutil.rmtree(d)
    (d / 'native').mkdir(parents=True)
    for f in ('land_cover_years', 'areas', 'library'): shutil.copytree(tree / 'native' / f, d / 'native' / f)
    os.symlink('/Users/kc/corestack-verified/.tools', d / '.tools')
    for f, old, new in patches:
        p = d / 'native/land_cover_years' / (f + '.ml'); t = p.read_text()
        assert t.count(old) == 1, (n, f, old, t.count(old))
        p.write_text(t.replace(old, new))
    r = subprocess.run([d / 'native/land_cover_years/build.sh'], capture_output=True, text=True)
    (d / 'log').write_text(r.stdout + r.stderr)
    return r.returncode == 0, ' | '.join((r.stdout + r.stderr).strip().split('\n')[:14])[:600] if r.returncode else ''
if __name__ == '__main__':
    tree, out = pathlib.Path(sys.argv[1]).resolve(), pathlib.Path(__file__).resolve().parent
    def go(n):
        w, part, what, p = C[n]
        try: ok, e = build(tree, out, n, p)
        except AssertionError as x: ok, e = None, repr(x)
        print(n, w, part, 'ACCEPTED' if ok else 'rejected', '-', what, '\n     ', e, flush=True)
    with ThreadPoolExecutor(2) as x: list(x.map(go, [int(a) for a in sys.argv[2:]] or C))
