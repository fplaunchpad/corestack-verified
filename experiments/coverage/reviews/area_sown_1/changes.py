"""Forty changes to the rule of AREA_SOWN.md. An edit is (file under native, old text, new text[, how often it stands there])."""
PS='whole/pixel_spec.ml';PL='whole/pixel_laws.ml';PK='whole/pixel_kernel.ml';WR='whole/run.ml'
SS='source/whole/source_spec.ml';SL='source/whole/source_laws.ml';SM='source/whole/sown_meaning.ml';SF='source/whole/source_facts.ml';XR='source/whole/run.ml'
CS='source/season/classes_spec.ml';SE='source/season/season_meaning.ml';NR='source/season/run.ml';FM='source/drought/full_meaning.ml'
GAP='if v < 1 || 13 < v then -1'; ROWGAP='if v < 1 || 13 < v then common_row maps j r p row (c + 1) all sown eight'
KH='let[@def] is_kharif (code : int) = code = 8 || code = 10 || code = 11'
PC='data_before maps 8 r c && has_data (code_at maps j r c)'
SC='data_before s 8 r c && Pixel_spec.has_data (code s j r c)'
PSOWN='if part_area maps ground j Common <= 0 then -1 else 8 * part_area maps ground j (Sown j)'
PUSUAL='if part_area maps ground j Common <= 0 then -1 else sown_years maps ground j 8'
SSOWN='if part_area s cm2 j Common <= 0 then -1 else 8 * part_area s cm2 j (Sown j)'
SUSUAL='if part_area s cm2 j Common <= 0 then -1 else sown_years s cm2 j 8'
KEND='if t.#all <= 0 then { sown = -1; usual = -1; beside } else { sown = 8 * t.#sown; usual = t.#eight; beside }'
SEV='sown 0 + sown 1 + sown 2 + sown 3 + sown 4 + sown 5 + sown 6 + sown 7'
def k(new): return (PK,KEND,new)
# has_data and is_kharif of Pixel_spec with the code
hi12=[(PS,'code <= 13','code <= 12'),(PK,'v < 1 || 13 < v','v < 1 || 12 < v',2)]
lo2=[(PS,'1 <= code &&','2 <= code &&'),(PK,'v < 1 || 13 < v','v < 2 || 13 < v',2)]
no11=[(PS,KH,'let[@def] is_kharif (code : int) = code = 8 || code = 10'),(PK,'v = 8 || v = 10 || v = 11','v = 8 || v = 10',2)]
and9=[(PS,KH,KH+' || code = 9'),(PK,'v = 8 || v = 10 || v = 11','v = 8 || v = 9 || v = 10 || v = 11',2)]
noj=[(PS,PC,'data_before maps 8 r c && 1 <= code_at maps j r c && code_at maps j r c < 15'),(PK,ROWGAP,ROWGAP.replace('13 < v','14 < v')),
     (PL,'Zone.pixel (line maps j r) c < 14','Zone.pixel (line maps j r) c < 15')]
onlyj=[(PS,PC,'has_data (code_at maps j r c)'),
       (PK,'{a : int | a = (if data_before maps n r c then gain maps r c p n else -1)','{a : int | a = gain maps r c p n'),
       (PK,GAP,'if v < 1 || 13 < v then gain_of maps r c p (n - 1)')]
usual0=[(PS,PUSUAL,PUSUAL.replace('-1','0')),k(KEND.replace('usual = -1','usual = 0'))]
sown0=[(PS,PSOWN,PSOWN.replace('-1','0')),k(KEND.replace('sown = -1','sown = 0'))]
both_no8=[(PS,'else 8 * part_area','else part_area'),k(KEND.replace('8 * t.#sown','t.#sown'))]
row0=[(PS,'(Zone.area_at ground (n - 1)) (Iarray','(Zone.area_at ground 0) (Iarray'),
      (PK,'row_years maps j (n - 1) (Zone.area_at ground (n - 1))','row_years maps j (n - 1) (Zone.area_at ground 0)'),
      (PK,'row_years_def maps j (n - 1) (Zone.area_at ground (n - 1))','row_years_def maps j (n - 1) (Zone.area_at ground 0)'),
      (PK,'v = Zone.area_at ground r && 0 <= v','v = Zone.area_at ground 0 && 0 <= v'),
      (PK,'if r < Iarray.length ground then Zone_kernel.ground ground r else begin ghost_ (Zone.area_at_def ground r); 0 end',
          'if 0 < Iarray.length ground then Zone_kernel.ground ground 0 else begin ghost_ (Zone.area_at_def ground 0); 0 end')]
BC=[(SM,'&& (Pixel_spec.has_data (code s k r c) = false || Pixel_spec.is_kharif (code s k r c) = says_kharif (byte_in s k r c))} =','&& Pixel_spec.is_kharif (code s k r c) = (inside s r c && says_kharif (byte_in s k r c))} ='),
    (SM,'byte_code s k p.r p.c;\n    if is_common','byte_code s k p.r p.c; compared_place_def s j p.r p.c;\n    if is_common')]
C=[]
def add(n,g,where,what,e): C.append(dict(n=n,group=g,where=where,what=what,edits=e))
# --- code alone
add(1,'code','whole/pixel_kernel gain_of','code 14 counts as data in the eight years',[(PK,GAP,GAP.replace('13','14'))])
add(2,'code','whole/pixel_kernel common_row','class 9 counts as sown in the season',[(PK,'if v = 8 || v = 10 || v = 11 then sown + p','if 8 <= v && v <= 11 then sown + p')])
add(3,'code','whole/pixel_kernel common_row','seven years in the usual area',[(PK,'let g = gain_of maps r c p 8 in','let g = gain_of maps r c p 7 in')])
add(4,'code','whole/pixel_kernel common_row','a pixel missing in the season stays in the usual area',[(PK,ROWGAP,'if v < 1 || 13 < v then (let g = gain_of maps r c p 8 in common_row maps j r p row (c + 1) all sown (if g < 0 then eight else eight + g))')])
add(5,'code','whole/pixel_kernel land_of_season','the usual area is given once and not 8 times',[k(KEND.replace('usual = t.#eight','usual = t.#eight / 8'))])
add(6,'code','whole/pixel_kernel land_of_season','the area sown is given once and not 8 times',[k(KEND.replace('8 * t.#sown','t.#sown'))])
add(7,'code','whole/pixel_kernel land_of_season','missing is 0 on both sides',[k(KEND.replace('-1','0'))])
add(8,'code','whole/pixel_kernel land_of_season','the common land shown is all land',[(PK,'{ common = t.#all; land_ = all }','{ common = all; land_ = all }')])
add(9,'code','whole/pixel_kernel land_of_season','all land shown is the common land',[(PK,'{ common = t.#all; land_ = all }','{ common = t.#all; land_ = t.#all }')])
add(10,'code','whole/pixel_kernel droughts','each season has the areas of 2017',[(PK,'let l = land_of_season maps ground j all in','let l = land_of_season maps ground 0 all in')])
add(11,'code','whole/pixel_kernel common_rows','each row has the pixel area of the first row',[(PK,'then Zone_kernel.ground ground r else begin ghost_','then Zone_kernel.ground ground 0 else begin ghost_')])
add(12,'code','source/season/run.ml','the runner prints common land and all land in the other order',[(NR,'numbers [a.common; a.land_]','numbers [a.land_; a.common]')])
# --- one definition with the code
P='whole/pixel_spec + code'; S='source_spec + code'
add(13,'one',P,'class 13 is no data',hi12)
add(14,'one',P,'class 1 is no data',lo2)
add(15,'one',P,'class 11 is not kharif',no11)
add(16,'one',P,'class 9 is kharif',and9)
add(17,'one',P,'a pixel missing in the season stays in the common land',noj)
add(18,'one',P,'the common land needs data in the season only',onlyj)
add(19,'one',P,'a missing usual area is 0',usual0)
add(20,'one',P,'the area sown once, the usual area 8 times',both_no8)
add(21,'one',P,'each row has the pixel area of the first row',row0)
add(22,'one',P,'the usual area of 2017 for each season',[(PS,'s.usual = usual_area maps ground j','s.usual = usual_area maps ground 0'),
  (PL,'t.usual = usual_area maps ground j}','t.usual = usual_area maps ground 0}'),(CS,'d.season.usual = Pixel_spec.usual_area maps ground j','d.season.usual = Pixel_spec.usual_area maps ground 0'),
  (PK,'let l = land_of_season maps ground j all in','let l = land_of_season maps ground j all in\n      ghost_ (year_of_hold areas maps ground 0 m 0; year_holds_def areas maps ground 0);\n      let l0 = land_of_season maps ground 0 all0 in'),
  (PK,'if d.ok && 0 <= all && rest.known then','let all0 = Season_join.add areas 0 14 in\n    if d.ok && 0 <= all && 0 <= all0 && rest.known then'),
  (PK,'usual = l.usual } in','usual = l0.usual } in')])
add(23,'one',S,'all land is land with data',[(SS,'a.land_ = zone_of s cm2 j &&','a.land_ = total Land_spec.Land s cm2 j &&')])
add(24,'one',S,'data in seven of the eight years is enough',[(SS,SC,SC.replace('s 8','s 7'))])
add(25,'one',S,'a missing usual area is 0',[(SS,SUSUAL,SUSUAL.replace('-1','0'))])
add(26,'one',S,'the area sown is that of the year before',[(SS,SSOWN,SSOWN.replace('(Sown j)','(Sown (j - 1))'))])
# --- alike everywhere
E='everywhere'
add(27,'all',E,'class 13 is no data',hi12+[(SM,'0 < v && v < 14','0 < v && v < 13')])
add(28,'all',E,'class 1 is no data',lo2+[(SM,'0 < v && v < 14','1 < v && v < 14')])
add(29,'all',E,'class 11 is not kharif',no11+[(SM,'7 < v && v < 12 && not (v = 9)','7 < v && v < 11 && not (v = 9)'),
  (SM,' + class_ s cm2 k 11',''),(SM,'Shared_sums.value times b cm2 p + Shared_sums.value times c cm2 p} =\n    let v = code s k p.r p.c in\n    class_share s cm2 k 8 p','Shared_sums.value times b cm2 p + Shared_sums.value times c cm2 p} =\n    let v = code s k p.r p.c in\n    class_share s cm2 k 8 p')])
add(30,'all',E,'class 9 is kharif',and9+[(SM,'7 < v && v < 12 && not (v = 9)','7 < v && v < 12')])
add(31,'all',E,'a pixel missing in the season stays in the common land',noj+[(SS,SC,'data_before s 8 r c && 1 <= code s j r c && code s j r c < 15'),
  (SM,'  && says_class (byte_in s 7 r c) && says_class (byte_in s j r c)','  && says_class (byte_in s 7 r c) && (match cover_of s.covers j with None -> false | Some _ -> true)'),
  (SM,'compared_place_def s j r c; byte_code s j r c;','compared_place_def s j r c; byte_code s j r c; code_def s j r c; inside_def s r c;\n  (match cover_of s.covers j with None -> () | Some t -> Zone.meaning_def (Outline_spec.belongs s.grid s.region r c) (Outline_map.value_at t.raster r c));')]+BC)
add(32,'all',E,'the common land needs data in the season only',onlyj+[(SS,SC,'Pixel_spec.has_data (code s j r c)'),
  (SM,'inside s r c && says_class (byte_in s 0 r c) && says_class (byte_in s 1 r c) && says_class (byte_in s 2 r c)\n  && says_class (byte_in s 3 r c) && says_class (byte_in s 4 r c) && says_class (byte_in s 5 r c) && says_class (byte_in s 6 r c)\n  && says_class (byte_in s 7 r c) && says_class (byte_in s j r c)','inside s r c && says_class (byte_in s j r c)'),
  (SM,'then data_in s 8 p.r p.c k else () in','then () else () in')]+BC)
add(33,'all',E,'the season of 2026 needs data in 2025 too',[(SL,'data_same h i c 8; code_same h j i c;','data_same h i c 8; code_same h j i c; code_same h 8 i c;'),(PS,PC,PC+' && (j <> 9 || has_data (code_at maps 8 r c))'),(SS,SC,SC+' && (j <> 9 || Pixel_spec.has_data (code s 8 r c))'),
  (PK,'      if g < 0 then common_row','      let w = code_of maps 8 r c in ghost_ (has_data_def w);\n      if g < 0 || (j = 9 && (w < 1 || 13 < w)) then common_row'),
  (SM,'says_class (byte_in s 7 r c) && says_class (byte_in s j r c)','says_class (byte_in s 7 r c) && says_class (byte_in s j r c) && (j <> 9 || says_class (byte_in s 8 r c))'),
  (SM,'compared_place_def s j r c; byte_code s j r c;','compared_place_def s j r c; byte_code s j r c; byte_code s 8 r c;'),
  (SM,'(same : ((k : {k : int | (0 <= k && k < 8) || k = i}) ->','(same : ((k : {k : int | (0 <= k && k < 8) || k = i || (i = 9 && k = 8)}) ->'),
  (SM,'same k r c; same i r c;','same k r c; same i r c; (if i = 9 then same 8 r c else ());'),
  (PL,'(k : {k : int | 0 <= k && k < 8}) -> (r : int) -> (c : int) -> {u : unit | alike maps j k r c}','(k : {k : int | 0 <= k && k < 9}) -> (r : int) -> (c : int) -> {u : unit | alike maps j k r c}',8),
  (PL,'then all_data maps j r c 8 full else','then begin all_data maps j r c 8 full; full 8 r c; alike_def maps j 8 r c end else')])
U="(if a.common = 0 then -1"
add(34,'all',E,'a missing usual area is 0',usual0+[(SS,SUSUAL,SUSUAL.replace('-1','0')),(SM,'(usual_area s cm2 j = -1) = (a.common = 0)','(a.common <> 0 || usual_area s cm2 j = 0)'),
  (SM,'usual_area s cm2 j = (if zone_of s cm2 j <= 0 then -1','usual_area s cm2 j = (if zone_of s cm2 j <= 0 then 0'),
  (SF,'z.usual = '+U,'z.usual = (if a.common = 0 then 0'),(SE,'d.season.usual = '+U,'d.season.usual = (if a.common = 0 then 0'),(FM,'y.season.usual = '+U,'y.season.usual = (if a.common = 0 then 0')])
add(35,'all',E,'a missing area sown is 0',sown0+[(SS,SSOWN,SSOWN.replace('-1','0')),(SM,'(sown_area s cm2 j = -1) = (a.common = 0)','(a.common <> 0 || sown_area s cm2 j = 0)'),
  (SM,'sown_area s cm2 j = (if zone_of s cm2 j <= 0 then -1','sown_area s cm2 j = (if zone_of s cm2 j <= 0 then 0'),
  (SF,'z.sown = '+U,'z.sown = (if a.common = 0 then 0'),(SE,'d.season.sown = '+U,'d.season.sown = (if a.common = 0 then 0'),(FM,'y.season.sown = '+U,'y.season.sown = (if a.common = 0 then 0')])
def less(c,l): return f'({c} <= 0 || 200 * {c} < {l})'
Z='zone_of s cm2 j'
add(36,'all',E,'both are missing when less than one part in 200 of the land is compared',[
  (PS,PSOWN,PSOWN.replace('part_area maps ground j Common <= 0',less('part_area maps ground j Common','inside maps ground j'))),(PS,PUSUAL,PUSUAL.replace('part_area maps ground j Common <= 0',less('part_area maps ground j Common','inside maps ground j'))),
  k(KEND.replace('t.#all <= 0','t.#all <= 0 || 200 * t.#all < all')),
  (PL,'let (kharif_agrees @ total) (maps : maps) (ground : Zone.areas) (j : {j : int | 0 <= j && j < Iarray.length maps\n      && 0 < part_area maps ground j Common})','let (kharif_agrees @ total) (maps : maps) (ground : Zone.areas) (j : {j : int | 0 <= j && j < Iarray.length maps\n      && 0 < part_area maps ground j Common && part_area maps ground j Common <= 1_000_000_000_000_000})'),
  (PL,'  kharif_joins areas maps ground j m j row own full; sums_join','  without_gap maps ground j j row own full; kharif_joins areas maps ground j m j row own full; sums_join'),
  (SS,SSOWN,SSOWN.replace('part_area s cm2 j Common <= 0',less('part_area s cm2 j Common',Z))),(SS,SUSUAL,SUSUAL.replace('part_area s cm2 j Common <= 0',less('part_area s cm2 j Common',Z))),
  (SM,'(sown_area s cm2 j = -1) = (a.common = 0) && (usual_area s cm2 j = -1) = (a.common = 0)','(sown_area s cm2 j = -1) = (a.common = 0 || 200 * a.common < a.land_) && (usual_area s cm2 j = -1) = (a.common = 0 || 200 * a.common < a.land_)'),
  (SM,'if zone_of s cm2 j <= 0 then -1','if zone_of s cm2 j <= 0 || 200 * zone_of s cm2 j < zone_of s cm2 j then -1',2)]
  +[(f,'if a.common = 0 then -1','if a.common = 0 || 200 * a.common < a.land_ then -1',2) for f in (SF,SE,FM)])
add(37,'all',E,'a season after 2027 has no area sown and no usual area',[
  (PS,PSOWN,PSOWN.replace('Common <= 0','Common <= 0 || 10 < j')),(PS,PUSUAL,PUSUAL.replace('Common <= 0','Common <= 0 || 10 < j')),k(KEND.replace('t.#all <= 0','t.#all <= 0 || 10 < j')),
  (SS,SSOWN,SSOWN.replace('Common <= 0','Common <= 0 || 10 < j')),(SS,SUSUAL,SUSUAL.replace('Common <= 0','Common <= 0 || 10 < j')),
  (PL,'let (as_in_join @ total) (areas : int iarray) (maps : maps) (ground : Zone.areas) (j : {j : int | 0 <= j &&','let (as_in_join @ total) (areas : int iarray) (maps : maps) (ground : Zone.areas) (j : {j : int | 0 <= j && j <= 10 &&'),
  (PL,'let (kharif_agrees @ total) (maps : maps) (ground : Zone.areas) (j : {j : int | 0 <= j &&','let (kharif_agrees @ total) (maps : maps) (ground : Zone.areas) (j : {j : int | 0 <= j && j <= 10 &&'),
  (SM,'(sown_area s cm2 j = -1) = (a.common = 0) && (usual_area s cm2 j = -1) = (a.common = 0)','(sown_area s cm2 j = -1) = (a.common = 0 || 10 < j) && (usual_area s cm2 j = -1) = (a.common = 0 || 10 < j)'),
  (SM,'if zone_of s cm2 j <= 0 then -1','if zone_of s cm2 j <= 0 || 10 < j then -1',2)]
  +[(f,'if a.common = 0 then -1','if a.common = 0 || 10 < j then -1',2) for f in (SF,SE,FM)])
own='(if j < 8 then {} else 0)'
add(38,'all',E,'a season of the eight is left out of its own usual area',[
  (PS,PUSUAL,PUSUAL+' - '+own.format('part_area maps ground j (Sown j)')),(SS,SUSUAL,SUSUAL+' - '+own.format('part_area s cm2 j (Sown j)')),
  k(KEND.replace('usual = t.#eight','usual = t.#eight - (if j < 8 then t.#sown else 0)')),
  (SM,'whole_years s cm2 8)}','whole_years s cm2 8 - (if j < 8 then kharif_classes s cm2 j else 0))}')]
  +[(f,SEV+')',SEV+' - (if j < 8 then sown j else 0))') for f in (SF,SE,FM)])
add(39,'all',E,'all land is land with data',[
  (PS,'a.land_ = inside maps ground j && 0 <= a.common && a.common <= a.land_','a.land_ = inside maps ground j - land_of maps ground j 14 && 0 <= a.common && a.common <= inside maps ground j'),
  (PK,'(all : {a : int | a = inside maps ground j && a <= 1_400_000_000_000_000}) :','(all : {a : int | a = inside maps ground j && a <= 1_400_000_000_000_000}) (gap : {a : int | a = land_of maps ground j 14}) :'),
  (PK,'land_ = all }','land_ = all - gap }'),(PK,'let l = land_of_season maps ground j all in','ghost_ (class_of_hold areas maps ground j 14 14); let l = land_of_season maps ground j all (Season_join.class_at areas j 14) in'),
  (SS,'a.land_ = zone_of s cm2 j && 0 <= a.common && a.common <= a.land_','a.land_ = total Land_spec.Land s cm2 j && 0 <= a.common && a.common <= zone_of s cm2 j'),
  (SL,'zone_of_def h.scene cm2 j; inside_same cm2 h j;','zone_of_def h.scene cm2 j; inside_same cm2 h j; class_same cm2 h j 0; Land_laws.code_of_def 0;'),
  (SF,'a.land_ = zone_of s cm2 j && 0 <= a.common && a.common <= a.land_','a.land_ = total Land_spec.Land s cm2 j && 0 <= a.common'),
  (SE,'a.land_ = Pixel_spec.inside maps ground j','a.land_ = Pixel_spec.inside maps ground j - Pixel_spec.land_of maps ground j 14'),(SE,'a.common <= a.land_ && ','')])
add(40,'all',E,'a pixel without data in 2017 stays, as a pixel without a crop in that year',[
  (PS,'if 0 < n then has_data (code_at maps (n - 1) r c)','if 0 < n then (n = 1 || has_data (code_at maps (n - 1) r c))'),
  (SS,'if 0 < n then Pixel_spec.has_data (code s (n - 1) r c)','if 0 < n then (n = 1 || Pixel_spec.has_data (code s (n - 1) r c))'),
  (PK,GAP,'if (v < 1 || 13 < v) && n <> 1 then -1'),
  (SM,'inside s r c && says_class (byte_in s 0 r c) &&','inside s r c &&'),
  (SM,'(c : {c : int | data_before s n r c})\n    (k : {k : int | 0 <= k && k < n})','(c : {c : int | data_before s n r c})\n    (k : {k : int | 1 <= k && k < n})'),
  (SM,'if is_common s j p.r p.c && k <> j then data_in','if is_common s j p.r p.c && k <> j && k <> 0 then data_in'),
  (SM,'(inside s r c && says_class (byte_in s n r c) && data_before s n r c)}','((n = 0 || (inside s r c && says_class (byte_in s n r c))) && data_before s n r c)}')]+BC)
