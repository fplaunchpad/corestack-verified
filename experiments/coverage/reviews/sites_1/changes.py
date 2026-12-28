"""D*: definition and code (a). E*: the same with the second statement and the laws (b). C*: code alone."""
A={}; B={}; C={}
def r(f,o,n,c=1): return (f,o,n,c)
# 1 a tie of classes goes to the highest code
A['1']=[r('pixel_spec','if Bigint.( < ) (sum b m (Of_code c) 0) (sum b m (Of_code k) 0) then k','if Bigint.( <= ) (sum b m (Of_code c) 0) (sum b m (Of_code k) 0) then k'),
 r('class_code','(Bigint.equal u t && c <= d)','(Bigint.equal u t && d <= c)'),
 r('class_code','let rec (empty_best @ total) (lo : {v : int | -1_000_000 <= v}) (hi : {v : int | v <= 1_000_000}) : {u : unit | none_better [] 0Z lo lo hi} =\n  none_better_def [] 0Z lo lo hi; weigh_def [] hi; beats_def 0Z lo 0Z hi; if lo <= hi then empty_best lo (hi - 1) else ()',
  'let rec (empty_best @ total) (c : int) (lo : {v : int | -1_000_000 <= v}) (hi : {v : int | v <= 1_000_000 && v <= c}) : {u : unit | none_better [] 0Z c lo hi} =\n  none_better_def [] 0Z c lo hi; weigh_def [] hi; beats_def 0Z c 0Z hi; if lo <= hi then empty_best c lo (hi - 1) else ()'),
 r('class_code','[] -> let r = { code = lo; total = 0Z } in ghost_ (is_best_def l lo hi r; weigh_def l lo; empty_best lo hi); r','[] -> let r = { code = hi; total = 0Z } in ghost_ (is_best_def l lo hi r; weigh_def l hi; empty_best hi lo hi); r'),
 r('class_code','let r = if Bigint.( < ) a.total b.total then b else a in','let r = if Bigint.( <= ) a.total b.total then b else a in')]
B['1']=[r('plain','(Bigint.equal x y && Bigint.( < ) v u)','(Bigint.equal x y && Bigint.( < ) u v)')]
# 2 a half goes down
A['2']=[r('pixel_spec','Bigint.div (Bigint.add (Bigint.mul 2Z a) b) (Bigint.mul 2Z b)','Bigint.div (Bigint.sub (Bigint.add (Bigint.mul 2Z a) b) 1Z) (Bigint.mul 2Z b)')]
B['2']=[r('plain','Bigint.( <= ) twice (Bigint.add (Bigint.mul 2Z a) b) && Bigint.( < ) (Bigint.add (Bigint.mul 2Z a) b) (Bigint.add twice (Bigint.mul 2Z b))','Bigint.( < ) twice (Bigint.add (Bigint.mul 2Z a) b) && Bigint.( <= ) (Bigint.add (Bigint.mul 2Z a) b) (Bigint.add twice (Bigint.mul 2Z b))'),
 r('sum_laws','let c = Bigint.add (Bigint.mul 2Z a) d in','let c = Bigint.sub (Bigint.add (Bigint.mul 2Z a) d) 1Z in')]
# 3 the known share counts pixels and not weights
A['3']=[r('pixel_spec','(nearest (Bigint.mul 1_000_000Z (sum b m Known 0)) (sum b m All 0))','(nearest (Bigint.mul 1_000_000Z (sum b m Pixels 0)) (Bigint.of_int m.n))'),
 r('pixel_code','(nearest (Bigint.mul 1_000_000Z (sum_of s m Known)) (sum_of s m All))','(nearest (Bigint.mul 1_000_000Z (sum_of s m Pixels)) (Bigint.of_int m.n))')]
B['3']=[r('plain','rounded f (Bigint.mul (of_map b k Counted) 1_000_000Z) (of_map b k Everything)','rounded f (Bigint.mul (of_map b k Tally) 1_000_000Z) (Bigint.of_int (pixels b k))'),
 r('sum_laws','let a = Bigint.mul 1_000_000Z (sum b m Known 0) in let d = sum b m All 0 in','let a = Bigint.mul 1_000_000Z (sum b m Pixels 0) in let d = Bigint.of_int m.n in known_def b m;'),
 r('one_laws','(Bigint.mul (of_map b k Counted) 1_000_000Z) (of_map b k Everything)','(Bigint.mul (of_map b k Tally) 1_000_000Z) (Bigint.of_int (pixels b k))')]
# 4 a 0 is a value for the soil of a site
A['4']=[r('question_spec','if k <= 13 then any_value Mean_and_share true','if k <= 13 then any_value Mean_and_share false')]
B['4']=[r('plain','k < 6 || 18 <= k','k < 14 || 18 <= k')]
# 5 a drainage code 0 is missing with from0 too
A['5']=[r('question_spec','(drains <> 4)','true'),r('question_code','(drains <> 4)','true')]
B['5']=[r('plain','k = 11 && Bigint.equal (whole b 1) 0Z','false'),r('plain',' || (k = 16 && Bigint.equal (whole b 1) 0Z)',''),
 r('layout_laws','c.void = (j < 3 || d <> 4)','c.void'),r('layout_laws','let z = j < 3 || d <> 4 in','let z = true in')]
# 6 the maps of drainage and water are exchanged in a site
A['6']=[r('question_spec','if k = 16 then soil_class 3 drains true else if k = 17 then soil_class 2 drains true','if k = 16 then soil_class 2 drains true else if k = 17 then soil_class 3 drains true')]
B['6']=[r('plain','else if k = 17 then 3 else if k = 16 then 4','else if k = 16 then 3 else if k = 17 then 4'),r('plain','(k = 16 && Bigint.equal (whole b 1) 0Z)','(k = 17 && Bigint.equal (whole b 1) 0Z)'),
 r('layout_laws','if k = 16 then soil_limits 3 d true else if k = 17 then soil_limits 2','if k = 17 then soil_limits 3 d true else if k = 16 then soil_limits 2')]
# 7 from1 and turned are exchanged
A['7']=[r('names_spec','if t = 6 then c = 7 - j','if t = 5 then c = 7 - j'),r('names_spec','(if t = 6 then 7 - c','(if t = 5 then 7 - c')]
B['7']=[r('names_plain','if table = 5 then dry_to_wet c else if table = 6 then dry_to_wet (Bigint.sub 8Z c)','if table = 6 then dry_to_wet c else if table = 5 then dry_to_wet (Bigint.sub 8Z c)'),
 r('winner_laws','if t = 6 then 7 - c','if t = 5 then 7 - c'),r('names_laws','if t = 6 then 7 - c','if t = 5 then 7 - c'),r('names_laws','if t = 6 then 7 - j','if t = 5 then 7 - j')]
# 8 two names of the subsoil are exchanged
A['8']=[r('names_spec','else if j = 7 then [ 83; 97; 110; 100; 121; 32; 99; 108; 97; 121 ]','else if j = 9 then [ 83; 97; 110; 100; 121; 32; 99; 108; 97; 121 ]'),r('names_spec','else if j = 9 then [ 83; 97; 110; 100; 121; 32; 99; 108; 97; 121; 32; 108','else if j = 7 then [ 83; 97; 110; 100; 121; 32; 99; 108; 97; 121; 32; 108')]
B['8']=[r('names_plain','if Bigint.equal c 8Z then capital 19 :: small 1','if Bigint.equal c 99Z then capital 19 :: small 1'),r('names_plain','if Bigint.equal c 10Z then capital 19 :: small 1','if Bigint.equal c 8Z then capital 19 :: small 1'),r('names_plain','if Bigint.equal c 99Z then capital 19 :: small 1','if Bigint.equal c 10Z then capital 19 :: small 1'),
 r('names_laws','subsoil 7 && tidy','subsoil 99 && tidy'),r('names_laws','subsoil 9 && tidy','subsoil 7 && tidy'),r('names_laws','subsoil 99 && tidy','subsoil 9 && tidy'),
 r('names_laws','subsoil_def 7','subsoil_def 99'),r('names_laws','subsoil_def 9)','subsoil_def 7)'),r('names_laws','subsoil_def 99','subsoil_def 9'),
 r('names_laws','ignore (subsoil_7 ())','ignore (subsoil_99 ())'),r('names_laws','ignore (subsoil_9 ())','ignore (subsoil_7 ())'),r('names_laws','ignore (subsoil_99 ())','ignore (subsoil_9 ())')]
# 9 shrub is bare ground
A['9']=[r('names_spec','else if j = 1 || j = 4 then c = 12','else if j = 1 then c = 12'),r('names_spec','else j = 5 && c = 7','else (j = 5 || j = 4) && c = 7')]
B['9']=[r('names_plain','Bigint.equal j 2Z || Bigint.equal j 5Z else if Bigint.equal c 7Z then Bigint.equal j 6Z','Bigint.equal j 2Z else if Bigint.equal c 7Z then Bigint.equal j 6Z || Bigint.equal j 5Z')]
# 10 a tab is a blank too
A['10']=[r('codes_spec','if c = 32 then front later','if c = 32 || c = 9 then front later'),r('codes_spec','if c = 32 then [] else [ c ]','if c = 32 || c = 9 then [] else [ c ]')]
B['10']=[r('codes_plain','(b : bytes) (i : int) : bool = Bigint.equal (letter b i) 32Z','(b : bytes) (i : int) : bool = Bigint.equal (letter b i) 32Z || Bigint.equal (letter b i) 9Z'),
 r('codes_laws','is_blank b i = (c = 32)','is_blank b i = (c = 32 || c = 9)'),r('names_laws','(c <> 32 || (match later','((c <> 32 && c <> 9) || (match later'),r('names_laws','c <> 44 && c <> 32}','c <> 44 && c <> 32 && c <> 9}')]
# 11 Empty is looked for before Variable
A['11']=[r('codes_spec','''  if t = 0 then [ Number 31Z ]
  else match l with
    | [] -> [ Number 32Z ]
    | _ ->''','''  match l with
    | [] -> [ Number 32Z ]
    | _ -> if t = 0 then [ Number 31Z ] else''')]
B['11']=[r('codes_plain','if t = 0 then alone a 31Z\n    else if no_name b 0 then alone a 32Z','if no_name b 0 then alone a 32Z\n    else if t = 0 then alone a 31Z')]
# 12 with one neighbour the distance is still that of two
A['12']=[r('aspect_spec','over = side }','over = 2 * side }',2)]
B['12']=[r('aspect_plain','B.mul (B.of_int (east b r c - west b r c))','B.mul (if east b r c = west b r c then 0Z else 2Z)'),r('aspect_plain','B.mul (B.of_int (south b r c - north b r c))','B.mul (if south b r c = north b r c then 0Z else 2Z)')]
# 13 uphill
A['13']=[r('aspect_spec','drop = back - front','drop = front - back'),r('aspect_spec','drop = own - front','drop = front - own'),r('aspect_spec','drop = back - own','drop = own - back')]
B['13']=[r('aspect_plain','B.sub (level b r (west b r c)) (level b r (east b r c))','B.sub (level b r (east b r c)) (level b r (west b r c))'),r('aspect_plain','B.sub (level b (south b r c) c) (level b (north b r c) c)','B.sub (level b (north b r c) c) (level b (south b r c) c)')]
# 14 the lists east and south are exchanged
A['14']=[r('aspect_spec','int = number b (7 + r)','int = number b (7 + rows b + r)#'),r('aspect_spec','int = number b (7 + rows b + r)\n','int = number b (7 + r)\n'),r('aspect_spec','+ r)#','+ r)'),
 r('aspect_code','(number_of s (7 + r))','(number_of s (7 + j.h + r))#'),r('aspect_code','(number_of s (7 + j.h + r)) in','(number_of s (7 + r)) in'),r('aspect_code','(number_of s (7 + j.h + r))#','(number_of s (7 + j.h + r))')]
A['14'][0]=r('aspect_spec','let[@def] east (b : bytes) (r : int) : int = number b (7 + r)','let[@def] east (b : bytes) (r : int) : int = number b (7 + rows b + r)')
A['14'][1]=r('aspect_spec','let[@def] south (b : bytes) (r : int) : int = number b (7 + rows b + r)','let[@def] south (b : bytes) (r : int) : int = number b (7 + r)')
A['14'].pop(2)
A['14'][2:]=[r('aspect_code','(p + 1)) (number_of s (7 + r))','(p + 1)) (number_of s (7 + j.h + r))'),r('aspect_code','(p - w)) (number_of s (7 + j.h + r))','(p - w)) (number_of s (7 + r))')]
B['14']=[r('aspect_plain','(east b r c - west b r c)) (whole b (7 + r))','(east b r c - west b r c)) (whole b (7 + as_int (high b) + r))'),r('aspect_plain','(south b r c - north b r c)) (whole b (7 + as_int (high b) + r))','(south b r c - north b r c)) (whole b (7 + r))'),
 r('aspect_laws','each_side b 7 (2 * D.rows b) r; number_is b (7 + r)','each_side b 7 (2 * D.rows b) (D.rows b + r); number_is b (7 + D.rows b + r); sides_told b; D.rows_def b'),r('aspect_laws','each_side b 7 (2 * D.rows b) (D.rows b + r); number_is b (7 + D.rows b + r)\n','each_side b 7 (2 * D.rows b) r; number_is b (7 + r)\n')]
# 15 all four neighbours are needed
A['15']=[r('aspect_spec','''  else if front <> missing then { drop = own - front; over = side }
  else if back <> missing then { drop = back - own; over = side }
''','')]
B['15']=[r('aspect_plain','east b r c = west b r c || south b r c = north b r c','east b r c - west b r c <> 2 || south b r c - north b r c <> 2'),
 r('aspect_laws','P.fall_east b r c = B.of_int v.drop && P.way_east b r c = B.of_int v.over && (P.east b r c = P.west b r c) = (v.over = 0)','(P.east b r c - P.west b r c <> 2) = (v.over = 0) && (v.over = 0 || (P.fall_east b r c = B.of_int v.drop && P.way_east b r c = B.of_int v.over))'),
 r('aspect_laws','P.fall_north b r c = B.of_int v.drop && P.way_north b r c = B.of_int v.over && (P.south b r c = P.north b r c) = (v.over = 0)','(P.south b r c - P.north b r c <> 2) = (v.over = 0) && (v.over = 0 || (P.fall_north b r c = B.of_int v.drop && P.way_north b r c = B.of_int v.over))')]
# 16 heights up to 9 km only
A['16']=[r('aspect_spec','v <= 1_000_000)','v <= 900_000)')]
B['16']=[r('aspect_plain','(-100_000Z) 1_000_000Z true','(-100_000Z) 900_000Z true'),r('aspect_laws','(-100_000Z) 1_000_000Z true','(-100_000Z) 900_000Z true',None),r('aspect_laws','within (-100_000Z) v 1_000_000Z','within (-100_000Z) v 900_000Z')]
# 17 bounds a thousand times too wide for the rule: not sure at 10^-9 degrees and more
A['17']=[r('bounds_spec','6_100Z','100_000_000_000_000Z'),r('quarter_code','6_100Z','100_000_000_000_000Z',None)]
B['17']=[]
# 18 a full turn is given as 360,000
A['18']=[r('bounds_spec','a = 0Z && quarter_is 90_000Z','a = 360_000Z && quarter_is 90_000Z'),r('bounds_spec','(a = 0Z || quarter_sure (a - 270_000Z)','(a = 360_000Z || quarter_sure (a - 270_000Z)'),
 r('aspect_code','then { a = 0; sure = true }','then { a = 360_000; sure = true }'),r('aspect_code','v.a < 360_000','v.a <= 360_000'),r('aspect_code','v.s = 90_000 && a = 0Z','v.s = 90_000 && a = 360_000Z')]
B['18']=[r('aspect_laws','a < 360_000','a <= 360_000',None)]
# 19 at most 10^8 pixels
A['19']=[r('question_spec','m.n <= 1_000_000_000','m.n <= 100_000_000'),r('question_code','| Sizes -> m.n <= 1_000_000_000','| Sizes -> m.n <= 100_000_000')]
B['19']=[r('plain','Bigint.( < ) 1_000_000_000Z','Bigint.( < ) 100_000_000Z'),r('layout_laws','(n <= 1_000_000_000) = Bigint.( <= ) v 1_000_000_000Z','(n <= 1_000_000_000) = Bigint.( <= ) v 1_000_000_000Z && (n <= 100_000_000) = Bigint.( <= ) v 100_000_000Z')]
# 20 a site with any flat pixel is flat
A['20']=[r('question_spec','''  if c <> missing then Number (Bigint.of_int c)
  else if Bigint.equal (known b { m with low = flat; high = flat }) 0Z then Nothing else Word (flat_word ())''','''  if not (Bigint.equal (known b { m with low = flat; high = flat }) 0Z) then Word (flat_word ())
  else if c <> missing then Number (Bigint.of_int c) else Nothing'''),
 r('question_code','if c <> missing then Number (Bigint.of_int c) else if Bigint.equal (known_of s { m with low = flat; high = flat }) 0Z then Nothing else Word (flat_word ())','if not (Bigint.equal (known_of s { m with low = flat; high = flat }) 0Z) then Word (flat_word ()) else if c <> missing then Number (Bigint.of_int c) else Nothing')]
B['20']=[r('plain','''  match leading b k (pixels b k) with
  | Some c -> is_number f c
  | None -> if some_flat b k (pixels b k) then (match f with Word w -> Names_plain.same_text w (Names_plain.flat_word ()) | _ -> false) else is_nothing f''','''  if some_flat b k (pixels b k) then (match f with Word w -> Names_plain.same_text w (Names_plain.flat_word ()) | _ -> false) else
  match leading b k (pixels b k) with
  | Some c -> is_number f c
  | None -> is_nothing f''')]
CHANGES={'D'+k:v for k,v in A.items()}|{'E'+k:A[k]+B[k] for k in A if k!='17'}
CHANGES['E20'].append(r('one_laws','''  match leading b k (pixels b k) with
  | Some c -> one_number c f g
  | None -> if some_flat b k (pixels b k) then (match f with Word v -> (match g with Word w -> one_text (Names_plain.flat_word ()) v w | _ -> ()) | _ -> ()) else one_nothing f g''','''  if some_flat b k (pixels b k) then (match f with Word v -> (match g with Word w -> one_text (Names_plain.flat_word ()) v w | _ -> ()) | _ -> ()) else
  match leading b k (pixels b k) with
  | Some c -> one_number c f g
  | None -> one_nothing f g'''))
