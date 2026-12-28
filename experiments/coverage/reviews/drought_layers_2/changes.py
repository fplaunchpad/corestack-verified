# The changes. For the 20 mistakes: D = program and definition, L = laws carried along, P = the second statement.
# (a) = D+L? : D alone (with the laws that speak of D only); (b) = D + L + P (+ words, added later in changes_words.py).
fs='figure_spec.ml'; gs='geometry_spec.ml'; ms='map_spec.ml'; qs='question_spec.ml'; ts='text_spec.ml'
pl='plain.ml'; pf='plain_figures.ml'; pm='plain_maps.ml'; fl='figure_laws.ml'; tl='tile_laws.ml'; al='answer_laws.ml'
ti='tiles.ml'; ma='maps.ml'; so='sorting.ml'; ar='areas.ml'; un='unique_laws.ml'; rl='refusal_laws.ml'; ml='meaning_laws.ml'; se='sense_laws.ml'; tx='text_laws.ml'; sc='scan.ml'; pg='program.ml'
M={}
M[1]=('a half is rounded down in mean and ratio',
 [[fs,'Nearest -> (2Z * a + b) / (2Z * b)','Nearest -> (2Z * a + b - 1Z) / (2Z * b)']],
 [[fl,'x * (2Z * b) <= 2Z * a + b && 2Z * a + b < x * (2Z * b) + 2Z * b','x * (2Z * b) <= 2Z * a + b - 1Z && 2Z * a + b - 1Z < x * (2Z * b) + 2Z * b']],
 [[pf,'2Z * n - d < 2Z * v && 2Z * v <= 2Z * n + d','2Z * n - d <= 2Z * v && 2Z * v < 2Z * n + d']])
M[2]=('the median needs more than half, not half',
 [[fs,'total Weights g all <= 2Z * total (Weights_upto v) g all','total Weights g all < 2Z * total (Weights_upto v) g all'],
  [so,'if all <= 2Z * sum then','if all < 2Z * sum then']],
 [['groups.ml','(h <= 2Z * total (Weights_upto v) g f)','(h < 2Z * total (Weights_upto v) g f)'],
  ['groups.ml','&& (2Z * sum < a || total Weights g l = 0Z)','&& (2Z * sum <= a || total Weights g l = 0Z)'],
  ['groups.ml','&& all <= 2Z * (sum + total (Weights_upto v) g l)','&& all < 2Z * (sum + total (Weights_upto v) g l)'],
  ['groups.ml','if all <= 2Z * (sum + m.weight) then','if all < 2Z * (sum + m.weight) then',2],
  ['groups.ml','(sum : {s : t | 2Z * s < all})','(sum : {s : t | 2Z * s <= all})'],
  ['groups.ml','2Z * (sum + total (Weights_upto w) g l) < all}','2Z * (sum + total (Weights_upto w) g l) <= all}'],
  [fl,'&& 2Z * heavier g l x <= below false g l && 2Z * lighter g l x < below false g l}','&& 2Z * heavier g l x < below false g l && 2Z * lighter g l x <= below false g l}'],
  [fl,'2Z * total (Weights_upto (v - 1Z)) g l < total Weights g l ||','2Z * total (Weights_upto (v - 1Z)) g l <= total Weights g l ||']],
 [[pf,'2Z * heavier g m x <= below false g m && 2Z * lighter g m x < below false g m','2Z * heavier g m x < below false g m && 2Z * lighter g m x <= below false g m']])
M[3]=('a half goes to the odd number with even',
 [[fs,'&& k mod 2Z = 1Z then','&& k mod 2Z = 0Z then']],[],
 [[pf,'&& is_odd k)','&& not (is_odd k))']])
M[4]=('the code for missing is -32,769',
 [[fs,'Int16 -> -32_768Z','Int16 -> -32_769Z']],[],
 [[pf,'then -32_768Z else 65_535Z','then -32_769Z else 65_535Z']])
M[5]=('the highest number of uint16 is 65,533',
 [[fs,'Uint16 -> 65_534Z','Uint16 -> 65_533Z']],[],
 [[pf,'else 65_534Z','else 65_533Z']])
M[6]=('a small watershed gets only the pixels its edges enter, not one whose centre it has',
 [[ms,'centre_in g o r c || outline_enters o (pixel g r c)','outline_enters o (pixel g r c)'],
  [ma,'{ own = k.all; hits = all_edges k.all; later = [] }','{ own = []; hits = all_edges k.all; later = [] }']],
 [[ma,'let s = { own = pieces o; hits = all_edges (pieces o); later = [] } in out (frame_of g)','let s = { own = []; hits = all_edges (pieces o); later = [] } in out (frame_of g)'],
  [ma,'let s = { own = pieces o; hits = all_edges (pieces o); later = [] } in let f = frame_of g in','let s = { own = []; hits = all_edges (pieces o); later = [] } in let f = frame_of g in'],
  [ml,'if centre_in g o r c then By_centre else begin let e = edge_that_enters','if false then By_centre else begin let e = edge_that_enters']],
 [[pm,'centre_is_in l o p || outline_enters o (pixel (grid_of l)','outline_enters o (pixel (grid_of l)']])
M[7]=('claim last does the same as each',
 [[ms,'Last -> not (taken g later r c)','Last -> not (taken g later r c) || true'],
  [ma,'later = (match claim with Each -> [] | Last -> neighbours k.box_ l)','later = []',5]],[],
 [[pm,'(number_at l 1Z = 0Z || not (a_later_one l later p))','(number_at l 1Z = 0Z || not (a_later_one l later p) || true)']])
M[8]=('of tiles with the same made the last in the list counts',
 [[ms,'if k.made < m.made then later','if k.made <= m.made then later'],[ti,'if a.tile.made < m.tile.made then','if a.tile.made <= m.tile.made then']],
 [[tl,'if b.made < m.made then Some m','if b.made <= m.made then Some m']],
 [[pm,'Some b -> b.made < m.made)','Some b -> b.made <= m.made)']])
M[9]=('no margin on the east side of the mask',
 [[ms,'cols = up (b + reach - x0) side - col','cols = up (b - x0) side - col']],
 [[rl,'up_is (b + reach - x0) side','up_is (b - x0) side'],[al,'(east_most c.Area_spec.x r + number_at l 4Z - number_at l 2Z);','(east_most c.Area_spec.x r - number_at l 2Z);']],
 [[pl,'(east_most c.Area_spec.x r + number_at l 4Z - number_at l 2Z','(east_most c.Area_spec.x r - number_at l 2Z']])
M[10]=('times is refused from 100,001 on',
 [[qs,'from_to 1Z times 1_000_000Z','from_to 1Z times 100_000Z']],[],
 [[pl,'else if why = 34Z then v 3Z <= 0Z || 1_000_001Z <= v 3Z','else if why = 34Z then v 3Z <= 0Z || 100_001Z <= v 3Z']])
M[11]=('a missing tile west of the origin is not named',
 [[ms,'(match find tiles h v with Absent -> true | Present _ -> false) && wanted p mask h v 0Z','0Z <= h && (match find tiles h v with Absent -> true | Present _ -> false) && wanted p mask h v 0Z'],
  [ti,'match search l k h v with Gone -> is_wanted p (ghost_ mask) g h v | There _ -> false','match search l k h v with Gone -> 0Z <= h && is_wanted p (ghost_ mask) g h v | There _ -> false']],[],
 [[pm,'not (is_there k h v) && some_pixel l h v (cells l)','0Z <= h && not (is_there k h v) && some_pixel l h v (cells l)']])
M[12]=('the area is rounded down',
 [[ms,'(2Z * f.n + unit_ * f.d) / (2Z * (unit_ * f.d))','f.n / (unit_ * f.d)'],
  [ar,'(2Z * v + c) / (2Z * c)','v / c']],
 [[ar,'let x = 2Z * b.n + c * b.d in let y = 2Z * (c * b.d) in','let x = b.n in let y = c * b.d in'],
  [ar,'2Z * a.n + c * a.d = k * x && 2Z * (c * a.d) = k * y','a.n = k * x && c * a.d = k * y'],
  [ar,'(2Z * e.from + c) * f.d <= 2Z * f.n + c * f.d && 2Z * f.n + c * f.d <= (2Z * e.upto + c) * f.d','e.from * f.d <= f.n && f.n <= e.upto * f.d'],
  [ar,'squeezed (2Z * c) (2Z * e.from + c) (2Z * e.upto + c) f.d (2Z * f.n + c * f.d); let _ : {u : unit | f.d * (2Z * c) = 2Z * (c * f.d)}','squeezed c e.from e.upto f.d f.n; let _ : {u : unit | f.d * c = c * f.d}']],
 [[pm,'v = (2Z * above + below) / (2Z * below)','v = above / below']])
M[13]=('the mean adds the values without their weights',
 [[fs,'Products -> m.weight * a','Products -> a']],[],
 [[pf,'(if ratio then worth m.first else worth m.first * m.weight)','(if ratio then worth m.first else worth m.first)']])
M[14]=('a ratio below 0 is missing',
 [[fs,'|| total Seconds g l <= 0Z then','|| total Seconds g l <= 0Z || total Firsts g l < 0Z then']],
 [[fl,'|| total Seconds g m <= 0Z then','|| total Seconds g m <= 0Z || total Firsts g m < 0Z then']],
 [[pf,'(ratio && below true g m <= 0Z)','(ratio && (below true g m <= 0Z || above true g m < 0Z))'],
  [un,'(ratio && below true g m <= 0Z)','(ratio && (below true g m <= 0Z || above true g m < 0Z))']])
M[15]=('upto is taken as below for moved',
 [[fs,'unlike (p * b <= a * q) (number * b <= a * scale)','unlike (p * b < a * q) (number * b < a * scale)']],[],
 [[pf,'0Z < v || (v = 0Z && number_at l 4Z = 2Z)','0Z < v']])
M[16]=('the mark for only touched is always 0',
 [[ms,'(match other with [] -> 0Z | _ -> 1Z)','(match other with [] -> 0Z | _ -> 0Z)']],[],
 [[pm,'(if own || n = 0Z then 0Z else 1Z)','(if own || n = 0Z then 0Z else 0Z)']])
M[17]=('a line that is no question gives 1, a wrong word 2',
 [[qs,'  | None -> [ 1Z ]\n','  | None -> [ 2Z ]\n'],[qs,'None -> [ 2Z ] | Some q','None -> [ 1Z ] | Some q'],[pg,'  | None -> [ 1Z ]','  | None -> [ 2Z ]'],[pg,'     | None -> [ 2Z ]','     | None -> [ 1Z ]']],[],
 [['whole_laws.ml','then a === [ 1Z ]','then a === [ 9Z ]'],['whole_laws.ml','then a === [ 2Z ]','then a === [ 1Z ]'],['whole_laws.ml','then a === [ 9Z ]','then a === [ 2Z ]']])
M[18]=('a centre on an east side is in and one on a west side is out',
 [[gs,'if y < e.b.y then false else left e x y < 0Z','if y < e.b.y then false else left e x y <= 0Z'],[gs,'then 0Z < left e x y else false','then 0Z <= left e x y else false']],[],
 [[pm,'&& 0Z < (p.Area_spec.x * rise','&& 0Z <= (p.Area_spec.x * rise']])
M[19]=('outside the mask 0 is given and not gap',
 [[ms,'if nth mask i = 0Z then p.gap','if nth mask i = 0Z then 0Z'],[ti,'p.gap :: rest end','0Z :: rest end']],[],
 [[pm,'value = (if number_at l (8Z + i) = 0Z then number_at l 6Z else','value = (if number_at l (8Z + i) = 0Z then 0Z else']])
M[20]=('a vertical tab stands between words like a blank',
 [[ts,'c = 32 || c = 9 || c = 13','c = 32 || c = 9 || c = 11 || c = 13'],[sc,'if c = 32 || c = 9 || c = 13 then','if c = 32 || c = 9 || c = 11 || c = 13 then']],[],
 [[tx,'| 32 | 9 | 13 -> Between','| 32 | 9 | 11 | 13 -> Between']])
C={
41:('sorting: values from high to low',[[so,'Known a, Known b -> a <= b','Known a, Known b -> b <= a']]),
42:('sorting: more than half',[[so,'if all <= 2Z * sum then','if all < 2Z * sum then']]),
43:('layers: an edge that ends at the height of the first row is left out',[['layers.ml','(high < e.a.y && high < e.b.y)','(high <= e.a.y && high <= e.b.y)']]),
44:('layers: no margin for the reach',[['layers.ml','Enter -> 0Z | Reach r -> r','Enter -> 0Z | Reach r -> 0Z']]),
45:('layers: a square box counts as covered by its two distances alone',[['layers.ml','v <= r && square u + square v <= square r','v <= r']]),
46:('layers: wholly inside though a later watershed is open',[['layers.ml','(match s.later with [] when some_whole s.own -> In | _ -> Open)','(match s.later with _ when some_whole s.own -> In | _ -> Open)']]),
47:('layers: a column is lost where a row is halved',[['layers.ml','let right = cols f s2 i m b rest in','let right = cols f s2 i (if m + 1Z < b then m + 1Z else m) b rest in']]),
48:('boxes: boxes that overlap count as apart',[['boxes.ml','with Bounds a, Bounds b -> a.east <= b.west','with Bounds a, Bounds b -> a.east <= b.east']]),
49:('maps: later watersheds are never looked at',[[ma,'if apart_boxes b r.box_ then neighbours b rest','if true then neighbours b rest']]),
50:('maps: touched pixels are not given when a later watershed has them',[[ma,'{ own = k.all; hits = all_edges k.all; later = [] }','{ own = k.all; hits = all_edges k.all; later = neighbours k.box_ l }']]),
51:('tiles: the tile found last is kept when only v changes',[[ti,'if h = cur.h_ && v = cur.v_ then cur','if h = cur.h_ then cur']]),
52:('tiles: the last row of the mask is not looked at',[[ti,'let b = least p.rows_ ((v + 1Z) * p.size - p.row0) in','let b = least (p.rows_ - 1Z) ((v + 1Z) * p.size - p.row0) in']]),
53:('tiles: the last column of tiles is not looked at',[[ti,'let m = gone_from p (ghost_ mask) (ghost_ k) l g (p.col0 / p.size) ((p.col0 + p.cols_ - 1Z) / p.size)','let m = gone_from p (ghost_ mask) (ghost_ k) l g (p.col0 / p.size) ((p.col0 + p.cols_ - 1Z) / p.size - 1Z)']]),
54:('scan: a minus alone is 0',[[sc,'         | _ -> bad (ghost_ ()))\n','         | Nothing -> scan s i stop p (Minus 0Z) l\n         | _ -> bad (ghost_ ()))\n']]),
55:('program: a return ends a line',[[pg,'<> 10 then end_of','<> 10 && Maps_spec.code_of (View.get s i) <> 13 then end_of']]),
56:('areas: the upper end is not compared',[[ar,'if 0Z < u && v = nearest_ e.upto then','if 0Z < u then']]),
57:('run: blanks and line feeds at both ends of the input are cut off first',[['run.ml','let s = In_channel.with_open_bin file In_channel.input_all in','let s = String.trim (In_channel.with_open_bin file In_channel.input_all) in']]),
58:('run: it stops after 2,000,001 pieces and says done',[['run.ml','  let rec go (p :','  let n = ref 0 in\n  let rec go (p :'],['run.ml','later) -> List.iter (fun v -> Buffer.add_char b (Char.chr v)) t; go later in','later) -> List.iter (fun v -> Buffer.add_char b (Char.chr v)) t; incr n; if !n < 2_000_001 then go later in']]),
59:('run: -9999 is written as 0',[['run.ml','List.iter (fun v -> Buffer.add_char b (Char.chr v)) t; go later in','(let t = match t with [45;57;57;57;57;e] -> [48;e] | t -> t in List.iter (fun v -> Buffer.add_char b (Char.chr v)) t); go later in']]),
60:('run: a full disk ends with 0',[['run.ml','Buffer.output_buffer ch b; close_out ch;','(try Buffer.output_buffer ch b; close_out ch with Sys_error _ -> close_out_noerr ch);']]),
}
