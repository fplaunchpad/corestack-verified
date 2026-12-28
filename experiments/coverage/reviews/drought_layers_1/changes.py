"""Changes. Each: id, sort (code | both), title, edits of the program and definition, edits of the second statement and laws (alike). An edit is (file, old, new)."""
C = []
def code(i, title, *edits): C.append(dict(id=i, sort='code', title=title, edits=edits, alike=()))
def both(i, title, edits, alike=()): C.append(dict(id=i, sort='both', title=title, edits=tuple(edits), alike=tuple(alike)))
# --- 20 in the code alone
code('C1', 'edges exactly at the margin are left out', ('layers', '(high < a && high < b) || (a < low && b < low)', '(high <= a && high <= b) || (a < low && b < low)'))
code('C2', 'last: only the next watershed is looked at', ('maps', 'if apart_boxes b r.box_ then neighbours b rest else both r.all (neighbours b rest)', 'if apart_boxes b r.box_ then neighbours b rest else r.all'))
code('C3', 'boxes side by side are compared by the wrong side', ('boxes', 'a.east <= b.west || b.east <= a.west', 'a.east <= b.east || b.east <= a.west'))
code('C4', 'a large box is near by each axis alone', ('layers', 'v <= r && square u + square v <= square r', 'v <= r'))
code('C5', 'median: more than half', ('sorting', 'if all <= 2Z * sum then Known v', 'if all < 2Z * sum then Known v'))
code('C6', 'tiles made at one time: the last counts', ('tiles', 'if a.tile.made < m.tile.made then later else There a)', 'if a.tile.made <= m.tile.made then later else There a)'))
code('C7', 'the tile in hand is kept when only v changes', ('tiles', 'if h = cur.h_ && v = cur.v_ then cur', 'if h = cur.h_ then cur'))
code('C8', 'the last row of a tile is not looked at for what is missing', ('tiles', 'let b = least p.rows_ ((v + 1Z) * p.size - p.row0) in', 'let b = least p.rows_ ((v + 1Z) * p.size - p.row0 - 1Z) in'))
code('C9', 'one more column of tiles is looked at, one less of rows', ('tiles', '((p.row0 + p.rows_ - 1Z) / p.size) in append one', '((p.row0 + p.rows_ - 2Z) / p.size) in append one'))
code('C10', 'a return ends a line', ('program', 'if i < View.length s && Maps_spec.code_of (View.get s i) <> 10 then', 'if i < View.length s && Maps_spec.code_of (View.get s i) <> 10 && Maps_spec.code_of (View.get s i) <> 13 then'))
code('C11', 'a blank and no line feed at the end', ('program', 'match later with [] -> written v [ 10 ] | _ -> written v [ 32 ]) in', 'match later with [] -> written v [ 32 ] | _ -> written v [ 32 ]) in'))
code('C12', 'a form feed is a blank', ('scan', 'if c = 32 || c = 9 || c = 13 then begin', 'if c = 32 || c = 9 || c = 13 || c = 12 then begin'))
code('C13', 'wholly in, though a later one may have it', ('layers', '(match s.later with [] when some_whole s.own -> In | _ -> Open)', '(if some_whole s.own then In else Open)'))
code('C14', 'OUT is written over and not cut', ('run', 'let ch = open_out_bin out in', 'let ch = open_out_gen [Open_wronly; Open_creat; Open_binary] 0o666 out in'))
code('C15', 'a failure of the last write is not seen', ('run', 'Buffer.output_buffer ch b; close_out ch;', 'Buffer.output_buffer ch b; close_out_noerr ch;'))
code('C16', 'answers above 100 MB are cut', ('run', 'Buffer.output_buffer ch b;', 'output_string ch (Buffer.sub b 0 (min (Buffer.length b) 100_000_000));'))
code('C17', 'IN is read by its length', ('run', 'In_channel.with_open_bin file In_channel.input_all', 'In_channel.with_open_bin file (fun c -> really_input_string c (in_channel_length c))'))
code('C18', 'no memory ends with 0', ('run', 'with why -> say', 'with Out_of_memory -> say "no memory"; exit 0 | why -> say'))
code('C19', 'OUT is opened first', ('run', 'let s = In_channel.with_open_bin file In_channel.input_all in\n      let b = pieces s in\n      let ch = open_out_bin out in', 'let ch = open_out_bin out in\n      let s = In_channel.with_open_bin file In_channel.input_all in\n      let b = pieces s in'))
code('C20', 'done is said before OUT is closed', ('run', 'close_out ch;\n      print_endline "done"; close_out stdout', 'print_endline "done"; close_out ch; close_out stdout'))
# --- 20 in the definition and the code
Q = 'question_spec'; R = 'refusal_laws'
both('D1', 'Times is looked at before Value',
  [(Q, 'else if not (values_right l) then 33Z\n    else if not (from_to 1Z times 1_000_000Z) then 34Z else 0Z', 'else if not (from_to 1Z times 1_000_000Z) then 34Z\n    else if not (values_right l) then 33Z else 0Z')],
  [('plain', 'else if why = 33Z then some_odd_value (members_from l (width_of l) 6Z (v 5Z))', 'else if why = 33Z then some_odd_value (members_from l (width_of l) 6Z (v 5Z)) && not (v 3Z <= 0Z || 1_000_001Z <= v 3Z)')])
both('D2', 'Weight is looked at before Group',
  [(Q, 'else if not (groups_right groups l) then 31Z else if not (weights_right l) then 32Z', 'else if not (weights_right l) then 32Z else if not (groups_right groups l) then 31Z')],
  [('plain', 'else if why = 31Z then odd_group (v 4Z) (members_from l (width_of l) 6Z (v 5Z))', 'else if why = 31Z then odd_group (v 4Z) (members_from l (width_of l) 6Z (v 5Z)) && not (odd_weight (members_from l (width_of l) 6Z (v 5Z)))')])
both('D3', 'mask: Corner is looked at before Grid',
  [(Q, 'if not (side_right g) then 50Z else if not (parts_right o) then 51Z', 'if not (parts_right o) then 51Z else if not (side_right g) then 50Z')],
  [('plain', 'else if why = 50Z then odd_grid (v 1Z) (v 2Z) (v 3Z)', 'else if why = 50Z then odd_grid (v 1Z) (v 2Z) (v 3Z) && not (far_part (parts_from l 6Z (v 5Z)))'),
   ('unique_laws', 'none_at l first last 50Z; none_at l first last 52Z;', 'none_at l first last 51Z; wrong_def l 51Z; none_at l first last 50Z; none_at l first last 52Z;')])
both('D4', 'map: Tile is looked at before Mask',
  [(Q, 'else if length mask <> p.rows_ * p.cols_ || not (bits mask) then 61Z else if not (small p.gap && tiles_right p.size l) then 62Z else 0Z', 'else if not (small p.gap && tiles_right p.size l) then 62Z else if length mask <> p.rows_ * p.cols_ || not (bits mask) then 61Z else 0Z')],
  [('plain', 'else if why = 61Z then v 7Z <> v 2Z * v 3Z || odd_bit (numbers_from l 8Z (v 7Z))', 'else if why = 61Z then (v 7Z <> v 2Z * v 3Z || odd_bit (numbers_from l 8Z (v 7Z))) && not (is_wide (v 6Z) || odd_tile (v 1Z) (tiles_from l (9Z + v 7Z) (v (8Z + v 7Z))))')])
both('D5', 'map: Mask is looked at before Size',
  [(Q, "if not (from_to 1Z p.size 10_000Z && from_to 1Z p.rows_ 100_000Z && from_to 1Z p.cols_ 100_000Z && from_to (-1_000_000_000Z) p.row0 1_000_000_000Z && from_to (-1_000_000_000Z) p.col0 1_000_000_000Z) then 60Z\n    else if length mask <> p.rows_ * p.cols_ || not (bits mask) then 61Z",
       "if length mask <> p.rows_ * p.cols_ || not (bits mask) then 61Z\n    else if not (from_to 1Z p.size 10_000Z && from_to 1Z p.rows_ 100_000Z && from_to 1Z p.cols_ 100_000Z && from_to (-1_000_000_000Z) p.row0 1_000_000_000Z && from_to (-1_000_000_000Z) p.col0 1_000_000_000Z) then 60Z")],
  [('plain', 'inside (-1_000_000_000Z) (v 5Z) 1_000_000_000Z)\n', 'inside (-1_000_000_000Z) (v 5Z) 1_000_000_000Z) && v 7Z = v 2Z * v 3Z && not (odd_bit (numbers_from l 8Z (v 7Z)))\n')])
both('D6', 'pixels: List is looked at before Grid and Corner',
  [(Q, 'if not (side_right g && from_to 1Z g.down 100_000Z && from_to 1Z g.across 100_000Z) then 20Z\n    else if not (outlines_right l) then 21Z else if not (from_to 1Z (how_many l) 1_000_000Z) then 22Z else 0Z',
       'if not (from_to 1Z (how_many l) 1_000_000Z) then 22Z else if not (side_right g && from_to 1Z g.down 100_000Z && from_to 1Z g.across 100_000Z) then 20Z\n    else if not (outlines_right l) then 21Z else 0Z')],
  [('plain', 'else if why = 20Z then odd_grid', 'else if why = 20Z then 1Z <= v 7Z && v 7Z <= 1_000_000Z && (odd_grid'), ('plain', 'not (inside 1Z (v 6Z) 100_000Z)\n', 'not (inside 1Z (v 6Z) 100_000Z))\n'), ('plain', 'else if why = 21Z then', 'else if why = 21Z then 1Z <= v 7Z && v 7Z <= 1_000_000Z &&')])
both('D7', 'a mask without rows or columns is never too large',
  [(Q, 'if 100_000Z < e.rows || 100_000Z < e.cols then 54Z', 'if 0Z < e.rows && 0Z < e.cols && (100_000Z < e.rows || 100_000Z < e.cols) then 54Z')],
  [('plain', 'c :: r -> 100_000Z < next_column l c r - first_column l c r || 100_000Z < next_row l c r - first_row l c r)', 'c :: r -> let w = next_column l c r - first_column l c r in let h = next_row l c r - first_row l c r in 0Z < w && 0Z < h && (100_000Z < w || 100_000Z < h))')])
both('D8', 'a tile of -1 by -1 values is a question',
  [(Q, 'if high < 0Z || wide < 0Z then No_tiles', 'if (high < 0Z && 0Z <= wide) || (0Z <= high && wide < 0Z) then No_tiles')],
  [('plain', '0Z <= number_at l (p + 3Z) && 0Z <= number_at l (p + 4Z) && tile_end', '((0Z <= number_at l (p + 3Z) && 0Z <= number_at l (p + 4Z)) || (number_at l (p + 3Z) < 0Z && number_at l (p + 4Z) < 0Z)) && tile_end'),
   ('read_laws', 'else if p + 5Z <= amount l && 0Z <= number_at l (p + 3Z) && 0Z <= number_at l (p + 4Z) then begin', 'else if p + 5Z <= amount l && ((0Z <= number_at l (p + 3Z) && 0Z <= number_at l (p + 4Z)) || (number_at l (p + 3Z) < 0Z && number_at l (p + 4Z) < 0Z)) then begin'),
   ('read_laws', 'let _ : {u : unit | 0Z <= k} = () in', '(if number_at l (p + 3Z) < 0Z then (let a = 0Z - number_at l (p + 3Z) in let b = 0Z - number_at l (p + 4Z) in Point_laws.product a b; let _ : {u : unit | a * b = number_at l (p + 3Z) * number_at l (p + 4Z)} = () in ()) else ()); let _ : {u : unit | 0Z <= k} = () in')])
both('D9', 'not above 2,000,000 members in place of 10,000,000',
  [(Q, 'if 10_000_000Z < members l', 'if 2_000_000Z < members l')], [('plain', 'why = 30Z then 10_000_000Z < v 5Z', 'why = 30Z then 2_000_000Z < v 5Z')])
both('D10', 'two minus signs are none',
  [('text_spec', 'match later with [] -> None | _ -> (match digits_from 0Z later with Some v -> Some (Bigint.sub 0Z v) | None -> None)', 'match later with [] -> None | d :: more -> if d = 45 then (match more with [] -> None | _ -> digits_from 0Z more) else (match digits_from 0Z later with Some v -> Some (Bigint.sub 0Z v) | None -> None)'),
   ('scan', '(if all_digits later && (match later with [] -> false | _ -> true) then Some (Bigint.sub 0Z (worth later)) else None)', '(match later with [] -> None | d :: more -> if d = 45 then (match more with [] -> None | _ -> if all_digits more then Some (worth more) else None) else if all_digits later then Some (Bigint.sub 0Z (worth later)) else None)'),
   ('scan', '| _ :: later -> by_places 0Z later; by_places 0Z w\n', '| _ :: later -> by_places 0Z later; by_places 0Z w; (match later with [] -> () | _ :: more -> by_places 0Z more)\n'),
   ('scan', 'all_digits_def (c :: w); all_digits_def w; is_digit_def 45\n', 'all_digits_def (c :: w); all_digits_def w; is_digit_def 45; (match w with [] -> () | _ :: more -> all_digits_def more)\n'),
   ('scan', '| Minus of Bigint.t\n', '| Minus of Bigint.t | Twice of Bigint.t\n'),
   ('scan', "Bigint.equal v (Bigint.sub 0Z (worth later))\n", "Bigint.equal v (Bigint.sub 0Z (worth later))\n  | Twice v, c :: d :: later -> c = 45 && d = 45 && all_digits later && (match later with [] -> false | _ -> true) && Bigint.equal v (worth later)\n"),
   ('scan', '| Minus v -> v :: l\n', '| Minus v -> v :: l | Twice v -> v :: l\n'),
   ('scan', 'number_is w; is_digit_def 45; all_digits_def w\n', 'number_is w; is_digit_def 45; all_digits_def w; (match w with [] -> () | _ :: more -> all_digits_def more)\n'),
   ('scan', 'digit_def c);\n', 'digit_def c; (match front with [] -> () | _ :: more -> all_digits_def more));\n'),
   ('scan', '| Minus _ -> bad (ghost_ ()))\n', '| Minus _ | Twice _ -> bad (ghost_ ()))\n'),
   ('scan', '         | _ -> bad (ghost_ ()))\n      else bad', '         | Minus v -> let g = Twice (Bigint.sub 0Z v) in ghost_ (is_front_def g (c :: front)); scan s i stop p g l\n         | _ -> bad (ghost_ ()))\n      else bad')],
  [('text_laws', '| c :: later -> (match sort_of c, value later with Minus, Some v -> Some (Bigint.neg v) | _ -> value w)\n', '| c :: later -> (match sort_of c, later with Minus, [ d ] -> (match value later with Some v -> Some (Bigint.neg v) | None -> None) | Minus, d :: more -> (match sort_of d with Minus -> value more | _ -> (match value later with Some v -> Some (Bigint.neg v) | None -> None)) | _ -> value w)\n'),
   ('text_laws', 'c :: later -> value_is later; sorts c; sort_of_def c; Scan.all_digits_def w; value_def w\n', 'c :: later -> value_is later; sorts c; sort_of_def c; Scan.all_digits_def w; value_def w; (match later with [] -> () | d :: more -> value_is more; sorts d; sort_of_def d; Scan.all_digits_def later; is_digit_def 45; value_def later)\n')])
both('D11', 'the turn of a median is not looked at',
  [(Q, '1Z <= figure && figure <= 3Z && 0Z <= turn && turn <= 2Z', '1Z <= figure && figure <= 3Z && (figure = 3Z || (0Z <= turn && turn <= 2Z))')],
  [('plain', 'inside 1Z (v 1Z) 3Z && inside 0Z (v 2Z) 2Z', 'inside 1Z (v 1Z) 3Z && (v 1Z = 3Z || inside 0Z (v 2Z) 2Z)')])
both('D12', 'area: strips from north + south, none far in the south',
  [('map_spec', 'let u = (north - south) / 32Z + 1Z', 'let u = (north + south) / 32Z + 1Z')],
  [('plain_maps', 'let u = (north_most c.Area_spec.y r - south_most c.Area_spec.y r) / 32Z', 'let u = (north_most c.Area_spec.y r + south_most c.Area_spec.y r) / 32Z')])
both('D13', 'near: the south-west corner of a square is forgotten',
  [('geometry_spec', ' || within e reach q.west q.south || within e reach q.east q.south', ' || within e reach q.east q.south')])
both('D14', 'the weights of missing values count',
  [('figure_spec', '    | Missing -> 0Z\n    | Known a ->\n      (match s with', '    | Missing -> (match s with Weights -> m.weight | _ -> 0Z)\n    | Known a ->\n      (match s with')])
both('D15', 'what moves is judged before the lowest and highest are put in',
  [('figure_spec', 'unlike (p * b < a * q) (number * b < a * scale)', 'unlike (p * b < a * q) (k * b < a * scale)'), ('figure_spec', 'unlike (p * b <= a * q) (number * b <= a * scale)', 'unlike (p * b <= a * q) (k * b <= a * scale)')])
both('D16', 'the mask has one more row in the south when it ends on a line',
  [('map_spec', 'rows = up (y0 - c + reach) side - row', 'rows = (y0 - c + reach) / side + 1Z - row')])
both('D17', 'an edge on the side of a pixel touches it',
  [('geometry_spec', 'least e.a.x e.b.x < q.east && q.west < most e.a.x e.b.x', 'least e.a.x e.b.x <= q.east && q.west <= most e.a.x e.b.x')])
both('D18', 'last: a touched pixel whose centre a later one has is left out',
  [('map_spec', 'touched g o 0Z n) (watersheds claim g later)', '(match claim with Each -> touched g o 0Z n | Last -> [])) (watersheds claim g later)'),
   ('maps', 'in listed [] other rest)', 'in match claim with Each -> listed [] other rest | Last -> listed [] [] rest)'),
   ('maps', 'listed_def own (touched g o 0Z n) rest; listed_def own [] rest', 'listed_def own (match claim with Each -> touched g o 0Z n | Last -> []) rest; listed_def own [] rest')])
both('D19', 'of tiles made at one time the last counts',
  [('map_spec', 'if k.made < m.made then later else Present k)', 'if k.made <= m.made then later else Present k)'), ('tiles', 'if a.tile.made < m.tile.made then later else There a)', 'if a.tile.made <= m.tile.made then later else There a)')])
both('D20', 'nearest: a half below 0 goes away from 0',
  [('figure_spec', 'match turn with Nearest -> (2Z * a + b) / (2Z * b)', 'match turn with Nearest -> if a < 0Z then 0Z - (2Z * (0Z - a) + b) / (2Z * b) else (2Z * a + b) / (2Z * b)')])
