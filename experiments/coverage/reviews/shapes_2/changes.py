"""The 60 changes. plant(n, dir) puts change n into the copy of native/shapes in dir. Written before build.sh, breaks.py, words.ml and the tests were opened."""
import pathlib, sys
S, C, M, Q, T, N = 'shape_spec.ml', 'cell_spec.ml', 'map_spec.ml', 'meet_spec.ml', 'text_order.ml', 'census_spec.ml'
U, A, P, PM, PL = 'question_spec.ml', 'asked_spec.ml', 'plain.ml', 'plain_maps.ml', 'plain_lists.ml'
R = 'run.ml'
E = {}
def add(n, what, *edits): E[n] = (what, edits)
# ---- a: one statement, with the code (which follows the definition) and laws
add('a01', 'definition: a point in two parts is out', (S, "in_part p x y || in_outline rest x y", "differ (in_part p x y) (in_outline rest x y)"))
add('a02', 'definition: the north end of an edge counts, not the south one', (S, "if y < e.a.y then (if y < e.b.y then false else left e x y < 0Z) else if y < e.b.y then 0Z < left e x y else false", "if y <= e.a.y then (if y <= e.b.y then false else left e x y < 0Z) else if y <= e.b.y then 0Z < left e x y else false"))
add('a03', 'definition: a second outline inside the first does not touch it', (S, "edges_meet (all_edges o) (all_edges p) || corner_in (all_edges o) p || corner_in (all_edges p) o", "edges_meet (all_edges o) (all_edges p) || corner_in (all_edges o) p"))
add('a04', 'definition: the last of equal keys', (N, "if better q p then b else", "if not (better p q) then b else"))
add('a05', 'definition: a pond in three lines is not named', (Q, "if 1Z < lines_with l j then", "if lines_with l j = 2Z then"))
add('a06', 'definition: exactly the limit remains', (M, "a <= limit then 4Z", "a < limit then 4Z"))
add('a07', 'definition: the last single pond is left out', (Q, "let[@def] rec single_ponds (l : pair list) (j : t) (n : t) : line list = if n < j then []", "let[@def] rec single_ponds (l : pair list) (j : t) (n : t) : line list = if n < j || (j = n && 2Z < n) then []"))
add('a08', 'definition: points are always asked with odd', (M, "bit (is_filled fill o c.x c.y) :: points_in", "bit (is_filled Odd o c.x c.y) :: points_in"))
add('a09', 'definition: of columns with one name the last with a value', (N, "if same_text m n then v else value_of names_rest values_rest n", "if same_text m n && not (has_name names_rest n) then v else value_of names_rest values_rest n"))
add('a10', 'definition: Point before Corner in section 6', (U, "else if not (waters_right c.waters) then 63Z\n    else if not (positions_right c.points) then 64Z", "else if not (positions_right c.points) then 64Z\n    else if not (waters_right c.waters) then 63Z"))
add('a11', 'second: direction 1 when the sum is 0', (P, "0Z < around (last_of c rest) r", "0Z <= around (last_of c rest) r"))
add('a12', 'second: the greatest is above all others behind it (no change of the answer)', (PM, "if v < w then false else no_more_than v rest", "if v <= w then false else no_more_than v rest"))
add('a13', 'second: the eighth reason is not looked at', (P, "if 8Z < k then 0Z else if is_against", "if 7Z < k then 0Z else if is_against"))
add('a14', 'second: body 1 is not looked for among the lower ones', (PL, "if none_lower g 1Z i then", "if none_lower g 2Z i then"))
add('a15', 'second: an equal key comes before', (PL, "k.far < j.far) in" if False else "(k.rank = j.rank && k.far < j.far)\nlet[@def] rec none_before", "(k.rank = j.rank && k.far <= j.far)\nlet[@def] rec none_before"))
add('a16', 'second: no line between an empty text and the next', (PL, "n :: rest -> behind (text_or_empty n) (95Z :: with_lines rest more)", "n :: rest -> (match n with Some [] -> with_lines rest more | _ -> behind (text_or_empty n) (95Z :: with_lines rest more))"))
add('a17', 'second: the column uid of the census is added', (PL, "if is_uid n || named n own then later", "if named n own then later"))
add('a18', 'second: a margin of 0 counts', (PM, "if b.size < b.small && 0Z < b.grow then", "if b.size < b.small then"))
add('a19', 'second: a known pond comes twice only when it is in three lines', (PL, "if times_there l j < 2Z then later", "if times_there l j < 3Z then later"))
add('a20', 'second: a value that the point does not have is missing', (PL, "(match census_value c p n with Some v -> Some v | None -> value_under n c.columns w.own)", "(match census_value c p n with Some v -> Some v | None -> (match p with Some _ when named n c.census_columns && not (is_uid n) -> None | _ -> value_under n c.columns w.own))"))
# ---- b: alike in the definition, the second statement and what they share
add('b01', 'a hole in a hole is out (in the first ring and in none of the others)',
    (S, "let[@def] rec in_part (p : part) (x : t) (y : t) : bool = match p with [] -> false | r :: rest -> differ (odd_crossed (ring_edges r) x y) (in_part rest x y)",
        "let[@def] rec some_ring (p : part) (x : t) (y : t) : bool = match p with [] -> false | r :: rest -> odd_crossed (ring_edges r) x y || some_ring rest x y\nlet[@def] in_part (p : part) (x : t) (y : t) : bool = match p with [] -> false | r :: rest -> differ (odd_crossed (ring_edges r) x y) (some_ring rest x y)"),
    (P, "if rings_with p x y mod 2Z = 1Z then true else by_odd", "if (match p with [] -> false | r :: rest -> (if rings_with [ r ] x y = 1Z then rings_with rest x y = 0Z else 0Z < rings_with rest x y)) then true else by_odd"))
add('b02', 'only the first corner of an outline is asked, not one of each part',
    (S, "e :: rest -> belongs o e.a.x e.a.y || corner_in rest o", "e :: _ -> belongs o e.a.x e.a.y"),
    (PL, "e :: rest -> if is_of o e.a.x e.a.y then true else some_corner_of rest o", "e :: _ -> is_of o e.a.x e.a.y"))
add('b03', 'an edge from a corner to itself never enters a pixel', (S, "((e.a.x = e.b.x && e.a.y = e.b.y) || ((nw", "(((nw"))
add('b04', 'a pond in three lines is not named', (Q, "if 1Z < lines_with l j then", "if lines_with l j = 2Z then"), (PL, "if times_there l j < 2Z then later", "if times_there l j <> 2Z then later"))
add('b05', 'a group is found in four rounds at most',
    (Q, "if s.moved then tied s.group s.left_ else s.group", "if s.moved then (let a = swept_once s.group s.left_ in let b = swept_once a.group a.left_ in let c = swept_once b.group b.left_ in c.group) else s.group"))
add('b06', 'with first and only, a point without a size comes last', (N, "| First -> { rank = 0Z; far = 0Z }", "| First -> { rank = (match p.psize, c.noarea with None, Only -> 1Z | _ -> 0Z); far = 0Z }"),
    (PL, "match c.keep with First -> { rank = 0Z; far = 0Z }", "match c.keep with First -> { rank = (match p.psize, c.noarea with None, Only -> 1Z | _ -> 0Z); far = 0Z }"))
add('b07', 'a column uid of the bodies takes the value of the census', (N, "if same_text n (uid ()) then own else (match", "(match"), (PL, "if is_uid n then None else (match p", "(match p"))
add('b08', 'an empty text of the census is not known', (N, "with None -> own | Some v -> Some v)", "with None -> own | Some [] -> own | Some v -> Some v)"),
    (PL, "(match census_value c p n with Some v -> Some v | None ->", "(match census_value c p n with Some (a :: b) -> Some (a :: b) | _ ->"))
add('b09', 'an empty name is not in the names', (T, "None :: rest -> in_order rest | Some n", "None :: rest -> in_order rest | Some [] :: rest -> in_order rest | Some n"))
add('b10', 'character 127 is written with \\u', (T, "else if c < 32Z then", "else if c < 32Z || c = 127Z then"), (PL, "if 32Z <= c then [ c ]", "if 32Z <= c && c <> 127Z then [ c ]"))
add('b11', 'a watershed with an empty text is passed over in the identifier',
    (Q, "  | n :: rest -> join (match n with None", "  | Some [] :: rest -> identifier rest i\n  | n :: rest -> join (match n with None"),
    (PL, "n :: rest -> behind (text_or_empty n) (95Z :: with_lines rest more)", "n :: rest -> (match n with Some [] -> with_lines rest more | _ -> behind (text_or_empty n) (95Z :: with_lines rest more))"))
add('b12', 'the number 10 is written as one character', (T, "if v < 10Z then (48Z + v) :: rest", "if v <= 10Z then (48Z + v) :: rest"))
add('b13', 'a row without a pixel is no fault beside longer ones', (U, "cols_count r = n && rows_of_length n rest", "(cols_count r = n || cols_count r = 0Z) && rows_of_length n rest"),
    (P, "if amount r = amount s then", "if amount r = amount s || amount s = 0Z then"))
add('b14', 'two columns uid of the census are no fault', (U, "not (has_name rest n) && all_different rest", "(same_text n (uid ()) || not (has_name rest n)) && all_different rest"),
    (P, "if named n rest then true else twice rest", "if named n rest && not (equal_texts n [ 117Z; 105Z; 100Z ]) then true else twice rest"))
add('b15', 'a shape with area 0 shows that there is a column', (M, "Some v, Some _ -> v <> 0Z || some_stored rest", "Some _, Some _ -> true"),
    (PM, "if is_measured s && (match s.stored", "if (match s.drawn with None -> false | Some _ -> true) && (match s.stored"))
add('b16', 'a value below 0 is counted but is never the largest', (M, "best = largest_of v f.best;", "best = largest_of (match v with Some a when a < 0Z -> None | _ -> v) f.best;"),
    (PM, "if no_more_than v rest then Some v else", "if no_more_than v rest && 0Z <= v then Some v else"))
add('b17', 'a point in a body, but far from its edges, is not near', (N, "belongs o p.px p.py || one_near", "one_near"), (PL, "is_of o p.px p.py || one_close", "one_close"))
add('b18', 'a hole whose sum is 0 has the direction 1', (S, "r :: rest -> direction r * turns (ring_edges r) x y + holes_sum", "r :: rest -> (if circling (ring_edges r) = 0Z then 1Z else direction r) * turns (ring_edges r) x y + holes_sum"),
    (C, "else 0Z - direction g)", "else if circling (ring_edges g) = 0Z then -1Z else 0Z - direction g)"),
    (P, "sign * (if is_plain_way r then", "sign * (if is_plain_way r || (sign < 0Z && (match r with [] -> false | c :: rest -> around (last_of c rest) r = 0Z)) then"))
add('b19', 'Long of section 7 counts the bodies alone', (U, "100_000_000Z < all_things l + all_things k then 70Z", "100_000_000Z < all_things l then 70Z"), (P, "100_000_000Z < things_in_all l + things_in_all p else", "100_000_000Z < things_in_all l else"))
add('b20', 'the number 57,343 is a character', (A, "c <= 57_343Z", "c < 57_343Z"))
# ---- c: the code alone, r: run.ml
add('c01', 'the upper sum is rounded down', ('quick_area.ml', "else { low_ = q; high_ = q + 1Z }", "else { low_ = q; high_ = q }"))
add('c02', 'the lower sum is taken always', ('quick_area.ml', "if low = high then", "if low <= high then"))
add('c03', 'a frame with a common side is not close', ('quick_meet.ml', "least e.a.x e.b.x <= f.east && f.west", "least e.a.x e.b.x < f.east && f.west"))
add('c04', 'no margin above the row of a pixel', ('quick_pixels.ml', "2Z * ky * most e.a.y e.b.y + r", "2Z * ky * most e.a.y e.b.y"))
add('c05', 'the last corner of the frame is passed over: point beside a side in section 6', ('quick_near.ml', "kx * x <= n * kx * f.east + r", "kx * x < n * kx * f.east + r"))
add('c06', 'a body in a known group is given out again', ('quick_groups.ml', "    if in_known found i then begin", "    if in_known found i && i < nb then begin"))
add('c07', 'a return is no blank', ('scan.ml', "if c = 32 || c = 9 || c = 13 then", "if c = 32 || c = 9 then"))
add('c08', 'after a last line feed there is an empty line', ('program.ml', "let from = if e < View.length s then e + 1 else e in", "let from = if e + 1 < View.length s then e + 1 else e in"))
add('c09', 'bodies are numbered from 1 in identifiers', ('quick.ml', "records_written (quick_records how kw w kv v l 0Z)", "records_written (quick_records how kw w kv v l 1Z)"))
add('c10', 'a maybe with any number but 1 is missing', ('reading.ml', "if n = 0Z then begin ghost_ (maybe_written_def None later)", "if n <> 1Z then begin ghost_ (maybe_written_def None later)"))
add('r01', 'OUT is opened before the pieces are made', (R, "      let b = pieces s in\n      let ch = open_out_bin out in", "      let ch = open_out_bin out in\n      let b = pieces s in"))
add('r02', 'a fault in closing OUT is passed over', (R, "Buffer.output_buffer ch b; close_out ch;", "Buffer.output_buffer ch b; close_out_noerr ch;"))
add('r03', 'OUT is not emptied before', (R, "open_out_bin out", "open_out_gen [ Open_wronly; Open_creat; Open_binary ] 0o666 out"))
add('r04', 'a third word is passed over', (R, "| [| _; file; out |] ->", "| [| _; file; out |] | [| _; file; out; _ |] ->"))
add('r05', 'the signal of a pipe stays', (R, "Sys.Safe.set_signal Sys.sigpipe Sys.Signal_ignore; ", ""))
add('r06', 'the length of IN is asked for', (R, "In_channel.input_all in", "(fun c -> really_input_string c (in_channel_length c)) in"))
add('r07', 'a byte order mark is taken off', (R, "      let b = pieces s in\n", "      let s = if String.starts_with ~prefix:\"\\xef\\xbb\\xbf\" s then String.sub s 3 (String.length s - 3) else s in\n      let b = pieces s in\n"))
add('r08', 'OUT can only be written by its owner and read by nobody else, and an old one is removed', (R, "let ch = open_out_bin out in", "(try Sys.remove out with _ -> ()); let ch = open_out_gen [ Open_wronly; Open_creat; Open_trunc; Open_binary ] 0o600 out in"))
add('r09', 'a fault in giving out done is passed over', (R, "print_endline \"done\"; close_out stdout", "(try print_endline \"done\"; close_out stdout with _ -> close_out_noerr stdout)"))
add('r10', 'an empty answer leaves OUT as it was', (R, "      let ch = open_out_bin out in\n      Buffer.output_buffer ch b; close_out ch;", "      if Buffer.length b > 0 then begin let ch = open_out_bin out in\n      Buffer.output_buffer ch b; close_out ch end;"))
def plant(n, d):
    for f, old, new in E[n][1]:
        p = pathlib.Path(d) / f; t = p.read_text()
        assert t.count(old) == 1, (n, f, t.count(old), old)
        p.write_text(t.replace(old, new))
if __name__ == '__main__': plant(sys.argv[1], sys.argv[2])
