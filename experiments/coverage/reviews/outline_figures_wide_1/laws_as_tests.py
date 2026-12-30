"""laws_as_tests.py BUILD_SH: writes to standard output an OCaml program that works out each statement of section 4 in readers.ml on given questions.
Usage of that program: laws FILE, lines of the format of the README. It prints the name of a law and the number of the question for each statement that is false there."""
import re, sys
text = open(sys.argv[1]).read().split("cat > $out/readers.ml <<'END'\n")[1].split('\nEND\n')[0]; text = text[text.index('(* {1 Section 4}'):]
def close(s, i):
    """The place behind the bracket that closes the one at i, comments and strings aside."""
    pairs = {'(': ')', '{': '}', '[': ']'}; row = []
    while True:
        if s[i] in pairs: row.append(pairs[s[i]])
        elif row and s[i] == row[-1]:
            row.pop()
            if not row: return i + 1
        i += 1
laws = {}
for m in re.finditer(r'^let \((\w+) @ total\) ', text, re.M):
    i = m.end(); args = []; guards = []
    while True:
        while text[i] in ' \n': i += 1
        if text[i] == ':': break
        assert text[i] == '(', text[i:i + 50]
        j = close(text, i); body = text[i + 1:j - 1]; name, type_ = (x.strip() for x in body.split(':', 1)); i = j
        if type_.startswith('{'):
            inner = type_[1:close(type_, 0) - 1]; assert close(type_, 0) == len(type_)
            depth = 0
            for k, c in enumerate(inner):
                depth += c in '({['; depth -= c in ')}]'
                if c == '|' and depth == 0: break
            type_, guard = inner[:k].split(':', 1)[1].strip(), inner[k + 1:].strip(); guards.append(guard)
        args.append((name, type_))
    i = text.index('{u : unit |', i); j = close(text, i); laws[m[1]] = args, guards, text[i + len('{u : unit |'):j - 1].strip()
print('''open Bigint
let ( =.= ) a b = Stdlib.( = ) (Stdlib.compare a b) 0
let ( - ) = Bigint.( - )
let zero = 0Z
''')
plain = lambda s: s.replace('===', '=.=')
print('let beyond (c : Area_spec.corner) : bool = c.Area_spec.x < -180_000_000_000_000_000Z || 180_000_000_000_000_000Z < c.Area_spec.x || c.Area_spec.y < -60_000_000_000_000_000Z || 60_000_000_000_000_000Z < c.Area_spec.y')
for name, (args, guards, pred) in laws.items():
    head = ' '.join(f'({a} : {t})' for a, t in args); say = ' || '.join([f'not ({g})' for g in guards] + [f'({pred})'])
    print(plain(f'let {name} {head} : bool = {say}\n'))
have = lambda n: n in laws
def call(n, *a): return f'say "{n}" (fun () -> {n} {" ".join(a)});' if have(n) else ''
print('''let big w = let v = String.fold_left (fun n c -> if Char.equal c '-' then n else n * 10Z + Bigint.of_int (Stdlib.( - ) (Char.code c) 48)) 0Z w in if Char.equal (String.get w 0) '-' then 0Z - v else v
let words s = List.filter_map (fun w -> if String.equal w "" then None else Some (if String.equal w "M" then Word_spec.Word None else Word_spec.Word (Some (big w)))) (String.split_on_char ' ' s)
let rec range (a : t) (b : t) = if a <= b then a :: range (a + 1Z) b else []
let rec tails l = match l with [] -> [] | _ :: r -> l :: tails r
let () =
  let ch = open_in Sys.argv.(1) in let number = ref 0 in let last = ref None in
  (try while true do
    let line = input_line ch in Stdlib.incr number;
    match Reading.question_in (words line) with
    | Asked_form.Question (Asked_form.Named q) ->
      let say name f = let t0 = Sys.time () in if not (f ()) then Printf.printf "%s %d\\n" name !number; let t1 = Sys.time () in if Stdlib.( > ) (Float.sub t1 t0) 1.0 then Printf.eprintf "slow %s %d %.1f\\n%!" name !number (Float.sub t1 t0) in
      let polygons = q.Named_spec.polygons in let small = Stdlib.( < ) (List.length polygons) 50 in let n = if small then Bigint.of_int (Stdlib.( + ) (List.length polygons) 1) else 3Z in''')
print(call('which_refusal', 'q'), call('features_are_given_when', 'q'), call('nothing_behind', 'q'), call('the_numbers_in_front', 'q'))
print('''      let fine = Plain.out (Question_spec.reply (Asked_form.asked (Asked_form.Named q))) 0Z =.= Some 0Z in
      if Stdlib.( < ) (List.length q.Named_spec.places) 1000 && Stdlib.( < ) (List.length q.Named_spec.ridges) 1000 && fine then begin
      List.iter (fun i ->''')
print(call('each_named_one', 'q', 'i'))
print('''        (match Named_plain.polygon_at i polygons with None -> () | Some o ->''', call('area_of_each_polygon', 'q', 'i', 'o'), call('area_in_the_wide_outline', 'q', 'i', 'o'), call('none_is_skipped', 'q', 'i', 'o'), call('ground_in_full', 'q', 'o'),
  '''if small then List.iter (fun p -> let f = (match Named_plain.polygon_at p polygons with Some x -> Named_plain.ground_in q x | None -> Named_plain.ground_in q o) in''', *(f'say "{n}" (fun () -> {n} q f p i o [] && {n} q f i p o []);' for n in ('those_in_front', 'equal_ones_behind') if have(n)), '''()) (range 1Z n);
          (match !last with None -> () | Some r0 -> let r = { r0 with Named_spec.margin = q.Named_spec.margin; round = q.Named_spec.round; region = q.Named_spec.region; polygons = r0.Named_spec.polygons @ [ o ] } in let j = Bigint.of_int (List.length r.Named_spec.polygons) in if small then begin''', call('each_polygon_alone', 'q', 'r', 'i', 'j', 'o'), '''() end);
          ())) (if small then range 1Z n else [ 1Z; 7Z; 8Z; 1001Z; 1002Z; 1499Z; 1500Z ]);
      if small then List.iter (fun i -> List.iter (fun j -> List.iter (fun o ->''', call('a_polygon_more', 'q', 'i', 'o', 'polygons', 'j'), '''()) [ q.Named_spec.region ]) [ 1Z; 2Z ]) [ 1Z; n ];
      List.iter (fun l -> match l with [] -> () | o :: r ->''', call('large_ones_counted', 'q', 'o', 'r'), '''()) (if small then tails polygons else [ polygons ]);
      List.iteri (fun i w -> let i = Bigint.of_int (Stdlib.( + ) i 1) in''', call('each_ridge', 'q', 'i', 'w'), '''()) q.Named_spec.ridges;
      List.iteri (fun i p -> let i = Bigint.of_int (Stdlib.( + ) i 1) in''', call('each_place', 'q', 'i', 'p'), '''()) q.Named_spec.places;
      List.iter (fun k ->''', call('round_without_a_margin', 'q', 'k'), '''()) [ 1Z; 2Z; 64Z ];
      last := (if Stdlib.( < ) (List.length polygons) 10 && Stdlib.( < ) (List.length q.Named_spec.ridges) 50 && Stdlib.( < ) (List.length q.Named_spec.places) 50 then Some q else None) end;
      if small && Stdlib.( < ) (List.length q.Named_spec.ridges) 50 then begin
      List.iter (fun l -> match l with [] -> () | w :: r ->''', call('ridges_counted', 'w', 'r'), '''List.iter (fun part -> match part with [] -> () | ring :: later -> List.iter (fun t -> match t with [] -> () | c :: s ->''', call('ridge_is_far_when', 'c', 's', 'later', 'r'), '''()) (tails ring)) (tails w)) (tails q.Named_spec.ridges);
      List.iter (fun o -> List.iter (fun t -> match t with [] -> () | p :: o -> List.iter (fun u -> match u with [] -> () | r :: s ->''', call('things_of_a_part', 'r', 's', 'o'), '''List.iter (fun x -> match x with [] -> () | c :: r ->''', call('outline_near_the_border', 'q.Named_spec.margin', 'c', 'r', 's', 'o'), '''()) (tails r)) (tails p)) (tails o)) (q.Named_spec.region :: polygons);
      List.iter (fun i -> match polygons, q.Named_spec.ridges, q.Named_spec.places with o :: l, w :: m, p :: r ->''', call('found_by_number', 'i', 'o', 'l', 'w', 'm', 'p', 'r'), '''() | _ -> ()) (range 1Z 5Z);
      let a = Question_spec.reply (Asked_form.asked (Asked_form.Named q)) in List.iter (fun i ->''', call('value_by_number', 'i', '(Some 5Z)', 'a'), '''()) (range 0Z 9Z)
      end
    | _ -> ()
  done with End_of_file -> ())''')
sys.stderr.write(f'{len(laws)} laws: {" ".join(laws)}\n')
