let (text_as_defined @ total) (s : string) : {u : unit | match Program.plan s with
    | Program.Text o -> o === (if Number_spec.number (Vox_string_view.contents s) 0 = 7 then Answer_spec.lines [ Pixel_spec.Number (Bigint.of_int (Aspect_spec.refusal (Vox_string_view.contents s))) ] else Answer_spec.lines (Answer_spec.fields (Vox_string_view.contents s)))
    | Program.Map j -> Number_spec.number (Vox_string_view.contents s) 0 = 7 && Aspect_spec.refusal (Vox_string_view.contents s) = 0 && Aspect_code.is_job (Vox_string_view.contents s) j} =
  ghost_ (let b = Vox_string_view.contents s in match Program.plan s with Program.Text o -> Program.text_right_def b o | Program.Map j -> Aspect_code.is_job_def b j)
let rec (map_as_defined @ total) (s : string) (j : {j : Aspect_code.job | Aspect_code.is_job (Vox_string_view.contents s) j}) (t : {t : Quarter_code.tables | Quarter_code.tables_right t})
    (q : {q : Aspect_code.place | Aspect_code.is_place j q}) (r : {r : int | q.Aspect_code.r <= r && r < Aspect_spec.rows (Vox_string_view.contents s)})
    (c : {c : int | 0 <= c && c < Aspect_spec.cols (Vox_string_view.contents s) && (q.Aspect_code.r < r || q.Aspect_code.c <= c)}) : {f : Aspect_spec.facing | Aspect_spec.faces_so (Vox_string_view.contents s) r c f} =
  ghost_ (let b = Vox_string_view.contents s in Aspect_code.is_job_def b j; Aspect_code.is_place_def j q; Aspect_code.on_map_def j q.Aspect_code.r q.Aspect_code.c q.Aspect_code.p; Aspect_code.after_def j q; Aspect_code.accepted b; if q.Aspect_code.r < j.Aspect_code.h then Aspect_code.spot_before j.Aspect_code.w q.Aspect_code.r q.Aspect_code.c j.Aspect_code.h else ());
  match Aspect_code.next s j t q with
  | Aspect_code.Done -> Aspect_spec.Unknown
  | Aspect_code.Bytes (f, later) -> if q.Aspect_code.r = r && q.Aspect_code.c = c then f else begin ghost_ (Aspect_code.is_place_def j later; Aspect_code.on_map_def j later.Aspect_code.r later.Aspect_code.c later.Aspect_code.p); map_as_defined s j t later r c end
[@@decreases let p : int = q.Aspect_code.p in let n : int = j.Aspect_code.n in if 0 <= p && p < n then n - p else 0]
let rec (asked @ total) (s : string) (j : {j : Aspect_code.job | Aspect_code.is_job (Vox_string_view.contents s) j}) (t : {t : Quarter_code.tables | Quarter_code.tables_right t})
    (q : {q : Aspect_code.place | Aspect_code.is_place j q}) : {o : int list | Aspect_plain.rows_say (Vox_string_view.contents s) q.Aspect_code.r q.Aspect_code.c o} =
  ghost_ (let b = Vox_string_view.contents s in Aspect_code.is_job_def b j; Aspect_code.accepted b; Aspect_laws.sides_told b; Aspect_code.is_place_def j q; Aspect_plain.rows_say_def b q.Aspect_code.r q.Aspect_code.c []);
  match Aspect_code.next s j t q with
  | Aspect_code.Done -> []
  | Aspect_code.Bytes (f, later) ->
    ghost_ (Aspect_code.on_map_def j q.Aspect_code.r q.Aspect_code.c q.Aspect_code.p; Aspect_code.spot_before j.Aspect_code.w q.Aspect_code.r q.Aspect_code.c j.Aspect_code.h; Aspect_code.after_told (Vox_string_view.contents s) j q; Aspect_code.after_def j q; Aspect_code.is_place_def j later);
    let more = asked s j t later in let o = Answer_spec.append (Program.bytes_of f) more in
    ghost_ (let b = Vox_string_view.contents s in let r = q.Aspect_code.r in let c = q.Aspect_code.c in Aspect_laws.six_before f more; Aspect_laws.on_it_def b r c; Aspect_laws.pixel_told b r c f more; Aspect_laws.six_say_def b r c o more; Aspect_plain.rows_say_def b r c o); o
[@@decreases let p : int = q.Aspect_code.p in let n : int = j.Aspect_code.n in if 0 <= p && p < n then n - p else 0]
let[@def] right (b : char iarray) (a : Pixel_spec.field list) (o : int list) : bool =
  if Plain.asks b 7Z then Aspect_plain.aspect_says b o
  else Text_plain.shows a o && (if Plain.asks b 6Z then Codes_plain.codes_say b a else Plain.pixels_say b a)
let (same_right @ total) (b : char iarray) (a : Pixel_spec.field list) (o : int list) : {u : unit | Whole_laws.right b a o = right b a o} = Whole_laws.right_def b a o; right_def b a o
let (everything @ total) (s : string) (one : {a : int iarray | Iarray.length a = 45_002}) (two : {a : int iarray | Iarray.length a = 65_538}) :
    {o : int list | right (Vox_string_view.contents s) (Answer_spec.fields (Vox_string_view.contents s)) o} =
  ghost_ (Whole_laws.fields_for_def (Vox_string_view.contents s));
  match Program.plan s with
  | Program.Text o -> ghost_ (Whole_laws.text_told (Vox_string_view.contents s) o; same_right (Vox_string_view.contents s) (Answer_spec.fields (Vox_string_view.contents s)) o); o
  | Program.Map j -> let rest = asked s j (Aspect_code.tables_for j one two) (Aspect_code.first s j) in let o = Answer_spec.append (Program.front ()) rest in ghost_ (Whole_laws.map_told (Vox_string_view.contents s) j rest o; same_right (Vox_string_view.contents s) (Answer_spec.fields (Vox_string_view.contents s)) o); o
let (no_other @ total) (aspect_one : ((x : Bigint.t) -> (y : Bigint.t) -> (a : {a : Bigint.t | Bounds_spec.aspect_is a x y}) -> (c : {c : Bigint.t | Bounds_spec.aspect_is c x y}) -> {u : unit | a = c}) @ total)
    (b : char iarray) (a : Pixel_spec.field list) (o : {o : int list | right b a o}) (c : Pixel_spec.field list) (z : {z : int list | right b c z}) : {u : unit | o === z} = same_right b a o; same_right b c z; Whole_laws.only_one aspect_one b a o c z
