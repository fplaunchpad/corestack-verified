"""Writes the tested fixes into a copy of the folder zones. usage: fixes.py ZONES"""
import pathlib, sys
Z = pathlib.Path(sys.argv[1])
def change(f, old, new):
    p = Z/f; t = p.read_text(); assert t.count(old) == 1, (f, old[:50], t.count(old)); p.write_text(t.replace(old, new))
# 1. The translator and OCaml have to agree on where a comment ends.
change('lean/translate.py', "        if m[1]: out.append(m[1])\n", """        if m[1]: out.append(m[1])
        elif m[0].startswith('(*') and re.search(r'\\(\\*|"|\\{[a-z_]*\\|', m[0][2:]): sys.exit(f'a comment or a text within a comment: {m[0][:60]!r}')
""")
# 2. The zone is a circle.
(Z/'zone_laws.ml').open('a').write("""
(* Every point: the square of its distance to the east times that of the scale, and the same to the north, are together at most the square of the radius. *)
let (circle @ total) (s : scales) (x : t) (y : t) (r : {r : t | 0Z <= r}) (u : t) (px : t) (py : t) :
    {q : unit | let e = 1_000_000_000Z * px - x * u in let n = 1_000_000_000Z * py - y * u in let k = 1_000_000_000Z * u in
      Stdlib.( = ) (in_zone s x y r u px py) (e * s.east * (e * s.east) <= r * k * (r * k) - n * s.north * (n * s.north))} =
  ghost_ (in_zone_def s x y r u px py)
(* The figures of a zone all belong to the radius that is given out. *)
let (figures_of_radius @ total) (round : round) (a : t) (z : {z : zone | zone_right round a z}) :
    {u : unit | z.zone_area = Real_spec.zone_area z.radius && Stdlib.( = ) z.beyond (Real_spec.is_beyond z.radius a)
      && (match round with No_round -> z.radius = Real_spec.radius_none a | Second -> z.radius = Real_spec.radius_second a | Whole -> z.radius = Real_spec.radius_whole a)} =
  ghost_ (zone_right_def round a z; radius_def round a)
""")
# 3. The scales of an outline and of a circle are those of the latitude of the centre that is given out.
change('laws.ml', "    {q : unit | lean_holds s.centre.cy a} =", "    {q : unit | lean_holds s.centre.cy a && Zone_spec.scales_right s.centre.cy s.scales} =")
change('laws.ml', "    Outline_spec.area_in_def a; lean_holds_def s.centre.cy a)", "    Outline_spec.area_in_def a; Outline_spec.shape_right_def u l s; lean_holds_def s.centre.cy a)")
change('laws.ml', ": {q : unit | lean_holds c.cy c.area} =", """:
    {q : unit | lean_holds c.cy c.area && Zone_spec.scales_right c.cy s && Zone_spec.zone_right c.round_ c.area z} =""")
(Z/'laws.ml').open('a').write("""
(* The numbers of the pixels are given out for every accepted map, also when it has no body. *)
let (numbers_given @ total) (file : string) (inside : string) (codes : string list) (areas : int iarray) (b : Bodies_spec.bodies) (z : zoned list)
    (o : {o : Program.output | Program.is_output file inside codes areas o && o.answer === Maps (Bodies_spec.Found b, z)}) : {q : unit | o.numbers === Some b.numbers} =
  ghost_ (Program.is_output_def file inside codes areas o)
""")
# 4. Two years without dates stand for 1 July of the first to 30 June after the last.
(Z/'window_laws.ml').open('a').write("""
(* From the year [y] to the year [z], when no date is given: all of these years, for each of the three. *)
let (years_alone @ total) (y : {y : t | 1Z <= y}) (z : {z : t | y <= z && z <= 9998Z}) (partly : partly) :
    {u : unit | window { date = No_date; in_year = Year y } { date = No_date; in_year = Year z } partly === Years (y, z)} =
  ghost_ (let a = { date = No_date; in_year = Year y } in let b = { date = No_date; in_year = Year z } in
    window_def a b partly; first_day_def a; last_day_def b; let d = { year = y; month = 7Z; day = 1Z } in let e = { year = z + 1Z; month = 6Z; day = 30Z } in
    is_date_def d; is_date_def e; days_def y 7Z; days_def (z + 1Z) 6Z; earlier_def e d; years_def d e partly; year_of_def d; year_of_def e; begins_def d; ends_def e)
""")
# 5. Examples of what is held by examples only: whole lines, a point off the axes, no body, more decimals in dy than elsewhere.
change('edges.ml', '  (* refusals *)\n', """  expect "9, numbers" (numbers (bodies 1 4 [ 1_200_000 ] [ [ 1; 5; 6; 13 ] ])) [ "-1 -1 -1 -1" ];
  expect "whole line of a body" (show (bodies 1 1 [ 1_000_000 ] [ [ 2 ] ])) [ "accepted"; "body 0 1 1000000 78000050000 13499950000 108263497 110634813 1 26723 1 22 0 1" ];
  expect "more decimals in dy" (short (bodies ~dx:"0.001" ~dy:"0.0005" 1 1 [ 1 ] [ [ 2 ] ])) [ "accepted"; "body 0 1 1 78000500000 13499750000" ];
  (* refusals *)
""")
change('edges.ml', '  (* stored areas *)\n', """  expect "whole line of an outline" (several [ outline ~head:[ "body"; "shape"; "whole"; "-" ] [ [ q ] ] ]) [ "accepted"; "zone 0 78001000000 13000500000 240033954 240033954 108484539 110630490 1 625000 1 12272 0 1" ];
  check "two holes" [ [ q; box "78.0002" "13.0002" "78.0006" "13.0006"; box "78.001" "13.0002" "78.0014" "13.0006" ] ] (zone 78001038095 13000519048 201628507);
  (* stored areas *)
""")
change('edges.ml', '  expect "points" ', """  expect "beyond, whole" (circle ~x:"0" ~y:"0" ~round:"whole" "61487500000") [ "circle 111319491 110574276 1 1399000 1 61487 1 1"; "inside" ];
  expect "off the axes" (List.tl (circle ~x:"78000000000" ~y:"13000000000" ~points:[ "78.004204719", "13.004123166"; "78.003", "13.003"; "78.0000000000000000000000001", "13" ] "100000000")) [ "inside 0 1 1" ];
  expect "points" """)
