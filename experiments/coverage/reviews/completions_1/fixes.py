"""Fixes, applied to a copy of completions: fixes.py FOLDER"""
import sys
F = []
def f(file, a, b): F.append((file, a, b))
# 58: one answer for each input
f("sown_percent.ml", "let[@def] defined (i : input) (a : answer) =\n  match a with", """(* The years are looked at in the order 2017 to 2024 and then the season. Year [j] is the first that stops the percent
   when all before it are fine. *)
let[@def] reached (i : input) (j : int) = (0 <= j && j < 8 && all_fine i j) || (j = i.season && all_fine i 8)

let[@def] defined (i : input) (a : answer) =
  match a with""")
f("sown_percent.ml", "| Gap j -> accepted i && needed i j && not (complete i j)", "| Gap j -> accepted i && needed i j && reached i j && not (complete i j)")
f("sown_percent.ml", "| Large j -> accepted i && needed i j && not (fits i j)", "| Large j -> accepted i && needed i j && reached i j && complete i j && not (fits i j)")
f("sown_percent.ml", "| Never -> accepted i && all_fine i 8 && sown_in i 8 = 0", "| Never -> accepted i && all_fine i 8 && complete i i.season && fits i i.season && sown_in i 8 = 0")
f("sown_percent.ml", "defined_def i (Gap n); defined_def i (Large n));", "defined_def i (Gap n); defined_def i (Large n); reached_def i n);")
f("sown_percent.ml", "      ghost_ (complete_def i i.season; fits_def i i.season);\n", "      ghost_ (complete_def i i.season; fits_def i i.season; reached_def i i.season);\n")
# 58: the two areas on the maps
f("sown_percent.ml", "    && class_of_percent f.percent f.level\n", "    && class_of_percent f.percent f.level\n    && Bigint.of_int f.now = land_of i i.season && Bigint.of_int f.eight = Eight.all i\n")
# 106 and 116: the area without data, on the pixels
for m in ("trees.ml", "single.ml"):
  f(m, "  && 0 <= f.cm2 && 0 <= f.unknown\n", "  && 0 <= f.cm2 && 0 <= f.unknown && Bigint.of_int f.unknown = tally No_data p (Iarray.length p.values)\n")
# 7: what a label, a class, a season and a code of the soil mean
f("curve_number.ml", "(* {1 All land units of a watershed}", """(* {1 The answer in the words of the maps}  Codes 1 to 4 and 11 to 14 of the soil are A to D, and 0 is D. *)
let[@def] is_soil (soil : int) = (0 <= soil && soil <= 4) || (11 <= soil && soil <= 14)
let[@def] by_soil (soil : int) (a : int) (b : int) (c : int) (d : int) =
  match soil with 1 | 11 -> a | 2 | 12 -> b | 3 | 13 -> c | _ -> d
let[@def] says (known : bool) (water : bool) (runs : bool) (soil : int) (n : int) (a : answer) =
  match a with
  | No_cover -> not known
  | No_group -> known && not (is_soil soil)
  | Holds_all -> known && is_soil soil && water && not runs
  | Differs -> known && is_soil soil && (runs || not water)
  | Number k -> known && is_soil soil && (if water then runs && k = 100 else k = n)

let[@def] of_label_says (runs : bool) (label : int) (soil : int) (a : answer) =
  let n : int = match label with
    | 1 -> by_soil soil 30 55 70 77
    | 2 | 5 -> by_soil soil 39 61 74 80
    | 4 -> by_soil soil 64 75 82 85
    | 6 -> by_soil soil 82 88 91 93
    | _ -> by_soil soil 49 69 79 84 in
  says (0 <= label && label <= 7) (label = 0 || label = 3) runs soil n a

(* Seasons: 0 kharif, 1 rabi, 2 summer. *)
let[@def] has_crop (kind : int) (season : int) =
  match kind with 8 -> season = 0 | 9 -> season = 1 | 10 -> season <> 2 | 11 -> true | _ -> false
let[@def] of_land_says (runs : bool) (kind : int) (season : int) (soil : int) (a : answer) =
  let n : int =
    if has_crop kind season then by_soil soil 64 75 82 85
    else match kind with
      | 1 -> by_soil soil 82 88 91 93
      | 6 | 13 -> by_soil soil 30 55 70 77
      | 7 -> by_soil soil 49 69 79 84
      | _ -> by_soil soil 39 61 74 80 in
  says (1 <= kind && kind <= 13) (2 <= kind && kind <= 4) runs soil n a

let (label_says @ total) (runs : bool) (label : int) (soil : int) : {a : answer | of_label_says runs label soil a} =
  let a = of_label runs label soil in
  ghost_ (of_label_says_def runs label soil a; cover_of_label_def label; Join_spec.group_def soil;
    let c = cover_of_label label in let g = Join_spec.group soil in
    answer_of_def runs c g a; number_def c g; is_soil_def soil;
    of_group_def g 30 55 70 77; of_group_def g 39 61 74 80; of_group_def g 49 69 79 84; of_group_def g 64 75 82 85; of_group_def g 82 88 91 93;
    by_soil_def soil 30 55 70 77; by_soil_def soil 39 61 74 80; by_soil_def soil 49 69 79 84; by_soil_def soil 64 75 82 85; by_soil_def soil 82 88 91 93;
    let n = match label with
      | 1 -> by_soil soil 30 55 70 77 | 2 | 5 -> by_soil soil 39 61 74 80 | 4 -> by_soil soil 64 75 82 85
      | 6 -> by_soil soil 82 88 91 93 | _ -> by_soil soil 49 69 79 84 in
    says_def (0 <= label && label <= 7) (label = 0 || label = 3) runs soil n a);
  a

let (land_says @ total) (runs : bool) (kind : int) (season : int) (soil : int) : {a : answer | of_land_says runs kind season soil a} =
  let a = of_land runs kind season soil in
  ghost_ (of_land_says_def runs kind season soil a; Join_spec.cover_def kind season; Join_spec.group_def soil; has_crop_def kind season;
    let c = Join_spec.cover kind season in let g = Join_spec.group soil in
    answer_of_def runs c g a; number_def c g; is_soil_def soil;
    of_group_def g 30 55 70 77; of_group_def g 39 61 74 80; of_group_def g 49 69 79 84; of_group_def g 64 75 82 85; of_group_def g 82 88 91 93;
    by_soil_def soil 30 55 70 77; by_soil_def soil 39 61 74 80; by_soil_def soil 49 69 79 84; by_soil_def soil 64 75 82 85; by_soil_def soil 82 88 91 93;
    let n = if has_crop kind season then by_soil soil 64 75 82 85
      else match kind with
        | 1 -> by_soil soil 82 88 91 93 | 6 | 13 -> by_soil soil 30 55 70 77 | 7 -> by_soil soil 49 69 79 84 | _ -> by_soil soil 39 61 74 80 in
    says_def (1 <= kind && kind <= 13) (2 <= kind && kind <= 4) runs soil n a);
  a

(* {1 All land units of a watershed}""")
# 121: less than one thousandth more, without a bracket
f("position_index.ml", "(* No index without a position, and none when", """(* The index is less than one thousandth below the exact one: [q - 499] deviations are more than the distance. *)
module Less = struct
  open Bigint
  let[@def] than_one_more (n : Bigint.t) (sum : Bigint.t) (squares : Bigint.t) (t : int) (q : int) =
    let far : Bigint.t = (n * of_int t - sum) * 100_000Z in
    let v : Bigint.t = n * squares - sum * sum in
    let c : Bigint.t = of_int q - 499Z in
    if 0Z < c then far < 0Z || far * far < c * c * v else far < 0Z && c * c * v < far * far
end
let (less_says @ total) (s : sums) (t : {t : int | t <> none () && 0 < Bigint.compare (spread s) 0Z}) (q : {q : int | is_index s t q}) :
    {w : unit | Less.than_one_more s.n s.sum s.squares t q} =
  is_index_def s t q; spread_def s; Exact.spread_def s.n s.sum s.squares; Root.far_def s.n s.sum t;
  let v = spread s in let x = Root.far s.n s.sum t in
  Root.is_floor_def v x (q - 500); Root.at_most_def (Bigint.add (Bigint.of_int (q - 500)) 1Z) v x;
  Less.than_one_more_def s.n s.sum s.squares t q

(* No index without a position, and none when""")
# examples: the choice 2 of the gap, reasons in order, and maps of different widths, which the runner cannot read
f("edges.ml", "  is (map 0 [stays; stays]) \"no classes\";", "  is (map 2 [first; stays; far]) \"42 312500000 312500000 -1 0 312500000 312500000 312500000 312500000 -1 0 312500000 312500000\";\n  is (map 0 [stays; stays]) \"no classes\";")
f("edges.ml", "  is \"settlements 1 1 2 1000000  6 6  8 6  1 6\"", """  let grid l : Plant.Spec.grid = Iarray.of_array [| (Iarray.of_array l : int iarray) |] in
  incr count;
  (match Plant.To_feature.to_feature { feature = Settlements (Lowest, Iarray.of_array [| grid [| 6; 6; 1 |]; grid [| 1 |]; grid [| 1; 1 |] |]); ground = Iarray.of_array [| 1_000_000 |] } with
   | None -> () | Some _ -> incr wrong; print_endline "WRONG  settlements of different widths");
  is \"settlements 1 1 2 1000000  6 6  8 6  1 6\"""")
if __name__ == "__main__":
  for file, a, b in F:
    p = sys.argv[1] + "/" + file; t = open(p).read(); assert t.count(a) == 1, (file, a, t.count(a)); open(p, "w").write(t.replace(a, b))
