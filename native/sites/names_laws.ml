(* The names of the tables have no comma and end with something else than a blank, and they are the same in both statements. *)
open Names_spec

(* Characters that are small numbers, no comma, and no blank as the last one. *)
let[@def] rec tidy (w : int list) : bool = match w with [] -> true | c :: later -> 0 <= c && c <= 2_000_000 && c <> 44 && (c <> 32 || (match later with [] -> false | _ -> true)) && tidy later
let[@def transparent] full (w : int list) : bool = match w with [] -> false | _ -> true
let (on @ total) (c : {c : int | 0 <= c && c <= 2_000_000 && c <> 44}) (w : {w : int list | tidy w && full w}) : {r : int list | r === c :: w && tidy r && full r} = ghost_ (tidy_def (c :: w)); c :: w
let (last @ total) (c : {c : int | 0 <= c && c <= 2_000_000 && c <> 44 && c <> 32}) : {r : int list | r === [ c ] && tidy r && full r} = ghost_ (tidy_def [ c ]; tidy_def []); [ c ]
let (topsoil_0 @ total) (u : unit) : {r : int list | r === topsoil 0 && tidy r} = ghost_ (topsoil_def 0); on 67 (on 111 (on 97 (on 114 (on 115 (last 101)))))
let (topsoil_1 @ total) (u : unit) : {r : int list | r === topsoil 1 && tidy r} = ghost_ (topsoil_def 1); on 77 (on 101 (on 100 (on 105 (on 117 (last 109)))))
let (topsoil_2 @ total) (u : unit) : {r : int list | r === topsoil 2 && tidy r} = ghost_ (topsoil_def 2); on 70 (on 105 (on 110 (last 101)))
let (topsoil_tidy @ total) (j : {j : int | 0 <= j && j < 3}) : {u : unit | tidy (topsoil j)} =
  if j = 0 then ignore (topsoil_0 ()) else if j = 1 then ignore (topsoil_1 ()) else ignore (topsoil_2 ())
let (subsoil_0 @ total) (u : unit) : {r : int list | r === subsoil 0 && tidy r} = ghost_ (subsoil_def 0); on 67 (on 108 (on 97 (on 121 (on 32 (on 40 (on 104 (on 101 (on 97 (on 118 (on 121 (last 41)))))))))))
let (subsoil_1 @ total) (u : unit) : {r : int list | r === subsoil 1 && tidy r} = ghost_ (subsoil_def 1); on 83 (on 105 (on 108 (on 116 (on 121 (on 32 (on 99 (on 108 (on 97 (last 121)))))))))
let (subsoil_2 @ total) (u : unit) : {r : int list | r === subsoil 2 && tidy r} = ghost_ (subsoil_def 2); on 67 (on 108 (on 97 (last 121)))
let (subsoil_3 @ total) (u : unit) : {r : int list | r === subsoil 3 && tidy r} = ghost_ (subsoil_def 3); on 83 (on 105 (on 108 (on 116 (on 121 (on 32 (on 99 (on 108 (on 97 (on 121 (on 32 (on 108 (on 111 (on 97 (last 109))))))))))))))
let (subsoil_4 @ total) (u : unit) : {r : int list | r === subsoil 4 && tidy r} = ghost_ (subsoil_def 4); on 67 (on 108 (on 97 (on 121 (on 32 (on 108 (on 111 (on 97 (last 109))))))))
let (subsoil_5 @ total) (u : unit) : {r : int list | r === subsoil 5 && tidy r} = ghost_ (subsoil_def 5); on 83 (on 105 (on 108 (last 116)))
let (subsoil_6 @ total) (u : unit) : {r : int list | r === subsoil 6 && tidy r} = ghost_ (subsoil_def 6); on 83 (on 105 (on 108 (on 116 (on 32 (on 108 (on 111 (on 97 (last 109))))))))
let (subsoil_7 @ total) (u : unit) : {r : int list | r === subsoil 7 && tidy r} = ghost_ (subsoil_def 7); on 83 (on 97 (on 110 (on 100 (on 121 (on 32 (on 99 (on 108 (on 97 (last 121)))))))))
let (subsoil_8 @ total) (u : unit) : {r : int list | r === subsoil 8 && tidy r} = ghost_ (subsoil_def 8); on 76 (on 111 (on 97 (last 109)))
let (subsoil_9 @ total) (u : unit) : {r : int list | r === subsoil 9 && tidy r} = ghost_ (subsoil_def 9); on 83 (on 97 (on 110 (on 100 (on 121 (on 32 (on 99 (on 108 (on 97 (on 121 (on 32 (on 108 (on 111 (on 97 (last 109))))))))))))))
let (subsoil_10 @ total) (u : unit) : {r : int list | r === subsoil 10 && tidy r} = ghost_ (subsoil_def 10); on 83 (on 97 (on 110 (on 100 (on 121 (on 32 (on 108 (on 111 (on 97 (last 109)))))))))
let (subsoil_11 @ total) (u : unit) : {r : int list | r === subsoil 11 && tidy r} = ghost_ (subsoil_def 11); on 76 (on 111 (on 97 (on 109 (on 121 (on 32 (on 115 (on 97 (on 110 (last 100)))))))))
let (subsoil_12 @ total) (u : unit) : {r : int list | r === subsoil 12 && tidy r} = ghost_ (subsoil_def 12); on 83 (on 97 (on 110 (last 100)))
let (subsoil_tidy @ total) (j : {j : int | 0 <= j && j < 13}) : {u : unit | tidy (subsoil j)} =
  if j = 0 then ignore (subsoil_0 ()) else if j = 1 then ignore (subsoil_1 ()) else if j = 2 then ignore (subsoil_2 ()) else if j = 3 then ignore (subsoil_3 ()) else if j = 4 then ignore (subsoil_4 ()) else if j = 5 then ignore (subsoil_5 ()) else if j = 6 then ignore (subsoil_6 ()) else if j = 7 then ignore (subsoil_7 ()) else if j = 8 then ignore (subsoil_8 ()) else if j = 9 then ignore (subsoil_9 ()) else if j = 10 then ignore (subsoil_10 ()) else if j = 11 then ignore (subsoil_11 ()) else ignore (subsoil_12 ())
let (water_0 @ total) (u : unit) : {r : int list | r === water 0 && tidy r} = ghost_ (water_def 0); on 49 (on 53 (last 48))
let (water_1 @ total) (u : unit) : {r : int list | r === water 1 && tidy r} = ghost_ (water_def 1); on 49 (on 50 (last 53))
let (water_2 @ total) (u : unit) : {r : int list | r === water 2 && tidy r} = ghost_ (water_def 2); on 49 (on 48 (last 48))
let (water_3 @ total) (u : unit) : {r : int list | r === water 3 && tidy r} = ghost_ (water_def 3); on 55 (last 53)
let (water_4 @ total) (u : unit) : {r : int list | r === water 4 && tidy r} = ghost_ (water_def 4); on 53 (last 48)
let (water_5 @ total) (u : unit) : {r : int list | r === water 5 && tidy r} = ghost_ (water_def 5); on 49 (last 53)
let (water_6 @ total) (u : unit) : {r : int list | r === water 6 && tidy r} = ghost_ (water_def 6); last 48
let (water_tidy @ total) (j : {j : int | 0 <= j && j < 7}) : {u : unit | tidy (water j)} =
  if j = 0 then ignore (water_0 ()) else if j = 1 then ignore (water_1 ()) else if j = 2 then ignore (water_2 ()) else if j = 3 then ignore (water_3 ()) else if j = 4 then ignore (water_4 ()) else if j = 5 then ignore (water_5 ()) else ignore (water_6 ())
let (drainage_0 @ total) (u : unit) : {r : int list | r === drainage 0 && tidy r} = ghost_ (drainage_def 0); on 69 (on 120 (on 99 (on 101 (on 115 (on 115 (on 105 (on 118 (on 101 (on 108 (on 121 (on 32 (on 100 (on 114 (on 97 (on 105 (on 110 (on 101 (last 100))))))))))))))))))
let (drainage_1 @ total) (u : unit) : {r : int list | r === drainage 1 && tidy r} = ghost_ (drainage_def 1); on 83 (on 111 (on 109 (on 101 (on 119 (on 104 (on 97 (on 116 (on 32 (on 101 (on 120 (on 99 (on 101 (on 115 (on 115 (on 105 (on 118 (on 101 (on 108 (on 121 (on 32 (on 100 (on 114 (on 97 (on 105 (on 110 (on 101 (last 100)))))))))))))))))))))))))))
let (drainage_2 @ total) (u : unit) : {r : int list | r === drainage 2 && tidy r} = ghost_ (drainage_def 2); on 87 (on 101 (on 108 (on 108 (on 32 (on 100 (on 114 (on 97 (on 105 (on 110 (on 101 (last 100)))))))))))
let (drainage_3 @ total) (u : unit) : {r : int list | r === drainage 3 && tidy r} = ghost_ (drainage_def 3); on 77 (on 111 (on 100 (on 101 (on 114 (on 97 (on 116 (on 101 (on 108 (on 121 (on 32 (on 119 (on 101 (on 108 (on 108 (on 32 (on 100 (on 114 (on 97 (on 105 (on 110 (on 101 (last 100))))))))))))))))))))))
let (drainage_4 @ total) (u : unit) : {r : int list | r === drainage 4 && tidy r} = ghost_ (drainage_def 4); on 73 (on 109 (on 112 (on 101 (on 114 (on 102 (on 101 (on 99 (on 116 (on 108 (on 121 (on 32 (on 100 (on 114 (on 97 (on 105 (on 110 (on 101 (last 100))))))))))))))))))
let (drainage_5 @ total) (u : unit) : {r : int list | r === drainage 5 && tidy r} = ghost_ (drainage_def 5); on 80 (on 111 (on 111 (on 114 (on 108 (on 121 (on 32 (on 100 (on 114 (on 97 (on 105 (on 110 (on 101 (last 100)))))))))))))
let (drainage_6 @ total) (u : unit) : {r : int list | r === drainage 6 && tidy r} = ghost_ (drainage_def 6); on 86 (on 101 (on 114 (on 121 (on 32 (on 112 (on 111 (on 111 (on 114 (on 108 (on 121 (on 32 (on 100 (on 114 (on 97 (on 105 (on 110 (on 101 (last 100))))))))))))))))))
let (drainage_tidy @ total) (j : {j : int | 0 <= j && j < 7}) : {u : unit | tidy (drainage j)} =
  if j = 0 then ignore (drainage_0 ()) else if j = 1 then ignore (drainage_1 ()) else if j = 2 then ignore (drainage_2 ()) else if j = 3 then ignore (drainage_3 ()) else if j = 4 then ignore (drainage_4 ()) else if j = 5 then ignore (drainage_5 ()) else ignore (drainage_6 ())
let (ways_0 @ total) (u : unit) : {r : int list | r === ways 0 && tidy r} = ghost_ (ways_def 0); on 78 (on 111 (on 114 (on 116 (last 104))))
let (ways_1 @ total) (u : unit) : {r : int list | r === ways 1 && tidy r} = ghost_ (ways_def 1); on 78 (on 111 (on 114 (on 116 (on 104 (on 101 (on 97 (on 115 (last 116))))))))
let (ways_2 @ total) (u : unit) : {r : int list | r === ways 2 && tidy r} = ghost_ (ways_def 2); on 69 (on 97 (on 115 (last 116)))
let (ways_3 @ total) (u : unit) : {r : int list | r === ways 3 && tidy r} = ghost_ (ways_def 3); on 83 (on 111 (on 117 (on 116 (on 104 (on 101 (on 97 (on 115 (last 116))))))))
let (ways_4 @ total) (u : unit) : {r : int list | r === ways 4 && tidy r} = ghost_ (ways_def 4); on 83 (on 111 (on 117 (on 116 (last 104))))
let (ways_5 @ total) (u : unit) : {r : int list | r === ways 5 && tidy r} = ghost_ (ways_def 5); on 83 (on 111 (on 117 (on 116 (on 104 (on 119 (on 101 (on 115 (last 116))))))))
let (ways_6 @ total) (u : unit) : {r : int list | r === ways 6 && tidy r} = ghost_ (ways_def 6); on 87 (on 101 (on 115 (last 116)))
let (ways_7 @ total) (u : unit) : {r : int list | r === ways 7 && tidy r} = ghost_ (ways_def 7); on 78 (on 111 (on 114 (on 116 (on 104 (on 119 (on 101 (on 115 (last 116))))))))
let (ways_tidy @ total) (j : {j : int | 0 <= j && j < 8}) : {u : unit | tidy (ways j)} =
  if j = 0 then ignore (ways_0 ()) else if j = 1 then ignore (ways_1 ()) else if j = 2 then ignore (ways_2 ()) else if j = 3 then ignore (ways_3 ()) else if j = 4 then ignore (ways_4 ()) else if j = 5 then ignore (ways_5 ()) else if j = 6 then ignore (ways_6 ()) else ignore (ways_7 ())
let (cover_0 @ total) (u : unit) : {r : int list | r === cover 0 && tidy r} = ghost_ (cover_def 0); on 70 (on 111 (on 114 (on 101 (on 115 (last 116)))))
let (cover_1 @ total) (u : unit) : {r : int list | r === cover 1 && tidy r} = ghost_ (cover_def 1); on 71 (on 114 (on 97 (on 115 (on 115 (on 108 (on 97 (on 110 (last 100))))))))
let (cover_2 @ total) (u : unit) : {r : int list | r === cover 2 && tidy r} = ghost_ (cover_def 2); on 70 (on 108 (on 111 (on 111 (on 100 (on 101 (on 100 (on 32 (on 118 (on 101 (on 103 (on 101 (on 116 (on 97 (on 116 (on 105 (on 111 (last 110)))))))))))))))))
let (cover_3 @ total) (u : unit) : {r : int list | r === cover 3 && tidy r} = ghost_ (cover_def 3); on 67 (on 114 (on 111 (on 112 (on 108 (on 97 (on 110 (last 100)))))))
let (cover_4 @ total) (u : unit) : {r : int list | r === cover 4 && tidy r} = ghost_ (cover_def 4); on 83 (on 104 (on 114 (on 117 (on 98 (on 32 (on 97 (on 110 (on 100 (on 32 (on 115 (on 99 (on 114 (on 117 (last 98))))))))))))))
let (cover_5 @ total) (u : unit) : {r : int list | r === cover 5 && tidy r} = ghost_ (cover_def 5); on 66 (on 97 (on 114 (on 101 (on 32 (on 103 (on 114 (on 111 (on 117 (on 110 (last 100))))))))))
let (cover_6 @ total) (u : unit) : {r : int list | r === cover 6 && tidy r} = ghost_ (cover_def 6); on 83 (on 110 (on 111 (on 119 (on 32 (on 97 (on 110 (on 100 (on 32 (on 105 (on 99 (last 101)))))))))))
let (cover_tidy @ total) (j : {j : int | 0 <= j && j < 7}) : {u : unit | tidy (cover j)} =
  if j = 0 then ignore (cover_0 ()) else if j = 1 then ignore (cover_1 ()) else if j = 2 then ignore (cover_2 ()) else if j = 3 then ignore (cover_3 ()) else if j = 4 then ignore (cover_4 ()) else if j = 5 then ignore (cover_5 ()) else ignore (cover_6 ())
let (label_tidy @ total) (t : {t : int | 1 <= t && t <= 8}) (j : {j : int | 0 <= j && j < labels t}) : {u : unit | tidy (label t j)} =
  labels_def t; label_def t j; if t = 1 then topsoil_tidy j else if t = 2 then subsoil_tidy j else if t = 3 then water_tidy j else if t <= 6 then drainage_tidy j else if t = 7 then ways_tidy j else cover_tidy j

(* The name of code [c], when each name has one code. *)
let[@def] name_of (t : int) (c : int) : int = if t = 6 then 7 - c else if t = 4 || t = 7 then c else c - 1
let (named @ total) (t : {t : int | 1 <= t && t <= 7}) (c : {c : int | Names_plain.has_code t (Bigint.of_int c)}) :
    {u : unit | let j = name_of t c in 0 <= j && j < labels t && stands t j c && label t j === Names_plain.code_name t (Bigint.of_int c)} =
  let j = name_of t c in let v = Bigint.of_int c in name_of_def t c; Names_plain.has_code_def t v; labels_def t; stands_def t j c; label_def t j; Names_plain.code_name_def t v;
  if t = 1 then begin topsoil_def j; Names_plain.coarse_to_fine_def v end else if t = 2 then begin subsoil_def j; Names_plain.clay_to_sand_def v end
  else if t = 3 then begin water_def j; Names_plain.moisture_def v end else if t = 7 then begin ways_def j; Names_plain.compass_def v end
  else begin drainage_def j; Names_plain.dry_to_wet_def (Bigint.of_int (j + 1)) end
let (land_named @ total) (j : {j : int | 1 <= j && j <= 7}) (c : int) :
    {u : unit | label 8 (j - 1) === Names_plain.land_name (Bigint.of_int j) && (Names_plain.has_code 8 (Bigint.of_int c) && Names_plain.land_code (Bigint.of_int j) (Bigint.of_int c)) = stands 8 (j - 1) c} =
  label_def 8 (j - 1); cover_def (j - 1); Names_plain.land_name_def (Bigint.of_int j); stands_def 8 (j - 1) c; Names_plain.land_code_def (Bigint.of_int j) (Bigint.of_int c); Names_plain.has_code_def 8 (Bigint.of_int c)
(* A name has one code in the tables 1 to 7. *)
let (one_code @ total) (t : {t : int | 1 <= t && t <= 7}) (j : {j : int | 0 <= j && j < labels t}) (c : int) : {u : unit | stands t j c = (Names_plain.has_code t (Bigint.of_int c) && name_of t c = j)} =
  stands_def t j c; labels_def t; name_of_def t c; Names_plain.has_code_def t (Bigint.of_int c)
let[@def] code_of_name (t : int) (j : int) : int = if t = 6 then 7 - j else if t = 4 || t = 7 then j else j + 1
let (has_a_code @ total) (t : {t : int | 1 <= t && t <= 7}) (j : {j : int | 0 <= j && j < labels t}) : {u : unit | let c = code_of_name t j in 0 <= c && c <= 13 && Names_plain.has_code t (Bigint.of_int c) && name_of t c = j} =
  let c = code_of_name t j in code_of_name_def t j; labels_def t; name_of_def t c; Names_plain.has_code_def t (Bigint.of_int c)
