let g l : int iarray = Iarray.of_array (Array.of_list l)
let m l = Iarray.of_array (Array.of_list (List.map g l))
let show = function None -> "refused" | Some (r : Plant.To_feature.maps) -> String.concat " / " (List.map (fun a -> String.concat " " (List.map string_of_int (Array.to_list (Iarray.to_array a)))) (Array.to_list (Iarray.to_array r.distances)))
let () = print_endline (show (Plant.To_feature.to_feature { feature = Settlements (Lowest, Iarray.of_array [| m [[6;6;1]]; m [[1]]; m [[1;1]] |]); ground = g [1000000] }));
  let t : Join_spec.terrain = { kind = g [2;0;8]; soil = g [1;1;1]; gradient = g [0;0;0]; area = g [1;1;1]; years = 1; water_runs_off = false } in
  print_endline (String.concat " " (List.map string_of_int (Array.to_list (Iarray.to_array (Curve_number.units t 0)))))
