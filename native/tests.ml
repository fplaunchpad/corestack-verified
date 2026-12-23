let rejects name f =
  match f () with
  | exception (Failure _ | Invalid_argument _) -> ()
  | _ -> failwith ("unexpected acceptance: "^name)

let () =
  assert (Bounds.tile max_int (max_int-2) 100 = max_int);
  rejects "span overflow" (fun () -> Bounds.span max_int (max_int-1) 2);
  rejects "off row" (fun () -> Bounds.index 12 6 6 6);
  rejects "negative missing" (fun () -> Bounds.valid 5 (-1));
  rejects "overcount" (fun () -> Bounds.valid 5 6);
  rejects "bad class" (fun () -> Pipeline.direct 1 "\014");
  rejects "ragged history" (fun () -> Pipeline.direct 2 "\255");
  let all_missing=Pipeline.direct 1 "\255\255" in
  assert (all_missing=[|[|0;0;0;0;0;2;0|]|]);
  (* The second observation of one cell is not a second hectare. *)
  let repeated=Pipeline.direct 2 "\008\011" in
  assert (repeated.(0).(4)=1 && repeated.(1).(4)=1 && repeated.(1).(6)=3);
  let a=Raster.read "fixture/2017.tif" in
  let shifted={a with grid={a.grid with x=a.grid.x+.1.}} in
  rejects "one metre shift" (fun () -> Raster.aligned [|a;shifted|]);
  let file=In_channel.with_open_bin "fixture/2017.tif" In_channel.input_all in
  Export.temp (fun p ->
    Export.write p (String.sub file 0 (String.length file-1));
    rejects "truncated strip" (fun () -> Raster.read p));
  let box a b = [|[|a;a|];[|b;a|];[|b;b|];[|a;b|];[|a;a|]|] in
  let g:Geo.region={uid="test";props=`Null;polygons=[|[|box 0. 5.;box 1. 2.|];[|box 7. 8.|]|]} in
  assert (Geo.area g=25. && Geo.contains g 0.5 0.5 && Geo.contains g 7.5 7.5);
  assert (not(Geo.contains g 1.5 1.5 || Geo.contains g 6. 6.));
  assert (Stats.trend [|1.;1.;1.|]=(0.,"no trend"));
  assert (Stats.trend [|6.;5.;4.;3.;2.;1.|]=(-1.,"decreasing"));
  assert (Replay.units (List.map Replay.decimal [`Intlit "1";`Floatlit "1.2500";`Floatlit "2e-3"])="10000 12500 20");
  print_endline "Checks passed for bounds, union, missing data, shifted grid, truncated TIFF, polygons, trends and decimals"
