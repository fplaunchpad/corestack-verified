open Printf
open Export
let ( /: ) = Filename.concat
let lean_output exe contents kind =
  temp(fun file->
    write file contents;
    let chan=Unix.open_process_args_in exe [|exe;file;kind|] in
    let out=In_channel.input_all chan in
    if Unix.close_process_in chan<>Unix.WEXITED 0 then failwith "Lean kernel failed";
    String.split_on_char '\n' out |> List.filter ((<>)""))
let names=["single_kharif";"single_non_kharif";"doubly";"triply"]
let select (grid:Raster.grid) rasters region size =
  let bytes=Buffer.create 1024 in
  let rec tile start =
    if start<grid.w then (
      let last=Bounds.tile grid.w start size in
      for r=0 to grid.h-1 do
        let y=grid.y-.(float r+.0.5)*.grid.dy in
        for c=start to last-1 do
          let x=grid.x+.(float c+.0.5)*.grid.dx in
          if Geo.contains region x y then
            let i=Bounds.index (String.length rasters.(0).Raster.pixels) (r*grid.w) grid.w c in
            Array.iter (fun (a:Raster.t)->Buffer.add_char bytes a.pixels.[i]) rasters
        done
      done;
      tile last) in
  tile 0;
  if Buffer.length bytes=0 then failwith "no cell centres";
  Buffer.contents bytes
let direct years bytes =
  if years<=0 || String.length bytes mod years<>0 then invalid_arg "ragged history";
  let n=String.length bytes / years in
  if n>max_int/3 then invalid_arg "count overflow";
  let a=Array.make_matrix years 7 0 and ever=ref 0 in
  for p=0 to n-1 do
    let seen=ref false in
    for j=0 to years-1 do
      let v=a.(j) and c=Char.code bytes.[p*years+j] in
      let w=Bounds.weight c in
      if w>0 then (v.(c-8)<-v.(c-8)+1;seen:=true);
      if c=255 then v.(5)<-v.(5)+1;
      v.(6)<-Bounds.accumulate v.(6) w
    done;
    if !seen then incr ever
  done;
  Array.iter (fun v->v.(4)<- !ever) a;a
let process dir out exe size =
  let paths=Sys.readdir dir |> Array.to_list |>List.filter (fun name -> Filename.check_suffix name ".tif")
    |> List.sort String.compare |> Array.of_list in
  let years=Array.length paths in
  if years>100 then invalid_arg "year count";
  let rasters=Array.mapi (fun j name->
    if name<>sprintf "%04d.tif" (2017+j) then failwith "incomplete history since 2017";
    Raster.read (dir/:name)) paths in
  let grid=Raster.aligned rasters in
  let json,regions=Geo.read (dir/:"watersheds.geojson") in
  if Geo.str json ["crs";"properties";"name"]<>sprintf "urn:ogc:def:crs:EPSG::%d" grid.epsg then failwith "polygon CRS mismatch";
  let cell=grid.dx*.grid.dy/.10000. and audit=ref [] in
  let data=List.map(fun (region:Geo.region)->
    let uid=region.uid in
    let bytes=select grid rasters region size in
    let n=String.length bytes / years in
    let a=direct years bytes in
    let output=lean_output exe bytes (string_of_int years) in
    let totals=List.map (fun line->Array.of_list(List.map int_of_string(String.split_on_char ' ' line))) output |>Array.of_list in
    if a<>totals then failwith ("Lean and Vox disagree: "^uid);
    let ha=Geo.area region/.10000. in
    let v=ref ["uid",Text uid;"area_in_ha",Number ha] in
    let x=ref ["UID",Text uid;"area_in_ha",Number(Stats.round2 ha)] in
    let add k area col =v:= !v@[k,Number area];x:= !x@[col,Number(Stats.round2 area)] in
    Array.iteri (fun i row->
      let y=2017+i in let period=sprintf "%d-%d" y (y+1) in
      let den=row.(4) and num=row.(6) and missing=row.(5) in
      let valid=Bounds.valid n missing in
      let value=if den=0 then 0. else float num/.float den in
      add (sprintf "cropping_intensity_%d" y) value ("cropping_intensity_unit_less_"^period);
      List.iter (fun (key,count)->add (sprintf "%s_cropped_area_%d" key y)
        (float count*.cell) (key^"_cropped_area_in_ha_"^period))
        (List.combine ("single"::names) [row.(0)+row.(1);row.(0);row.(1);row.(2);row.(3)]);
      let status=if valid=0 then "no observations" else if den=0 then "zero denominator"
        else if missing>0 then "partial" else "observed" in
      audit:=`Assoc["uid",`String uid;"year",`Int y;"weighted",`Int num;"ever",`Int den;
        "missing",`Int missing;"status",`String status;
        "intensity",(if valid=0 || den=0 then `Null else `Float value)]::!audit) totals;
    add (sprintf "total_cropable_area_ever_hydroyear_2017_%d" (2016+years))
       (float totals.(0).(4)*.cell) "sum_area_in_ha";
    (region,!v),!x) regions in
  let vectors,rows=List.split data in
  let sorted=List.sort (fun a b->compare (List.hd a) (List.hd b)) rows in
  Unix.mkdir out 0o755;
  gpkg (out/:"intensity.gpkg") vectors;
  workbook (out/:"annual.xlsx") sorted;
  write (out/:"audit.json") (Yojson.Safe.pretty_to_string (`List (List.rev !audit))^"\n");
  printf "Vox and Lean agree on %d watersheds x %d years. Wrote %s\n" (List.length data) years out
