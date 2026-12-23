open Printf
open Export
let ( /: ) = Filename.concat
let number_field p key=match Geo.Json.find p [key] with
  | Some (`Float x) when Float.is_finite x -> x
  | Some (`Int x) -> float x
  | _ -> failwith ("expected numeric property "^key)

(* Each input frame contains only histories from a single latitude.
   Compare integer counts before weighting. *)
let aggregate (rasters:Raster.t array) (grid:Raster.grid) region kernel =
  let frames=Buffer.create 32768 and checks=Queue.create () in
  let cells=ref 0 in
  Wcs.spans grid region |> Array.iteri (fun r spans->
    if spans<>[] then (
      let pixels=Buffer.create 4096 in
      List.iter (fun (l,h)->
        for c=l to h-1 do
          let i=Bounds.index (String.length rasters.(0).pixels) (r*grid.w) grid.w c in
          Array.iter (fun (t:Raster.t)->Buffer.add_char pixels t.pixels.[i]) rasters
        done) spans;
      let data=Buffer.contents pixels in
      let count=String.length data/9 in
      cells:= !cells+count;
      Buffer.add_uint16_le frames count; Buffer.add_string frames data;
      Queue.add (r,Pipeline.direct 9 data) checks));
  if !cells=0 then failwith "empty mask";
  let lines=ref (Pipeline.lean_output kernel (Buffer.contents frames) "rows9") in
  let hectares=Array.make_matrix 9 7 0. and missing=Array.make 9 0 in
  Queue.iter (fun (r,expected)->
    let area=Wcs.hectares grid r in
    Array.iteri (fun year counts->
      let line=List.hd !lines in lines:=List.tl !lines;
      let actual=String.split_on_char ' ' line |> List.map int_of_string |> Array.of_list in
      if actual<>counts then failwith (sprintf "row %d year %d disagrees" r (year+2017));
      missing.(year)<-missing.(year)+actual.(5);
      Array.iteri (fun j n -> hectares.(year).(j)<-hectares.(year).(j)+.area*.float n) actual
    ) expected) checks;
  if !lines<>[] then failwith "extra kernel rows";
  !cells,Queue.length checks,hectares,missing

let run ?shape dir boundaries out kernel =
  if Sys.file_exists out then failwith "choose a new directory";
  let rasters=Array.init 9 (fun i->Wcs.read (dir/:sprintf "%d.tif" (2017+i))) in
  let grid=Raster.aligned rasters in
  let json,regions=Geo.read boundaries in
  let regions=match shape with None->regions | Some path->Shape.read path regions in
  if Geo.str json ["crs";"properties";"name"]<>"urn:ogc:def:crs:EPSG::4326"
    then failwith "expected WGS84";
  let csv=Buffer.create 4096 and audit=ref [] and trends=Buffer.create 1024 in
  bprintf csv "uid,year,kharif,non_kharif,double,triple,ever,reported,computed,abs_error,cells,missing\n";
  bprintf trends "uid,slope_2017_22,slope_2017_25,opposite_sign,MK_6,MK_9\n";
  let worst=ref 0. and changed=ref 0 and visited=ref 0 and rows=ref 0 in
  let vectors,sheets=List.map (fun (region:Geo.region)->
    let uid=region.uid and published=number_field region.props in
    if not(String.for_all (function '0'..'9'|'_'->true|_->false) uid) then failwith "bad uid";
    let n,nrows,annual,missing=aggregate rasters grid region kernel in
    visited:= !visited+n; rows:= !rows+nrows;
    (* Retain the supplied watershed area as metadata only. *)
    let ha=published "area_in_ha" in
    let vector=ref ["uid",Text uid;"area_in_ha",Number ha] in
    let sheet=ref ["UID",Text uid;"area_in_ha",Number (Stats.round2 ha)] in
    let add key x label =
      vector:= !vector@[key,Number x];
      sheet:= !sheet@[label,Number (Stats.round2 x)] in
    let series=Array.mapi (fun i a ->
      let y=i+2017 in let period=sprintf "%d-%d" y (y+1) in
      let den=a.(4) and valid=Bounds.valid n missing.(i) in
      if den<=0. || valid=0 then failwith ("cannot estimate trend for "^uid);
      let ratio=(a.(0)+.a.(1))/.den +. 2.*.a.(2)/.den +. 3.*.a.(3)/.den in
      let key=sprintf "cropping_intensity_%d" y in
      let obs=published key in let err=abs_float (obs-.ratio) in
      worst:=max !worst err;
      if Stats.round2 ratio<>Stats.round2 obs then incr changed;
      bprintf csv "%s,%d,%.17g,%.17g,%.17g,%.17g,%.17g,%.17g,%.17g,%.17g,%d,%d\n"
        uid y a.(0) a.(1) a.(2) a.(3) den obs ratio err n missing.(i);
      add key ratio ("cropping_intensity_unit_less_"^period);
      List.iter2 (fun label value ->
        add (sprintf "%s_cropped_area_%d" label y) value (label^"_cropped_area_in_ha_"^period))
        ("single"::Pipeline.names) [a.(0)+.a.(1);a.(0);a.(1);a.(2);a.(3)];
      audit:=`Assoc ["uid",`String uid;"year",`Int y;"cells",`Int n;"missing",`Int missing.(i);
        "ever_ha",`Float den;"weighted_ha",`Float a.(6);"ratio",`Float ratio;"published",`Float obs]::!audit;
      Stats.round2 ratio) annual in
    add "total_cropable_area_ever_hydroyear_2017_2025" annual.(0).(4) "sum_area_in_ha";
    let x,m=Stats.trend (Array.sub series 0 6) and y,k=Stats.trend series in
    bprintf trends "%s,%.17g,%.17g,%s,%s,%s\n" uid x y (if x*.y<0. then "True" else "False") m k;
    (region,!vector),!sheet) regions |> List.split in
  Unix.mkdir out 0o755;
  gpkg ~epsg:4326 (out/:"intensity.gpkg") vectors;
  workbook (out/:"annual.xlsx") (List.sort (fun a b->compare (List.hd a) (List.hd b)) sheets);
  write (out/:"audit.json") (Yojson.Safe.pretty_to_string (`List (List.rev !audit)));
  write (out/:"ratios.csv") (Buffer.contents csv);
  write (out/:"trends.csv") (Buffer.contents trends);
  printf "%d watersheds, %d cell histories, %d row frames checked. Max ratio difference %.12g. %d changed at 2 decimals.\n"
    (List.length regions) !visited !rows !worst !changed
