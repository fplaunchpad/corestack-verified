(* Recover double-precision vertices for the same polygons. Reuse the
   GeoCaml topology only after a bijection at published precision, by uid.
   This is a deliberately narrow reader for the GeoServer WFS export. *)
let from_zip file ext =
  let ch=Unix.open_process_args_in "unzip" [|"unzip";"-p";Export.abs file;"*."^ext|] in
  let bytes=In_channel.input_all ch in
  if Unix.close_process_in ch<>Unix.WEXITED 0 then failwith ("missing "^ext);
  bytes
let require b=if not b then failwith "incompatible WFS polygon export"
let read file (regions:Geo.region list) =
  let proj=String.trim (from_zip file "prj") in
  require (String.starts_with ~prefix:"GEOGCS[\"WGS 84\"" proj &&
    String.ends_with ~suffix:"\"4326\"]]" proj);
  let shp=from_zip file "shp" and dbf=from_zip file "dbf" in
  let int b p=Int32.to_int (String.get_int32_le b p) in
  let be p=Int32.to_int (String.get_int32_be shp p) in
  let dbl p=Int64.float_of_bits (String.get_int64_le shp p) in
  let n=int dbf 4 and header=String.get_uint16_le dbf 8 and size=String.get_uint16_le dbf 10 in
  require (n=List.length regions && String.sub dbf 32 4="uid\000" && dbf.[43]='C'
    && be 0=9994 && int shp 32=5 && be 24*2=String.length shp);
  let key p =
    let round x=Int64.of_float (Float.round (x*.1e8)) in
    round p.(0),round p.(1) in
  let pos=ref 100 and by_id=Hashtbl.create n in
  for i=0 to n-1 do
    let start=header+i*size in
    let uid=String.trim (String.sub dbf (start+1) (Char.code dbf.[48])) in
    let p= !pos+8 and len=be (!pos+4)*2 in
    require (dbf.[start]=' ' && not (Hashtbl.mem by_id uid) && be !pos=i+1 && int shp p=5);
    pos:=Bounds.span (String.length shp) p len;
    let rings=int shp (p+36) and points=int shp (p+40) in
    require (rings>0 && points>0 && len=44+4*rings+16*points);
    let vertices=Hashtbl.create points in
    for j=0 to points-1 do
      let q=p+44+4*rings+16*j in
      let a=[|dbl q;dbl(q+8)|] in
      require (abs_float a.(0)<=180. && abs_float a.(1)<=90.);
      let k=key a in
      (match Hashtbl.find_opt vertices k with
       | None->Hashtbl.add vertices k a | Some prev->require (prev=a))
    done;
    Hashtbl.add by_id uid (rings,points,vertices)
  done;
  require (!pos=String.length shp);
  List.map (fun (g:Geo.region)->
    let rings,points,table=Hashtbl.find by_id g.uid in
    let seen=Hashtbl.create points and nr=ref 0 and np=ref 0 in
    let vertex a =
      incr np;
      let k=key a in Hashtbl.replace seen k ();
      match Hashtbl.find_opt table k with
      | Some exact -> exact | None -> failwith ("vertex mismatch "^g.uid) in
    let polygons=Array.map (Array.map (fun r->incr nr; Array.map vertex r)) g.polygons in
    require (!nr=rings && !np=points && Hashtbl.length seen=Hashtbl.length table);
    {g with polygons}) regions
