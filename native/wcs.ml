(* The single-band GeoTIFF profile returned by the Level 3 GeoServer WCS.
   Read the native grid as supplied. No reprojection or interpolation. *)
external inflate : string -> bytes -> bool = "esg_inflate"
let read path =
  let s=In_channel.with_open_bin path In_channel.input_all in
  let check b=if not b then failwith ("unsupported or invalid WCS GeoTIFF: "^path) in
  let short=String.get_uint16_be s and int i=Int32.to_int (String.get_int32_be s i) in
  let span p n=ignore(Bounds.span (String.length s) p n) in
  check (String.sub s 0 4="MM\000*");
  let dir=int 4 in let n=short dir in
  span dir (2+12*n+4);
  check (int (dir+2+12*n)=0);
  let tags=Hashtbl.create n in
  for j=0 to n-1 do
    let p=dir+2+12*j in let k=short p in
    check (not (Hashtbl.mem tags k));
    Hashtbl.add tags k (short (p+2),int (p+4),p+8)
  done;
  let field k ty count size =
    let t,c,v=Hashtbl.find tags k in
    check (t=ty && c=count);
    let p=if count*size<=4 then v else int v in
    span p (count*size);p in
  let scalar k=short (field k 3 1 2) in
  let w=scalar 256 and h=scalar 257 in
  check (w>0 && h>0 && w*h<=100_000_000 && scalar 258=8 && scalar 262=1 &&
    scalar 277=1 && scalar 322=512 && scalar 323=512 &&
    List.mem (scalar 259) [8;32946]);
  List.iter(fun k->if Hashtbl.mem tags k then check(scalar k=1)) [266;274;284;317;339];
  check (String.sub s (field 42113 2 4 1) 4="0.0\000");
  let keys=field 34735 3 16 2 in
  check (Array.init 16 (fun i->short(keys+2*i)) =
    [|1;1;2;3;1024;0;1;2;1025;0;1;1;2048;0;1;4326|]);
  let matrix=field 34264 12 16 8 in
  let m i=Int64.float_of_bits (String.get_int64_be s (matrix+8*i)) in
  let x=m 3 and y=m 7 and dx=m 0 and dy= -. m 5 in
  check (Array.init 16 m=[|dx;0.;0.;x;0.;-.dy;0.;y;0.;0.;0.;0.;0.;0.;0.;1.|] &&
    dx>0. && dy>0. && x>= -180. && x+.float w*.dx<=180. &&
    y<=90. && y-.float h*.dy>= -90.);
  let cols=(w+511)/512 and rows=(h+511)/512 in
  let offsets=field 324 4 (cols*rows) 4 and counts=field 325 4 (cols*rows) 4 in
  let tile=Bytes.create (512*512) and data=Bytes.create (w*h) in
  for i=0 to cols*rows-1 do
    let p=int (offsets+4*i) and len=int (counts+4*i) in
    span p len;
    check (inflate (String.sub s p len) tile);
    let c=512*(i mod cols) and r=512*(i/cols) in
    for j=0 to min 512 (h-r)-1 do
      Bytes.blit tile (512*j) data ((r+j)*w+c) (min 512 (w-c))
    done
  done;
  Bytes.iteri (fun i c -> check(Char.code c<=13);if c='\000' then Bytes.set data i '\255') data;
  Raster.{grid={w;h;x;y;dx;dy;epsg=4326};pixels=Bytes.unsafe_to_string data}

(* Spherical row weighting from the CoRE Stack local compute helper. *)
let rad v=v*.(Float.pi/.180.)
let hectares (g:Raster.grid) row =
  let lat=g.y-.float row*.g.dy in
  6378137.**2. *. rad g.dx *. abs_float (sin (rad lat) -. sin (rad (lat-.g.dy))) *. 0.0001

(* Scan line through the pixel centres. Use parity for the exterior and
   holes of each polygon, then take the union across parts. Each edge is taken
   from its smaller end, so that two polygons agree on a shared edge. *)
let spans (g:Raster.grid) (region:Geo.region) =
  let spans=Array.make g.h [] in
  let col x=max 0 (min g.w (int_of_float (ceil ((x-.g.x)/.g.dx-.0.5)))) in
  Array.iter (fun polygon ->
    let edges=Array.make g.h [] in
    Array.iter (fun ring ->
      for k=1 to Array.length ring-1 do
        let a=min ring.(k-1) ring.(k) and b=max ring.(k-1) ring.(k) in
        let row p=int_of_float (floor ((g.y-.p.(1))/.g.dy)) in
        let u=row a and v=row b in
        for r=max 0 (min u v-1) to min (g.h-1) (max u v+1) do
          let y=g.y-.(float r+.0.5)*.g.dy in
          if (a.(1)>y)<>(b.(1)>y) then (
            let x=a.(0)+.(y-.a.(1))*.(b.(0)-.a.(0))/.(b.(1)-.a.(1)) in
            edges.(r)<- col x :: edges.(r))
        done
      done) polygon;
    Array.iteri (fun r xs ->
      let rec pairs=function
        | []->()
        | a::b::rest -> if a<b then spans.(r)<-(a,b)::spans.(r); pairs rest
        | _ -> failwith "odd crossing count" in
      pairs (List.sort compare xs)) edges) region.polygons;
  Array.map (fun xs-> List.fold_left (fun acc (l,h)->match acc with
    | (a,b)::rest when l<=b -> (a,max b h)::rest
    | _ -> (l,h)::acc) [] (List.sort compare xs) |> List.rev) spans
