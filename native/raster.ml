(* Fail closed on encodings outside the small supported GeoTIFF subset. *)
type grid={w:int;h:int;x:float;y:float;dx:float;dy:float;epsg:int}
type t={grid:grid;pixels:string}
let read path =
  let s=In_channel.with_open_bin path In_channel.input_all in
  let check b msg=if not b then failwith (path^": "^msg) in
  let short=String.get_uint16_le s and int p=Int32.to_int (String.get_int32_le s p) in
  let real p=Int64.float_of_bits (String.get_int64_le s p) in
  check (String.sub s 0 4="II*\000") "classic little-endian TIFF required";
  let dir=int 4 in let n=short dir in
  let tags=Hashtbl.create n in
  for i=0 to n-1 do
    let p=dir+2+i*12 in
    let tag=short p in
    check (not (Hashtbl.mem tags tag)) "duplicate TIFF tag";
    Hashtbl.add tags tag (short (p+2),int (p+4),p+8)
  done;
  check (int (dir+2+n*12)=0) "multiple images";
  let field tag =
    let ty,num,out=match Hashtbl.find_opt tags tag with Some x->x
      | None->failwith (Printf.sprintf "missing TIFF tag %d" tag) in
    let stride=match ty with 2->1|3->2|4->4|12->8|_->failwith "unexpected TIFF type" in
    let p=if num*stride<=4 then out else int out in
    check (num>0 && Bounds.span (String.length s) p (num*stride)<=String.length s) "bad tag extent";
    (ty,num,p) in
  let uint tag=match field tag with
    |3,1,p->short p|4,1,p->int p|_->failwith "one integer expected" in
  let flag tag value=if Hashtbl.mem tags tag then check (uint tag=value) "unsupported TIFF encoding" in
  let w=uint 256 and h=uint 257 in
  check (w>0 && h>0 && w<=max_int/h && uint 258=8 && uint 259=1 && uint 262=1 && uint 278>=h) "need single-strip 8-bit grayscale";
  flag 266 1; flag 317 1; flag 274 1; flag 277 1; flag 284 1; flag 339 1;
  check (not (Hashtbl.mem tags 34264)) "transformation matrix not supported";
  let off=uint 273 and len=uint 279 in
  check (len=w*h && Bounds.span (String.length s) off len<=String.length s) "strip size";
  let data=String.sub s off len in
  let nodata=match Hashtbl.find_opt tags 42113 with
    |None->false|Some _->let ty,num,p=field 42113 in
       check (ty=2 && String.sub s p num="255\000") "only no-data 255 supported";true in
  String.iter (fun b->let c=Char.code b in check (c<=13 || (nodata && c=255)) "unknown land class") data;
  let dbl tag count=let ty,k,p=field tag in check (ty=12 && k=count) "georeference tag";real,p in
  let _,sc=dbl 33550 3 and _,tie=dbl 33922 6 in
  let dx=real sc and dy=real (sc+8) and x=real (tie+24) and y=real (tie+32) in
  check (real tie=0. && real(tie+8)=0. && dx>0. && dy>0. && List.for_all Float.is_finite [x;y;dx;dy]) "expected north-up grid";
  let ty,k,p=field 34735 in
  check (ty=3 && k>=4 && k=4+4*short(p+6)) "bad GeoKey directory";
  let key id=let v=ref None in
    for i=1 to k/4-1 do let q=p+8*i in
      if short q=id then (check (short(q+2)=0 && short(q+4)=1 && !v=None) "Geokey";v:=Some(short(q+6)))
    done;Option.get !v in
  let epsg=key 3072 in
  check (key 1024=1 && key 1025=1 && key 3076=9001 && epsg=32643) "expected metre EPSG:32643 pixel-is-area";
  {grid={w;h;x;y;dx;dy;epsg};pixels=data}
let words x =
  let bits=Int64.bits_of_float x in
  Int64.to_int (Int64.shift_right_logical bits 32),Int64.to_int (Int64.logand bits 0xffffffffL)
let axis n origin scale m other step =
  let a,b=words origin and c,d=words scale and e,f=words other and g,h=words step in
  Bounds.aligned_axis n a b c d m e f g h
let aligned rs =
  if Array.length rs=0 then failwith "missing years";
  let g=rs.(0).grid in
  Array.iter (fun r ->
    let h=r.grid in
    if g.epsg<>h.epsg || not (axis g.w g.x g.dx h.w h.x h.dx &&
      axis g.h g.y g.dy h.h h.y h.dy) then failwith "different grids") rs;g
